// The lasso engine: compiles a parsed pattern to bytecode for a backtracking machine with an
// explicit stack, so every step and every backtrack can be counted, traced and replayed. It follows
// the ECMAScript matching semantics closely enough to agree with V8 on the differential test suite:
// captures reset on each loop iteration, empty iterations rejected, atomic lookarounds, lookbehind
// matched right to left.

import { parse, RegexError, walk } from './parse.js';

export const OP = { CHAR: 'char', SET: 'set', SPLIT: 'split', JMP: 'jmp', SAVE: 'save', RESET: 'reset', MARK: 'mark', CHECK: 'check', ASSERT: 'assert', BACKREF: 'backref', LOOK: 'look', MATCH: 'match' };
export class StepLimit extends Error {}

const MAX_CODE = 60000;
const isLT = (c) => c === 10 || c === 13 || c === 0x2028 || c === 0x2029;
const isWordCode = (c) => (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c === 95;
const SPACE = new Set([9, 10, 11, 12, 13, 32, 0xa0, 0x1680, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000, 0xfeff]);
const isSpace = (c) => SPACE.has(c) || (c >= 0x2000 && c <= 0x200a);
const CLASS = { d: (c) => c >= 48 && c <= 57, w: isWordCode, s: isSpace };

const single = (s) => { const cps = [...s]; return cps.length === 1 ? cps[0].codePointAt(0) : -1; };
// Canonicalize (ECMA-262 22.2.2.7.3). Without u: uppercase, unless that maps a non-ASCII character
// to ASCII or to more than one unit. With u: simple case folding.
// shortcut: folding approximated as lower(upper(c)); exact for ASCII and the common special cases
// (ſ, K, ς, ẞ), a full CaseFolding.txt table would be needed for every last code point.
export function makeCanon(icase, unicode) {
  if (!icase) return (c) => c;
  const cache = new Map();
  return (c) => {
    let v = cache.get(c);
    if (v !== undefined) return v;
    if (!unicode) {
      const up = String.fromCharCode(c).toUpperCase();
      v = up.length !== 1 ? c : c >= 128 && up.charCodeAt(0) < 128 ? c : up.charCodeAt(0);
    } else {
      const up = single(String.fromCodePoint(c).toUpperCase());
      const viaUp = up >= 0 ? single(String.fromCodePoint(up).toLowerCase()) : -1;
      const low = single(String.fromCodePoint(c).toLowerCase());
      v = viaUp >= 0 ? viaUp : low >= 0 ? low : c;
    }
    cache.set(c, v);
    return v;
  };
}

const propCache = new Map();
function propTest(body) {
  let re = propCache.get(body);
  if (!re) { re = new RegExp(`^\\p{${body}}$`, 'u'); propCache.set(body, re); }
  return (c) => re.test(String.fromCodePoint(c));
}

function itemTest(it) {
  if (it.k === 'cp') return (c) => c === it.cp;
  if (it.k === 'range') return (c) => c >= it.lo && c <= it.hi;
  if (it.k === 'class') { const f = CLASS[it.name.toLowerCase()]; return it.name === it.name.toLowerCase() ? f : (c) => !f(c); }
  const f = propTest(it.body);
  return it.negate ? (c) => !f(c) : f;
}

// A character-set test that honours case-insensitivity the way the spec does: the input character
// matches if any member of the set canonicalises to the same value.
function setTest(members, negate, canon, icase) {
  const tests = members.map(itemTest);
  const has = (c) => tests.some((t) => t(c));
  if (!icase) return negate ? (c) => !has(c) : has;
  return (c) => {
    const k = canon(c);
    let found = has(c);
    if (!found) {
      const s = String.fromCodePoint(c);
      for (const x of [k, single(s.toLowerCase()), single(s.toUpperCase()), single(String.fromCodePoint(k).toUpperCase()), single(String.fromCodePoint(k).toLowerCase())]) {
        if (x >= 0 && x !== c && canon(x) === k && has(x)) { found = true; break; }
      }
    }
    return negate ? !found : found;
  };
}

export function compile(parsed) {
  const { ast, flags, groupCount } = parsed;
  const icase = flags.includes('i'), unicode = parsed.unicode, dotAll = flags.includes('s');
  const canon = makeCanon(icase, unicode);
  let regs = 0;
  const subs = [];
  const tooBig = () => { throw new RegexError('This pattern expands too much for the step-by-step engine (very large {n,m} counts)', 0, true); };

  function groupRange(node) {
    let lo = Infinity, hi = -1;
    walk(node, (n) => { if (n.type === 'Group' && n.capture) { lo = Math.min(lo, n.index); hi = Math.max(hi, n.index); } });
    return hi < 0 ? null : [lo, hi];
  }

  function gen(node, dir, code) {
    const back = dir < 0;
    switch (node.type) {
      case 'Seq': for (const it of back ? [...node.items].reverse() : node.items) gen(it, dir, code); break;
      case 'Alt': {
        const jumps = [];
        node.alts.forEach((alt, k) => {
          if (k === node.alts.length - 1) { gen(alt, dir, code); return; }
          const split = { op: OP.SPLIT, x: code.length + 1, y: -1, node: alt };
          code.push(split);
          gen(alt, dir, code);
          const j = { op: OP.JMP, x: -1, node: alt };
          code.push(j);
          jumps.push(j);
          split.y = code.length;
        });
        for (const j of jumps) j.x = code.length;
        break;
      }
      case 'Char': code.push({ op: OP.CHAR, c: canon(node.cp), back, node }); break;
      case 'Dot': code.push({ op: OP.SET, test: dotAll ? () => true : (c) => !isLT(c), back, node }); break;
      case 'Class': code.push({ op: OP.SET, test: setTest([{ k: 'class', name: node.name }], false, canon, icase), back, node }); break;
      case 'Prop': code.push({ op: OP.SET, test: setTest([{ k: 'prop', body: node.body, negate: node.negate }], false, canon, icase), back, node }); break;
      case 'Set': code.push({ op: OP.SET, test: setTest(node.items, node.negate, canon, icase), back, node }); break;
      case 'Assert': code.push({ op: OP.ASSERT, kind: node.kind, node }); break;
      case 'Backref': code.push({ op: OP.BACKREF, group: node.index, back, node }); break;
      case 'Group': {
        if (!node.capture) { gen(node.body, dir, code); break; }
        const [first, second] = back ? [node.index * 2 + 1, node.index * 2] : [node.index * 2, node.index * 2 + 1];
        code.push({ op: OP.SAVE, slot: first, node });
        gen(node.body, dir, code);
        code.push({ op: OP.SAVE, slot: second, node });
        break;
      }
      case 'Look': {
        const sub = [];
        sub.id = subs.length + 1;
        subs.push(sub);
        gen(node.body, node.behind ? -1 : 1, sub);
        sub.push({ op: OP.MATCH, node });
        code.push({ op: OP.LOOK, sub, negate: node.negate, behind: node.behind, node });
        break;
      }
      case 'Quant': {
        const { min, max, greedy, body } = node;
        if (max === 0) break;
        const range = groupRange(body);
        const once = (check) => {
          const reg = check ? regs++ : -1;
          if (check) code.push({ op: OP.MARK, reg, node });
          if (range) code.push({ op: OP.RESET, from: range[0] * 2, to: range[1] * 2 + 1, node });
          gen(body, dir, code);
          if (check) code.push({ op: OP.CHECK, reg, node });
          if (code.length > MAX_CODE) tooBig();
        };
        if (min > MAX_CODE) tooBig();
        for (let k = 0; k < min; k++) once(false);
        if (max === Infinity) {
          const loop = code.length;
          const split = { op: OP.SPLIT, node };
          code.push(split);
          const bodyStart = code.length;
          once(true);
          code.push({ op: OP.JMP, x: loop, node });
          [split.x, split.y] = greedy ? [bodyStart, code.length] : [code.length, bodyStart];
        } else {
          if (max - min > MAX_CODE) tooBig();
          const splits = [];
          for (let k = min; k < max; k++) {
            const split = { op: OP.SPLIT, node };
            code.push(split);
            split.start = code.length;
            splits.push(split);
            once(true);
          }
          for (const sp of splits) [sp.x, sp.y] = greedy ? [sp.start, code.length] : [code.length, sp.start];
        }
        break;
      }
      default: throw new RegexError(`Unknown node ${node.type}`, node.start, true);
    }
    if (code.length > MAX_CODE) tooBig();
  }

  const main = [];
  main.id = 0;
  gen(ast, 1, main);
  main.push({ op: OP.MATCH, node: ast });
  return { parsed, main, subs, regs, slots: (groupCount + 1) * 2, canon, icase, unicode, multiline: flags.includes('m'), global: flags.includes('g'), sticky: flags.includes('y') };
}

export const compilePattern = (source, flags) => compile(parse(source, flags));

// ---------- machine ----------

// With u, a position between the two halves of a surrogate pair reads as "no character" (-1) in
// either direction, as in V8: half an emoji never matches anything.
const isLead = (c) => c >= 0xd800 && c <= 0xdbff, isTrail = (c) => c >= 0xdc00 && c <= 0xdfff;
function charAt(input, pos, unicode) {
  const c = input.charCodeAt(pos);
  if (!unicode) return [c, 1];
  if (isLead(c) && pos + 1 < input.length && isTrail(input.charCodeAt(pos + 1))) return [(c - 0xd800) * 0x400 + (input.charCodeAt(pos + 1) - 0xdc00) + 0x10000, 2];
  if (isTrail(c) && pos > 0 && isLead(input.charCodeAt(pos - 1))) return [-1, 1];
  return [c, 1];
}
function charBefore(input, pos, unicode) {
  const c = input.charCodeAt(pos - 1);
  if (!unicode) return [c, 1];
  if (isTrail(c) && pos >= 2 && isLead(input.charCodeAt(pos - 2))) return [(input.charCodeAt(pos - 2) - 0xd800) * 0x400 + (c - 0xdc00) + 0x10000, 2];
  if (isLead(c) && pos < input.length && isTrail(input.charCodeAt(pos))) return [-1, 1];
  return [c, 1];
}
const BR = 0, UCAP = 1, UREG = 2;

// Runs one program from `start`; returns the end position or -1. On failure caps/regs are restored.
function run(code, m, start, caps, regs, depth) {
  const { input, unicode, canon } = m;
  const len = input.length;
  const stack = [];
  let pc = 0, pos = start;
  const trace = m.trace;
  const note = (k) => { if (trace && trace.length < m.traceLimit) trace.push({ k, prog: code.id, pc, pos, depth, sp: stack.length / 3, caps: caps.slice() }); };
  for (;;) {
    if (++m.steps > m.limit) throw new StepLimit('Step limit reached');
    const ins = code[pc];
    if (trace) note('step');
    let ok = true;
    switch (ins.op) {
      case OP.CHAR: case OP.SET: {
        if (ins.back ? pos <= 0 : pos >= len) { ok = false; break; }
        const [c, w] = ins.back ? charBefore(input, pos, unicode) : charAt(input, pos, unicode);
        ok = c >= 0 && (ins.op === OP.CHAR ? canon(c) === ins.c : ins.test(c));
        if (ok) { pos += ins.back ? -w : w; pc++; }
        break;
      }
      case OP.SPLIT: stack.push(BR, ins.y, pos); pc = ins.x; break;
      case OP.JMP: pc = ins.x; break;
      case OP.SAVE: stack.push(UCAP, ins.slot, caps[ins.slot]); caps[ins.slot] = pos; pc++; break;
      case OP.RESET:
        for (let s = ins.from; s <= ins.to; s++) if (caps[s] !== -1) { stack.push(UCAP, s, caps[s]); caps[s] = -1; }
        pc++;
        break;
      case OP.MARK: stack.push(UREG, ins.reg, regs[ins.reg]); regs[ins.reg] = pos; pc++; break;
      case OP.CHECK: ok = pos !== regs[ins.reg]; if (ok) pc++; break;
      case OP.ASSERT: {
        const k = ins.kind;
        if (k === '^') ok = pos === 0 || (m.multiline && isLT(input.charCodeAt(pos - 1)));
        else if (k === '$') ok = pos === len || (m.multiline && isLT(input.charCodeAt(pos)));
        else {
          const w = (p) => p >= 0 && p < len && isWordCode(input.charCodeAt(p));
          ok = (w(pos - 1) !== w(pos)) === (k === 'b');
        }
        if (ok) pc++;
        break;
      }
      case OP.BACKREF: {
        const s = caps[ins.group * 2], e = caps[ins.group * 2 + 1];
        if (s < 0 || e < 0) { pc++; break; }
        const n = e - s;
        const from = ins.back ? pos - n : pos;
        if (from < 0 || from + n > len) { ok = false; break; }
        if (!m.icase) ok = input.startsWith(input.slice(s, e), from);
        else {
          for (let a = s, b = from; a < e;) {
            const [x, wx] = charAt(input, a, unicode), [y, wy] = charAt(input, b, unicode);
            if (canon(x) !== canon(y) || wx !== wy) { ok = false; break; }
            a += wx; b += wy;
          }
        }
        if (ok) { pos = ins.back ? pos - n : pos + n; pc++; }
        break;
      }
      case OP.LOOK: {
        const inner = caps.slice();
        const end = run(ins.sub, m, pos, inner, regs, depth + 1);
        if (ins.negate) ok = end < 0;
        else if ((ok = end >= 0)) {
          for (let s = 0; s < caps.length; s++) if (inner[s] !== caps[s]) { stack.push(UCAP, s, caps[s]); caps[s] = inner[s]; }
        }
        if (ok) pc++;
        break;
      }
      case OP.MATCH:
        if (trace) note('match');
        return pos;
    }
    if (ok) continue;
    // Backtrack: undo until the most recent branch point.
    for (;;) {
      if (!stack.length) { if (trace) note('fail'); return -1; }
      const b = stack.pop(), a = stack.pop(), kind = stack.pop();
      if (kind === UCAP) caps[a] = b;
      else if (kind === UREG) regs[a] = b;
      else { pc = a; pos = b; m.backtracks++; if (trace) note('back'); break; }
    }
  }
}

function advance(input, i, unicode) {
  if (!unicode || i + 1 >= input.length) return i + 1;
  const c = input.charCodeAt(i);
  return c >= 0xd800 && c <= 0xdbff && (input.charCodeAt(i + 1) & 0xfc00) === 0xdc00 ? i + 2 : i + 1;
}

// One exec() call. Options: lastIndex, limit (steps), trace (array to fill), only (try one start).
// `from` starts the search at a position even without g/y (the debugger uses it).
export function exec(c, input, { lastIndex = 0, limit = 2e6, trace = null, traceLimit = 30000, only = null, from = null } = {}) {
  const m = { input, unicode: c.unicode, canon: c.canon, icase: c.icase, multiline: c.multiline, steps: 0, backtracks: 0, limit, trace, traceLimit };
  const caps = new Array(c.slots).fill(-1);
  const regs = new Array(c.regs).fill(-1);
  let s = only ?? from ?? (c.global || c.sticky ? lastIndex : 0);
  if (s > input.length) return { match: null, steps: 0, backtracks: 0 };
  for (;;) {
    if (trace && trace.length < traceLimit) trace.push({ k: 'start', prog: 0, pc: 0, pos: s, depth: 0, sp: 0, caps: caps.slice() });
    const end = run(c.main, m, s, caps, regs, 0);
    if (end >= 0) {
      caps[0] = s; caps[1] = end;
      const groups = [];
      for (let g = 1; g * 2 < c.slots; g++) groups.push(caps[g * 2] >= 0 && caps[g * 2 + 1] >= 0 ? [caps[g * 2], caps[g * 2 + 1]] : null);
      return { match: { index: s, end, groups }, steps: m.steps, backtracks: m.backtracks };
    }
    if (c.sticky || only !== null || s >= input.length) break;
    // V8 moves one code unit after a failed attempt even with the u flag (so a zero-width match can
    // land inside a surrogate pair); only the step after an empty match skips a whole character.
    s++;
  }
  return { match: null, steps: m.steps, backtracks: m.backtracks };
}

// Every match, the way String.prototype.matchAll walks a global regex.
export function matchAll(c, input, { limit = 2e6, max = 10000 } = {}) {
  const out = [];
  let lastIndex = 0, steps = 0;
  for (;;) {
    const r = exec(c, input, { lastIndex, limit: limit - steps });
    steps += r.steps;
    if (!r.match) break;
    out.push(r.match);
    if (!c.global || out.length >= max) break;
    lastIndex = r.match.end === r.match.index ? advance(input, r.match.end, c.unicode) : r.match.end;
  }
  return { matches: out, steps };
}

// Human-readable bytecode, for the debugger listing.
export function disassemble(ins, source = '') {
  const cp = (c) => (c >= 32 && c < 127 ? `'${String.fromCharCode(c)}'` : `U+${c.toString(16).toUpperCase().padStart(4, '0')}`);
  const dir = ins.back ? ' ←' : '';
  switch (ins.op) {
    case OP.CHAR: return `char ${cp(ins.c)}${dir}`;
    case OP.SET: return `${ins.node.type === 'Dot' ? 'any' : 'class'} ${source.slice(ins.node.start, ins.node.end)}${dir}`;
    case OP.SPLIT: return `split ${ins.x}, ${ins.y}`;
    case OP.JMP: return `jmp ${ins.x}`;
    case OP.SAVE: return `save ${ins.slot % 2 ? 'end' : 'start'} of group ${ins.slot >> 1}`;
    case OP.RESET: return `reset groups ${ins.from >> 1}–${ins.to >> 1}`;
    case OP.MARK: return `mark r${ins.reg}`;
    case OP.CHECK: return `fail if empty since r${ins.reg}`;
    case OP.ASSERT: return `assert ${{ '^': 'start', $: 'end', b: 'word boundary', B: 'not word boundary' }[ins.kind]}`;
    case OP.BACKREF: return `backref ${ins.group}${dir}`;
    case OP.LOOK: return `${ins.negate ? 'negative ' : ''}look${ins.behind ? 'behind' : 'ahead'} → sub ${ins.sub.id}`;
    case OP.MATCH: return 'match';
  }
  return ins.op;
}
