// JavaScript regular-expression parser (ECMAScript 2024 syntax, with the Annex B web-compatibility
// rules that apply without the u flag). Every node keeps its start/end offsets into the pattern so
// the UI can highlight, explain and step through exactly the text the user wrote.

export class RegexError extends Error {
  constructor(message, pos, unsupported = false) { super(message); this.pos = pos; this.unsupported = unsupported; }
}

const SYNTAX = new Set('^$\\.*+?()[]{}|/'.split(''));
const isDigit = (c) => c >= '0' && c <= '9';
const isHex = (c) => /^[0-9a-fA-F]$/.test(c || '');
const isIdStart = (c) => /[\p{ID_Start}$_]/u.test(c);
const isIdPart = (c) => /[\p{ID_Continue}$‌‍]/u.test(c);

// Count capture groups and collect names before parsing, because \5 or \k<x> may refer forward.
function prescan(src) {
  let count = 0;
  const names = new Map();
  for (let i = 0; i < src.length; i++) {
    const c = src[i];
    if (c === '\\') { i++; continue; }
    if (c === '[') {
      for (i++; i < src.length && src[i] !== ']'; i++) if (src[i] === '\\') i++;
      continue;
    }
    if (c !== '(') continue;
    if (src[i + 1] !== '?') { count++; continue; }
    if (src[i + 2] === '<' && src[i + 3] !== '=' && src[i + 3] !== '!') {
      count++;
      const end = src.indexOf('>', i + 3);
      if (end > 0) names.set(src.slice(i + 3, end), count);
    }
  }
  return { count, names };
}

export function parse(source, flags = '') {
  if (flags.includes('v')) throw new RegexError('The v flag (set notation) is not supported by the lasso engine', 0, true);
  const u = flags.includes('u');
  const src = source;
  const { count: groupCount, names } = prescan(src);
  const namedMode = u || names.size > 0;
  const seenNames = new Set();
  let i = 0, groupIndex = 0;
  const err = (msg, pos = i) => new RegexError(msg, pos);

  const readChar = () => {
    if (u) { const cp = src.codePointAt(i); i += cp > 0xffff ? 2 : 1; return cp; }
    return src.charCodeAt(i++);
  };

  function bracedQuantAt(k) {
    const m = /^\{(\d+)(,(\d*))?\}/.exec(src.slice(k));
    return m ? { len: m[0].length, min: +m[1], max: m[2] === undefined ? +m[1] : m[3] === '' ? Infinity : +m[3] } : null;
  }
  const quantAhead = () => '*+?'.includes(src[i] || 'x') && i < src.length || (src[i] === '{' && !!bracedQuantAt(i));

  function disjunction() {
    const start = i;
    const alts = [alternative()];
    const bars = [];
    while (src[i] === '|') { bars.push(i); i++; alts.push(alternative()); }
    return alts.length === 1 ? alts[0] : { type: 'Alt', alts, bars, start, end: i };
  }
  function alternative() {
    const start = i, items = [];
    while (i < src.length && src[i] !== '|' && src[i] !== ')') items.push(term());
    return { type: 'Seq', items, start, end: i };
  }
  function term() {
    const start = i, c = src[i];
    if (c === '^' || c === '$') { i++; return noQuant({ type: 'Assert', kind: c, start, end: i }); }
    if (c === '\\' && (src[i + 1] === 'b' || src[i + 1] === 'B')) { i += 2; return noQuant({ type: 'Assert', kind: src[i - 1], start, end: i }); }
    if (c === '(' && src[i + 1] === '?') {
      const behind = src[i + 2] === '<' && (src[i + 3] === '=' || src[i + 3] === '!');
      if (behind || src[i + 2] === '=' || src[i + 2] === '!') {
        const negate = src[behind ? i + 3 : i + 2] === '!';
        i += behind ? 4 : 3;
        const body = disjunction();
        if (src[i] !== ')') throw err('Unterminated group', start);
        i++;
        const node = { type: 'Look', behind, negate, body, start, end: i };
        // Annex B: without u, a lookahead may carry a quantifier.
        if (!u && !behind && quantAhead()) return quantifier(node, start);
        return noQuant(node);
      }
    }
    const node = atom();
    return quantAhead() ? quantifier(node, start) : node;
  }
  function noQuant(node) {
    if (quantAhead()) throw err('Nothing to repeat');
    return node;
  }
  function quantifier(body, start) {
    const qStart = i;
    let min, max;
    const c = src[i];
    if (c === '*') { min = 0; max = Infinity; i++; }
    else if (c === '+') { min = 1; max = Infinity; i++; }
    else if (c === '?') { min = 0; max = 1; i++; }
    else { const q = bracedQuantAt(i); min = q.min; max = q.max; i += q.len; if (max < min) throw err('Numbers out of order in {} quantifier', qStart); }
    let greedy = true;
    if (src[i] === '?') { greedy = false; i++; }
    return { type: 'Quant', min, max, greedy, body, start, end: i, qStart };
  }

  function atom() {
    const start = i, c = src[i];
    if (c === '.') { i++; return { type: 'Dot', start, end: i }; }
    if (c === '(') return group();
    if (c === '[') return charClass();
    if (c === '\\') return atomEscape();
    if (c === '*' || c === '+' || c === '?') throw err('Nothing to repeat');
    if (c === '{') {
      if (u) throw err('Lone quantifier brackets');
      if (bracedQuantAt(i)) throw err('Nothing to repeat');
    }
    if ((c === '}' || c === ']') && u) throw err('Lone quantifier brackets');
    return { type: 'Char', cp: readChar(), start, end: i };
  }

  function group() {
    const start = i;
    i++;
    let capture = true, name = null;
    if (src[i] === '?') {
      if (src[i + 1] === ':') { capture = false; i += 2; }
      else if (src[i + 1] === '<') {
        i += 2;
        const nameStart = i;
        while (i < src.length && src[i] !== '>') i++;
        name = src.slice(nameStart, i);
        if (src[i] !== '>' || !name || !isIdStart(String.fromCodePoint(name.codePointAt(0))) || ![...name].slice(1).every(isIdPart)) throw err('Invalid capture group name', nameStart);
        if (seenNames.has(name)) throw new RegexError('Duplicate capture group name', nameStart, true);
        seenNames.add(name);
        i++;
      } else if (/[imsx-]/.test(src[i + 1] || '')) throw new RegexError('Inline flag groups like (?i:…) are not supported by the lasso engine', start, true);
      else throw err('Invalid group', start);
    }
    const index = capture ? ++groupIndex : 0;
    const body = disjunction();
    if (src[i] !== ')') throw err('Unterminated group', start);
    i++;
    return { type: 'Group', capture, index, name, body, start, end: i };
  }

  function legacyOctal() {
    const d = src[i];
    if (d === '8' || d === '9') { i++; return d.charCodeAt(0); }
    let v = +d;
    i++;
    if (src[i] >= '0' && src[i] <= '7') {
      v = v * 8 + +src[i++];
      if (+d <= 3 && src[i] >= '0' && src[i] <= '7') v = v * 8 + +src[i++];
    }
    return v;
  }

  // After a backslash (i at the escape letter): one character value, or throws.
  function characterEscape(inClass) {
    const e = src[i];
    const simple = { f: 12, n: 10, r: 13, t: 9, v: 11 }[e];
    if (simple !== undefined) { i++; return simple; }
    if (e === 'c') {
      if (/[A-Za-z]/.test(src[i + 1] || '')) { i += 2; return src.charCodeAt(i - 1) % 32; }
      if (u) throw err('Invalid unicode escape');
      return 92; // Annex B: "\c" not followed by a letter is a literal backslash; the c is read next
    }
    if (e === '0' && !isDigit(src[i + 1] || '')) { i++; return 0; }
    if (isDigit(e)) {
      if (u) throw err('Invalid decimal escape');
      return legacyOctal();
    }
    if (e === 'x') {
      if (isHex(src[i + 1]) && isHex(src[i + 2])) { i += 3; return parseInt(src.slice(i - 2, i), 16); }
      if (u) throw err('Invalid escape');
      i++; return 120;
    }
    if (e === 'u') {
      if (u && src[i + 1] === '{') {
        const close = src.indexOf('}', i + 2);
        const hex = close > 0 ? src.slice(i + 2, close) : '';
        if (!/^[0-9a-fA-F]+$/.test(hex) || parseInt(hex, 16) > 0x10ffff) throw err('Invalid Unicode escape');
        i = close + 1;
        return parseInt(hex, 16);
      }
      const hex = src.slice(i + 1, i + 5);
      if (/^[0-9a-fA-F]{4}$/.test(hex)) {
        i += 5;
        const v = parseInt(hex, 16);
        if (u && v >= 0xd800 && v <= 0xdbff && src[i] === '\\' && src[i + 1] === 'u') {
          const lo = src.slice(i + 2, i + 6);
          if (/^[0-9a-fA-F]{4}$/.test(lo) && parseInt(lo, 16) >= 0xdc00 && parseInt(lo, 16) <= 0xdfff) {
            i += 6;
            return (v - 0xd800) * 0x400 + (parseInt(lo, 16) - 0xdc00) + 0x10000;
          }
        }
        return v;
      }
      if (u) throw err('Invalid Unicode escape');
      i++; return 117;
    }
    if (u) {
      if (SYNTAX.has(e) || (inClass && e === '-')) { i++; return e.charCodeAt(0); }
      throw err('Invalid escape');
    }
    if (i >= src.length) throw err('\\ at end of pattern');
    return readChar();
  }

  function property() {
    const start = i - 1;
    const negate = src[i] === 'P';
    if (src[i + 1] !== '{') throw err('Invalid property name');
    const close = src.indexOf('}', i + 2);
    const body = close > 0 ? src.slice(i + 2, close) : '';
    try { new RegExp(`\\p{${body}}`, 'u'); } catch { throw err('Invalid property name', start); }
    if (/^(Basic_Emoji|Emoji_Keycap_Sequence|RGI_Emoji.*)$/.test(body)) throw new RegexError('String properties need the v flag', start, true);
    i = close + 1;
    return { negate, body };
  }

  function atomEscape() {
    const start = i;
    i++;
    const e = src[i];
    if (i >= src.length) throw err('\\ at end of pattern', start);
    if ('dDsSwW'.includes(e)) { i++; return { type: 'Class', name: e, start, end: i }; }
    if ((e === 'p' || e === 'P') && u) { const p = property(); return { type: 'Prop', ...p, start, end: i }; }
    if (e === 'k' && namedMode) {
      if (src[i + 1] !== '<') throw err('Invalid named reference');
      const close = src.indexOf('>', i + 2);
      const name = close > 0 ? src.slice(i + 2, close) : '';
      if (!names.has(name)) throw err('Invalid named capture referenced', start);
      i = close + 1;
      return { type: 'Backref', index: names.get(name), name, start, end: i };
    }
    if (e >= '1' && e <= '9') {
      const digits = /^\d+/.exec(src.slice(i))[0];
      if (+digits <= groupCount) { i += digits.length; return { type: 'Backref', index: +digits, start, end: i }; }
      if (u) throw err('Invalid escape');
    }
    return { type: 'Char', cp: characterEscape(false), start, end: i, escaped: true };
  }

  function classAtom() {
    const start = i;
    if (src[i] !== '\\') return { k: 'cp', cp: readChar(), start, end: i };
    i++;
    const e = src[i];
    if (i >= src.length) throw err('\\ at end of pattern', start);
    if (e === 'b') { i++; return { k: 'cp', cp: 8, start, end: i }; }
    if (e === '-' && u) { i++; return { k: 'cp', cp: 45, start, end: i }; }
    if (e === 'B' && u) throw err('Invalid class escape');
    if (e === 'c' && !u && /[0-9_]/.test(src[i + 1] || '')) { i += 2; return { k: 'cp', cp: src.charCodeAt(i - 1) % 32, start, end: i }; }
    if ('dDsSwW'.includes(e)) { i++; return { k: 'class', name: e, start, end: i }; }
    if ((e === 'p' || e === 'P') && u) { const p = property(); return { k: 'prop', ...p, start, end: i }; }
    if (e === 'k' && u) throw err('Invalid class escape');
    return { k: 'cp', cp: characterEscape(true), start, end: i };
  }

  function charClass() {
    const start = i;
    i++;
    let negate = false;
    if (src[i] === '^') { negate = true; i++; }
    const items = [];
    while (i < src.length && src[i] !== ']') {
      const a = classAtom();
      if (src[i] === '-' && i + 1 < src.length && src[i + 1] !== ']') {
        const dash = i;
        i++;
        const b = classAtom();
        if (a.k === 'cp' && b.k === 'cp') {
          if (a.cp > b.cp) throw err('Range out of order in character class', a.start);
          items.push({ k: 'range', lo: a.cp, hi: b.cp, start: a.start, end: b.end });
          continue;
        }
        if (u) throw err('Invalid character class', dash);
        items.push(a, { k: 'cp', cp: 45, start: dash, end: dash + 1 }, b); // Annex B: [\d-z] is \d, '-', 'z'
        continue;
      }
      items.push(a);
    }
    if (src[i] !== ']') throw err('Unterminated character class', start);
    i++;
    return { type: 'Set', negate, items, start, end: i };
  }

  const ast = disjunction();
  if (i < src.length) throw err(src[i] === ')' ? 'Unmatched \')\'' : 'Unexpected character');
  if (groupIndex !== groupCount) throw new RegexError('Could not count the groups in this pattern', 0, true);
  const groupNames = [];
  for (const [n, idx] of names) groupNames[idx] = n;
  return { ast, source, flags, groupCount, names, groupNames, unicode: u };
}

// Visit every node (and set items) depth-first.
export function walk(node, fn, parent = null) {
  fn(node, parent);
  if (node.type === 'Alt') node.alts.forEach((a) => walk(a, fn, node));
  else if (node.type === 'Seq') node.items.forEach((a) => walk(a, fn, node));
  else if (node.body) walk(node.body, fn, node);
}
