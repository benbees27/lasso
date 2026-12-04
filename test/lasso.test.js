import test from 'node:test';
import assert from 'node:assert/strict';
import { parse, RegexError } from '../src/parse.js';
import { compile, compilePattern, exec, matchAll, disassemble } from '../src/vm.js';
import { explain } from '../src/explain.js';
import { analyze } from '../src/redos.js';

let seed = 2024;
const rand = () => ((seed = (seed * 1103515245 + 12345) & 0x7fffffff) / 0x7fffffff);
const pick = (a) => a[Math.floor(rand() * a.length)];

// Our matches in the same shape as native ones: [index, group texts...].
function ours(source, flags, input) {
  const c = compilePattern(source, flags);
  return matchAll(c, input).matches.map((m) => [m.index, input.slice(m.index, m.end), ...m.groups.map((g) => (g ? input.slice(g[0], g[1]) : undefined))]);
}
function native(source, flags, input) {
  const re = new RegExp(source, flags);
  if (!re.global) { const m = re.exec(input); return m ? [[m.index, ...m]] : []; }
  return [...input.matchAll(re)].map((m) => [m.index, ...m]);
}

const ATOMS = ['a', 'b', 'c', 'A', '.', '[ab]', '[^a]', '[a-c]', '\\d', '\\w', '\\s', '\\W', '[\\d_]', 'x', '\\n', '[^]', '[]'];
const QUANTS = ['*', '+', '?', '{0,2}', '{1,3}', '{2}', '{2,}', '*?', '+?', '??', '{1,2}?'];
function genPattern(depth, st) {
  const r = rand();
  if (depth <= 0 || r < 0.22) return pick(ATOMS);
  if (r < 0.4) return genPattern(depth - 1, st) + genPattern(depth - 1, st);
  if (r < 0.48) return `${genPattern(depth - 1, st)}|${genPattern(depth - 1, st)}`;
  if (r < 0.66) {
    const kind = rand();
    const body = genPattern(depth - 1, st);
    const g = kind < 0.55 ? `(${body})` : kind < 0.8 ? `(?:${body})` : `(?<n${++st.named}>${body})`;
    if (kind < 0.55 || kind >= 0.8) st.groups++;
    return g + (rand() < 0.5 ? pick(QUANTS) : '');
  }
  if (r < 0.78) return pick(ATOMS) + pick(QUANTS);
  if (r < 0.86) return `(?${pick(['=', '!', '<=', '<!'])}${genPattern(depth - 1, st)})`;
  if (r < 0.92 && st.groups) return `\\${1 + Math.floor(rand() * st.groups)}`;
  return pick(['^', '$', '\\b', '\\B']);
}
const ALPHA = ['a', 'b', 'c', 'A', 'B', ' ', '\n', '1', '_', 'x', '😀', 'K'];
const genInput = () => Array.from({ length: Math.floor(rand() * 12) }, () => pick(ALPHA)).join('');

test('agrees with V8 on thousands of random patterns and inputs', () => {
  let compared = 0, skipped = 0;
  for (let t = 0; t < 3000; t++) {
    const st = { groups: 0, named: 0 };
    const source = genPattern(3, st);
    const flags = ['g', ...['i', 'm', 's', 'u', 'y'].filter(() => rand() < 0.25)].join('');
    let nativeOk = true;
    try { new RegExp(source, flags); } catch { nativeOk = false; }
    let parsed;
    try { parsed = parse(source, flags); } catch (e) {
      assert.ok(!nativeOk || e.unsupported, `V8 accepts /${source}/${flags} but lasso rejects it: ${e.message}`);
      skipped++;
      continue;
    }
    assert.ok(nativeOk, `lasso accepts /${source}/${flags} but V8 rejects it`);
    for (let k = 0; k < 6; k++) {
      const input = genInput();
      assert.deepEqual(ours(source, flags, input), native(source, flags, input), `/${source}/${flags} on ${JSON.stringify(input)}`);
      compared++;
    }
  }
  assert.ok(compared > 15000, `compared ${compared}, skipped ${skipped}`);
});

test('tricky spec cases match V8', () => {
  const cases = [
    ['(z)((a+)?(b+)?(c))*', '', 'zaacbbbcac'],
    ['(a*)*b', 'g', 'aaac aab'],
    ['(a|ab)(c|bcd)(d*)', '', 'abcd'],
    ['(?<=\\$)\\d+(\\.\\d*)?', '', 'cost $10.53'],
    ['(?<=(\\d+)(\\d+))$', '', '1053'],
    ['(?<=\\1(a))b', '', 'aab'],
    ['(?=(a+))a*b\\1', '', 'baaabac'],
    ['(.*?)a(?!(a+)b\\2c)\\2(.*)', '', 'baaabaac'],
    ['\\b\\w+\\b', 'g', 'hello, world_1 2x'],
    ['^.$', 'u', '😀'], ['^.$', '', '😀'], ['^..$', '', '😀'],
    ['\\u212A', 'i', 'k'], ['\\u212A', 'iu', 'k'], ['[a-z]', 'i', 'K'], ['\\u017F', 'iu', 'S'],
    ['\\101\\8', '', 'A8'], ['[\\b]', '', '\b'], ['\\cJ', '', '\n'], ['a{,2}', '', 'a{,2}'], ['\\c', '', '\\c'],
    ['(?<year>\\d{4})-(?<m>\\d\\d)', 'g', '2024-05 1999-12'], ['\\k<x>(?<x>a)', '', 'a'],
    ['^\\p{Lu}\\p{Ll}+$', 'u', 'Émile'], ['[\\p{Script=Greek}]+', 'gu', 'abc αβγ δ'],
    ['a', 'gy', 'aab'], ['', 'g', 'ab'], ['', 'gu', '😀x'],
    // V8 steps one code unit after a failed attempt, but never reads half a surrogate pair.
    ['\\B', 'gu', 'k😀a'], ['(?<=\\W)', 'gu', '😀x'], ['\\uDE00', 'gu', '😀'], ['[^a]', 'gu', '😀'],
    ['(a)|b', 'g', 'ab'], ['^$', 'gm', 'a\n\nb\n'], ['(?:(a)|b)+', '', 'ab'],
  ];
  for (const [src, flags, input] of cases) {
    const f = flags.includes('g') ? flags : `${flags}g`;
    assert.deepEqual(ours(src, f, input), native(src, f, input), `/${src}/${f}`);
  }
});

test('syntax errors are reported at the right place', () => {
  const bad = [['a)', 1], ['(ab', 0], ['[b-a]', 1], ['a{3,2}', 1], ['*a', 0], ['a**', 2], ['(?<1x>a)', 3], ['\\k<nope>(?<x>a)', 0], ['[a', 0]];
  for (const [src, pos] of bad) {
    assert.throws(() => new RegExp(src), SyntaxError, `V8 should reject ${src}`);
    assert.throws(() => parse(src), (e) => e instanceof RegexError && e.pos === pos, `${src} at ${pos}`);
  }
  assert.throws(() => parse('\\p{Foo}', 'u'), RegexError);
  assert.throws(() => parse('a{', 'u'), RegexError);
  assert.equal(parse('a{', '').ast.items[1].cp, 123);
  assert.throws(() => parse('(?i:a)'), (e) => e.unsupported);
});

test('steps, traces and the disassembler', () => {
  const c = compilePattern('a+b', '');
  const trace = [];
  const r = exec(c, 'xaaab', { trace });
  assert.equal(r.match.index, 1);
  assert.ok(r.steps > 5 && r.backtracks >= 1);
  assert.equal(trace.filter((e) => e.k === 'start').length, 2);
  assert.equal(trace[trace.length - 1].k, 'match');
  assert.match(c.main.map((i) => disassemble(i, 'a+b')).join('\n'), /split[\s\S]*char 'b'[\s\S]*match/);
});

test('ReDoS analysis tells exponential, polynomial and linear apart', () => {
  const verdict = (src, flags = '') => analyze(compile(parse(src, flags))).verdict.kind;
  assert.equal(verdict('^(a+)+$'), 'exponential');
  assert.equal(verdict('^(\\w+\\s?)*$'), 'exponential');
  assert.equal(verdict('^(a|aa)+$'), 'exponential');
  assert.equal(verdict('^\\d+\\d+x$'), 'polynomial');
  assert.equal(verdict('^[a-z]+$'), 'linear');
  assert.equal(verdict('^(a+b)+$'), 'linear');
  assert.equal(verdict('\\d{4}-\\d{2}'), 'linear');
  const worst = analyze(compile(parse('^(a+)+$', ''))).worst;
  assert.equal(worst.attack.pump, 'a');
});

test('explanations read naturally', () => {
  const e = explain(parse('^(?<user>[a-z]+)@ex\\.com$', 'i'));
  const flat = [];
  const walk = (n) => { flat.push(n.text); n.kids.forEach(walk); };
  walk(e.root);
  assert.ok(flat.includes('Assert the start of the text'));
  assert.ok(flat.some((t) => t.startsWith('Capture as group #1 "user"')));
  assert.ok(flat.some((t) => t.includes('one or more times')));
  assert.ok(e.notes[0].startsWith('Ignore case'));
});
