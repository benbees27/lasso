// ReDoS (catastrophic backtracking) analysis. Static rules find the shapes that can make a
// backtracking engine try exponentially or polynomially many ways to match; each suspicion is then
// tested for real: the lasso VM runs attack strings of growing length and the step counts show how
// the work actually grows. A pattern is only called dangerous when the measurement agrees.

import { exec, StepLimit } from './vm.js';

const SAMPLE = [...'abcxyzABCXYZ0189_ -.,:;/\\@#!?\t\n"\'()[]{}<>=+*&%$~'].map((c) => c.codePointAt(0)).concat([0xe9, 0x3b1, 0x4e2d, 0x1f600]);
const KILLERS = ['!', '\n', ' ', '\u0000', '0', 'a', 'Z', '_', '-', '"', 'é'];

export function analyze(compiled) {
  const { parsed } = compiled;
  const flags = parsed.flags.replace(/[gyd]/g, '');
  const atomCache = new Map();
  const atomChars = (n) => {
    const key = `${n.start}:${n.end}`;
    if (atomCache.has(key)) return atomCache.get(key);
    const re = new RegExp(`^(?:${parsed.source.slice(n.start, n.end)})`, flags);
    const set = new Set(SAMPLE.filter((c) => re.test(String.fromCodePoint(c))));
    atomCache.set(key, set);
    return set;
  };
  const nullable = (n) => {
    switch (n.type) {
      case 'Seq': return n.items.every(nullable);
      case 'Alt': return n.alts.some(nullable);
      case 'Group': return nullable(n.body);
      case 'Quant': return n.min === 0 || nullable(n.body);
      case 'Look': case 'Assert': case 'Backref': return true;
      default: return false;
    }
  };
  const first = (n) => {
    switch (n.type) {
      case 'Seq': {
        const out = new Set();
        for (const it of n.items) { for (const c of first(it)) out.add(c); if (!nullable(it)) break; }
        return out;
      }
      case 'Alt': { const out = new Set(); for (const a of n.alts) for (const c of first(a)) out.add(c); return out; }
      case 'Group': case 'Quant': return first(n.body);
      case 'Look': case 'Assert': case 'Backref': return new Set();
      default: return atomChars(n);
    }
  };
  // A short string the node matches: used to build attack prefixes and pumps.
  const sample = (n) => {
    switch (n.type) {
      case 'Seq': return n.items.map(sample).join('');
      case 'Alt': return sample(n.alts[0]);
      case 'Group': return sample(n.body);
      case 'Quant': return sample(n.body).repeat(Math.min(n.min, 50));
      case 'Look': case 'Assert': case 'Backref': return '';
      default: { const c = [...atomChars(n)][0]; return c === undefined ? '' : String.fromCodePoint(c); }
    }
  };
  const inter = (a, b) => [...a].filter((c) => b.has(c));
  const unbounded = (q) => q.type === 'Quant' && (q.max === Infinity || q.max >= 16);

  // Parents and the literal prefix that leads from the start of the pattern to a node.
  const parent = new Map();
  const index = (n, p) => {
    parent.set(n, p);
    if (n.type === 'Alt') n.alts.forEach((a) => index(a, n));
    else if (n.type === 'Seq') n.items.forEach((a) => index(a, n));
    else if (n.body) index(n.body, n);
  };
  index(parsed.ast, null);
  const prefixOf = (n) => {
    let out = '';
    for (let cur = n, p = parent.get(n); p; cur = p, p = parent.get(p)) {
      if (p.type === 'Seq') out = p.items.slice(0, p.items.indexOf(cur)).map(sample).join('') + out;
    }
    return out;
  };

  const findings = [];
  const seen = new Set();
  const visit = (n) => {
    if (unbounded(n)) {
      const bodyFirst = first(n.body);
      // 1. A repeated piece that itself repeats: (a+)+, (\w+\s?)*
      const inner = [];
      const collect = (x) => { if (x !== n && x.type === 'Quant' && x.max > 1) inner.push(x); if (x.type === 'Look') return; if (x.type === 'Alt') x.alts.forEach(collect); else if (x.type === 'Seq') x.items.forEach(collect); else if (x.body) collect(x.body); };
      collect(n.body);
      for (const q of inner) {
        const overlap = inter(first(q.body), bodyFirst);
        if (overlap.length && !seen.has(n)) {
          seen.add(n);
          findings.push({ kind: 'nested', severity: 'exponential', node: n, inner: q, pump: String.fromCodePoint(overlap[0]),
            message: 'A repeated group contains another repetition that can match the same characters, so a failing match can try every way of splitting the input between them.' });
        }
      }
      // 2. Alternatives inside a repetition that can start with the same character: (a|ab)*, (\w|\d)+
      const alts = [];
      const findAlt = (x) => { if (x.type === 'Alt') alts.push(x); else if (x.type === 'Group') findAlt(x.body); else if (x.type === 'Seq' && x.items.length === 1) findAlt(x.items[0]); };
      findAlt(n.body);
      for (const alt of alts) {
        for (let a = 0; a < alt.alts.length; a++) for (let b = a + 1; b < alt.alts.length; b++) {
          const overlap = inter(first(alt.alts[a]), first(alt.alts[b]));
          if (overlap.length && !seen.has(n)) {
            seen.add(n);
            findings.push({ kind: 'overlap', severity: 'exponential', node: n, pump: String.fromCodePoint(overlap[0]),
              message: `Inside a repetition, options ${a + 1} and ${b + 1} of an alternation can both match "${String.fromCodePoint(overlap[0])}", so each character can be taken more than one way.` });
          }
        }
      }
    }
    // 3. Two repetitions in a row that can eat the same characters: \d+\d+, .*.*x
    if (n.type === 'Seq') {
      for (let k = 0; k < n.items.length; k++) {
        const x = n.items[k];
        if (!unbounded(x)) continue;
        for (let j = k + 1; j < n.items.length; j++) {
          const y = n.items[j];
          if (unbounded(y)) {
            const overlap = inter(first(x.body), first(y.body));
            if (overlap.length && !seen.has(y)) {
              seen.add(y);
              findings.push({ kind: 'adjacent', severity: 'polynomial', node: x, other: y, pump: String.fromCodePoint(overlap[0]),
                message: 'Two repetitions next to each other can both match the same characters, so a failing match tries every place to split the run between them.' });
            }
            break;
          }
          if (!nullable(y)) break;
        }
      }
    }
    if (n.type === 'Alt') n.alts.forEach(visit);
    else if (n.type === 'Seq') n.items.forEach(visit);
    else if (n.body) visit(n.body);
  };
  visit(parsed.ast);

  // Measure each finding (and, with none, the first unbounded repetition as a sanity check).
  const results = findings.slice(0, 4).map((f) => ({ ...f, ...probe(compiled, prefixOf(f.node), f.pump) }));
  let baseline = null;
  if (!findings.length) {
    let q = null;
    const find = (x) => { if (!q && unbounded(x)) q = x; if (x.type === 'Alt') x.alts.forEach(find); else if (x.type === 'Seq') x.items.forEach(find); else if (x.body) find(x.body); };
    find(parsed.ast);
    if (q) { const pump = sample(q.body) || 'a'; baseline = { node: q, pump, ...probe(compiled, prefixOf(q), pump) }; }
  }
  const all = [...results, ...(baseline ? [baseline] : [])];
  const rank = { exponential: 3, polynomial: 2, linear: 1 };
  const worst = all.reduce((w, r) => (!w || rank[r.verdict.kind] > rank[w.verdict.kind] ? r : w), null);
  return { findings: results, baseline, worst, verdict: worst ? worst.verdict : { kind: 'linear', degree: 1, text: 'No repetition: matching time is proportional to the input.' } };
}

// Run one attack family: prefix + pump×n + killer, from position 0 only.
function probe(compiled, prefix, pump) {
  let killer = KILLERS[0], best = -1;
  for (const k of KILLERS) {
    try {
      const r = exec(compiled, prefix + pump.repeat(10) + k, { only: 0, limit: 400000 });
      if (!r.match && r.steps > best) { best = r.steps; killer = k; }
    } catch (e) { if (e instanceof StepLimit) { killer = k; break; } throw e; }
  }
  const points = measure(compiled, prefix, pump, killer);
  return { attack: { prefix, pump, suffix: killer }, points, verdict: classify(points) };
}

export function measure(compiled, prefix, pump, suffix, sizes = [4, 8, 16, 32, 64, 128, 256, 512], limit = 3e6) {
  const points = [];
  for (const n of sizes) {
    try {
      const r = exec(compiled, prefix + pump.repeat(n) + suffix, { only: 0, limit });
      points.push({ n, steps: r.steps, matched: !!r.match });
    } catch (e) {
      if (!(e instanceof StepLimit)) throw e;
      points.push({ n, steps: limit, capped: true });
      break;
    }
  }
  return points;
}

export function classify(points) {
  const ks = [];
  for (let i = 1; i < points.length; i++) {
    if (points[i].capped) break;
    ks.push(Math.log2(Math.max(1, points[i].steps) / Math.max(1, points[i - 1].steps)));
  }
  const capped = points.find((p) => p.capped);
  const last = ks[ks.length - 1] ?? 1;
  const climbing = ks.length >= 2 && ks[ks.length - 1] > ks[ks.length - 2] + 1.5;
  if ((capped && capped.n <= 64) || last >= 5 || climbing) {
    return { kind: 'exponential', degree: Infinity, text: `Exponential: each extra character can double the work${capped ? `; ${capped.n} characters already exceed ${points[points.length - 1].steps.toLocaleString()} steps` : ''}.` };
  }
  const degree = Math.max(1, Math.round(capped ? Math.max(last, 2) : last));
  if (degree <= 1) return { kind: 'linear', degree: 1, text: 'Linear: work grows in proportion to the input. Safe.' };
  return { kind: 'polynomial', degree, text: `Polynomial: doubling the input multiplies the work by about ${2 ** degree} (roughly n${degree === 2 ? '²' : degree === 3 ? '³' : `^${degree}`}). Long inputs can stall a server.` };
}
