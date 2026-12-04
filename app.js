// lasso: the workbench UI. Matching shown to the user comes from the browser's own RegExp, run in
// a worker that is killed after a deadline; the lasso engine runs alongside it to debug, explain,
// measure backtracking, and check that both engines agree on the current text.

import { parse, walk } from './src/parse.js';
import { compile, exec, matchAll, disassemble, StepLimit } from './src/vm.js';
import { explain, charName } from './src/explain.js';
import { analyze, measure, classify } from './src/redos.js';
import { railroad } from './src/railroad.js';
import { LIBRARY } from './src/library.js';

const $ = (q) => document.querySelector(q);
function h(tag, attrs = {}, ...kids) {
  const el = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (v == null || v === false) continue;
    if (k.startsWith('on')) el.addEventListener(k.slice(2), v);
    else if (k === 'class') el.className = v;
    else if (k === 'text') el.textContent = v;
    else if (typeof v !== 'string' && k in el) el[k] = v;
    else el.setAttribute(k, v === true ? '' : v);
  }
  for (const c of kids.flat(Infinity)) if (c != null && c !== false) el.append(c instanceof Node ? c : String(c));
  return el;
}
const SVG = 'http://www.w3.org/2000/svg';
const sv = (tag, attrs = {}, text) => { const e = document.createElementNS(SVG, tag); for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v); if (text != null) e.textContent = text; return e; };
const LS = {
  get(k, d) { try { const v = localStorage.getItem(k); return v == null ? d : JSON.parse(v); } catch { return d; } },
  set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); } catch { /* storage full */ } },
};
const debounce = (fn, ms) => { let t; return (...a) => { clearTimeout(t); t = setTimeout(() => fn(...a), ms); }; };
const plural = (n, w, pl = `${w}s`) => `${n.toLocaleString()} ${n === 1 ? w : pl}`;
function toast(msg, bad = false) {
  const t = h('div', { class: `toast${bad ? ' bad' : ''}`, role: bad ? 'alert' : 'status', text: msg });
  $('#toasts').append(t);
  setTimeout(() => t.remove(), 4000);
}
async function copy(text, msg = 'Copied') { try { await navigator.clipboard.writeText(text); toast(msg); } catch { toast('The browser blocked the clipboard.', true); } }

// Visible whitespace for showing matched text.
function vis(str, max = 400) {
  const s = str.length > max ? `${str.slice(0, max)}…` : str;
  const span = h('span', { class: 'vis' });
  let buf = '';
  const flush = () => { if (buf) { span.append(buf); buf = ''; } };
  for (const ch of s) {
    const sym = ch === ' ' ? '·' : ch === '\t' ? '→' : ch === '\n' ? '↵' : ch === '\r' ? '␍' : null;
    if (sym) { flush(); span.append(h('span', { class: 'ws', text: sym })); } else buf += ch;
  }
  flush();
  if (!str.length) span.append(h('span', { class: 'undef', text: 'empty' }));
  return span;
}

// ---------- state ----------
const DEFAULT = {
  source: String.raw`(?<user>[\w.+-]+)@(?<domain>[\w-]+(?:\.[\w-]+)+)`,
  flags: 'g',
  text: 'Contact ada@example.com or ops+alerts@mail.example.org.\nNot addresses: @handle, user@, a@b\nSupport: help.desk@example.co.uk',
  replace: '$<user> (at) $<domain>',
  tests: '+ ada@example.com\n+ first.last+tag@sub.example.org\n- not an address\n- user@localhost\n= bob@mail.example.org',
  tab: 'matches',
};
const state = { ...DEFAULT, ...LS.get('lasso.state', {}) };
const persist = debounce(() => LS.set('lasso.state', { ...state, text: state.text.length > 400000 ? '' : state.text }), 300);
let parsed = null, compiled = null, parseError = null, nativeError = null;
let native = { matches: [] };
let parity = null;
let hover = null;
let selected = -1;
let analysis = null, analysisKey = '';
let customSeries = null;
let dbg = null;

const FLAGS = [['g', 'Global: find every match'], ['i', 'Ignore case'], ['m', 'Multiline: ^ and $ match at line breaks'], ['s', 'Dot-all: . matches line breaks'], ['u', 'Unicode: whole characters and \\p{…}'], ['y', 'Sticky: match only where the last match ended'], ['d', 'Indices: report group positions']];
const TABS = [['matches', 'Matches'], ['explain', 'Explain'], ['diagram', 'Diagram'], ['debug', 'Debug'], ['safety', 'Safety'], ['replace', 'Replace'], ['tests', 'Tests'], ['code', 'Code']];

// ---------- the browser's engine, sandboxed ----------
let worker = null, inflight = null, reqSeq = 0;
function runNative(payload) {
  return new Promise((resolve) => {
    if (inflight) { worker?.terminate(); worker = null; inflight(); inflight = null; }
    if (!worker) worker = new Worker('src/worker.js');
    const id = ++reqSeq;
    const timer = setTimeout(() => { worker?.terminate(); worker = null; inflight = null; resolve({ id, timeout: true }); }, 1500);
    inflight = () => { clearTimeout(timer); resolve({ id, superseded: true }); };
    worker.onmessage = (e) => { if (e.data.id !== id) return; clearTimeout(timer); inflight = null; resolve(e.data); };
    worker.postMessage({ ...payload, id });
  });
}

function parseTests() {
  return state.tests.split('\n').map((l) => l.replace(/\r$/, '')).filter((l) => /^[+\-=] /.test(l)).map((l) => ({ kind: l[0], text: l.slice(2) }));
}

let latest = 0;
async function update() {
  persist();
  try { parsed = parse(state.source, state.flags); compiled = compile(parsed); parseError = null; } catch (e) { parsed = null; compiled = null; parseError = e; }
  try { new RegExp(state.source, state.flags); nativeError = null; } catch (e) { nativeError = e.message.replace(/^Invalid regular expression: /, ''); }
  if (analysisKey !== state.source + state.flags) { analysis = null; customSeries = null; }
  if (dbg && dbg.key !== state.source + state.flags + state.text) dbg = null;
  drawPattern();
  drawFlags();
  if (nativeError) { native = { matches: [], error: nativeError }; parity = null; drawAll(); return; }
  const ticket = ++latest;
  const res = await runNative({ source: state.source, flags: state.flags, text: state.text, replace: state.replace, tests: parseTests() });
  if (ticket !== latest || res.superseded) return;
  native = res.timeout ? { matches: [], timeout: true } : res;
  parity = checkParity();
  drawAll();
}
const updateSoon = debounce(update, 140);

function checkParity() {
  if (!compiled || native.error || native.timeout) return null;
  if (state.text.length > 30000) return { skipped: true };
  try {
    const r = matchAll(compiled, state.text, { limit: 400000, max: 5000 });
    const nm = native.matches;
    const same = r.matches.length === nm.length && r.matches.every((m, k) => m.index === nm[k].index && m.end === nm[k].end && m.groups.every((g, j) => JSON.stringify(g) === JSON.stringify(nm[k].groups[j] ?? null)));
    return { same, steps: r.steps };
  } catch (e) {
    if (e instanceof StepLimit) return { limited: true };
    throw e;
  }
}

// ---------- pattern bar ----------
const pat = $('#pat'), patHl = $('#pat-hl');
function groupPrefix(n) {
  if (n.type === 'Look') return n.behind ? 4 : 3;
  if (!n.capture) return 3;
  return n.name ? 4 + n.name.length : 1;
}
function drawPattern() {
  const src = state.source;
  const cls = new Array(src.length).fill('');
  const mark = (a, b, c) => { for (let i = Math.max(0, a); i < Math.min(b, src.length); i++) cls[i] = c; };
  if (parsed) {
    walk(parsed.ast, (n) => {
      if (n.type === 'Group' || n.type === 'Look') {
        const c = n.type === 'Look' ? 't-anc' : n.capture ? `t-g${(n.index - 1) % 6}` : 'muted';
        mark(n.start, n.start + groupPrefix(n), c);
        mark(n.end - 1, n.end, c);
      } else if (n.type === 'Quant') mark(n.qStart, n.end, 't-q');
      else if (['Set', 'Class', 'Prop', 'Dot'].includes(n.type)) mark(n.start, n.end, 't-cls');
      else if (n.type === 'Backref' || (n.type === 'Char' && n.escaped)) mark(n.start, n.end, 't-esc');
      else if (n.type === 'Assert') mark(n.start, n.end, 't-anc');
      else if (n.type === 'Alt') n.bars.forEach((b) => mark(b, b + 1, 't-alt'));
    });
  }
  const errPos = parseError && !parseError.unsupported ? parseError.pos : -1;
  const frag = [];
  let run = '', runCls = null;
  const flush = () => { if (run) frag.push(h('span', { class: runCls || '', text: run })); run = ''; };
  for (let i = 0; i < src.length; i++) {
    let c = cls[i];
    if (hover && i >= hover[0] && i < hover[1]) c += ' t-hi';
    if (nativeError && i === errPos) c += ' t-err';
    if (c !== runCls) { flush(); runCls = c; }
    run += src[i];
  }
  flush();
  if (nativeError && errPos >= src.length) frag.push(h('span', { class: 't-err', text: ' ' }));
  patHl.replaceChildren(...frag);
  syncPatScroll();
  const st = $('#pat-status');
  const err = $('#pat-error');
  if (nativeError) {
    st.replaceChildren(h('span', { class: 'bad', text: 'Syntax error' }));
    err.hidden = false;
    const pos = errPos >= 0 ? errPos : null;
    err.textContent = pos === null ? nativeError : `${nativeError}\n${' '.repeat(pos)}^`;
  } else err.hidden = true;
}
function syncPatScroll() { patHl.style.transform = `translateX(${-pat.scrollLeft}px)`; }
pat.addEventListener('input', () => { state.source = pat.value; hover = null; update(); });
for (const ev of ['scroll', 'keyup', 'click', 'select']) pat.addEventListener(ev, syncPatScroll);

function drawFlags() {
  $('#flags').replaceChildren(...FLAGS.map(([f, title]) => h('button', {
    'aria-pressed': String(state.flags.includes(f)), title, 'aria-label': title,
    onclick: () => { state.flags = state.flags.includes(f) ? state.flags.replace(f, '') : [...state.flags + f].sort((a, b) => 'dgimsuy'.indexOf(a) - 'dgimsuy'.indexOf(b)).join(''); update(); },
  }, f)));
}

// ---------- text with highlights ----------
const textEl = $('#text'), backdrop = $('#backdrop');
textEl.addEventListener('input', () => { state.text = textEl.value; selected = -1; drawBackdrop(); updateSoon(); });
textEl.addEventListener('scroll', () => { backdrop.scrollTop = textEl.scrollTop; });
$('#btn-clear-text').onclick = () => { textEl.value = ''; state.text = ''; update(); textEl.focus(); };

function drawBackdrop() {
  const text = state.text;
  const n = text.length;
  $('#text-info').textContent = `${plural(n, 'character')} · ${plural(text ? text.split('\n').length : 0, 'line')}`;
  if (n > 300000) { backdrop.textContent = ''; return; }
  const ms = native.matches || [];
  const matchAt = new Int32Array(n).fill(-1), groupAt = new Int8Array(n).fill(-1);
  const empties = new Map();
  ms.forEach((m, k) => {
    if (m.end > n) return;
    for (let i = m.index; i < m.end; i++) matchAt[i] = k;
    if (m.end === m.index) empties.set(m.index, k);
    m.groups.forEach((g, j) => { if (g && g[1] <= n) for (let i = g[0]; i < g[1]; i++) groupAt[i] = j % 6; });
  });
  const out = [];
  let i = 0;
  while (i <= n) {
    if (empties.has(i)) out.push(h('span', { class: 'empty' }));
    if (i === n) break;
    const mk = matchAt[i], gk = groupAt[i];
    let j = i + 1;
    while (j < n && matchAt[j] === mk && groupAt[j] === gk && !empties.has(j)) j++;
    const seg = text.slice(i, j);
    if (mk < 0) out.push(seg);
    else out.push(h('mark', { class: `${mk === selected ? 'sel' : `m${mk % 2}`}${gk >= 0 ? ` u${gk}` : ''}`, text: seg }));
    i = j;
  }
  if (text.endsWith('\n') || !text) out.push(' ');
  backdrop.replaceChildren(...out);
  backdrop.scrollTop = textEl.scrollTop;
}

// ---------- tabs ----------
function drawTabs() {
  const badge = (t) => {
    if (t === 'matches' && !native.error && !native.timeout) return h('span', { class: 'badge', text: String(native.matches.length) });
    if (t === 'safety' && analysis) { const k = analysis.verdict.kind; return k === 'linear' ? null : h('span', { class: `badge ${k === 'exponential' ? 'bad' : 'warn'}`, text: '!' }); }
    if (t === 'tests' && native.tests) { const fails = testResults().filter((r) => !r.pass).length; return fails ? h('span', { class: 'badge bad', text: String(fails) }) : null; }
    return null;
  };
  $('#tabs').replaceChildren(...TABS.map(([id, label]) => h('button', { role: 'tab', 'aria-selected': String(state.tab === id), onclick: () => { state.tab = id; persist(); drawAll(); } }, label, badge(id))));
}

function drawAll() {
  drawBackdrop();
  drawTabs();
  const body = $('#tab-body');
  const fn = { matches: renderMatches, explain: renderExplain, diagram: renderDiagram, debug: renderDebug, safety: renderSafety, replace: renderReplace, tests: renderTests, code: renderCode }[state.tab];
  body.replaceChildren(...[fn()].flat().filter(Boolean));
  drawStatus();
  $('#pat-status').hidden = false;
  if (!nativeError) {
    const st = $('#pat-status');
    if (native.timeout) st.replaceChildren(h('span', { class: 'bad', text: '⏱ stopped after 1.5 s' }));
    else st.textContent = `${plural(native.matches.length, 'match', 'matches')}${native.ms != null ? ` · ${native.ms < 1 ? '<1' : native.ms.toFixed(1)} ms` : ''}`;
  }
}

function drawStatus() {
  const parts = [];
  if (parseError?.unsupported) parts.push(h('span', { text: `lasso engine: ${parseError.message}. Matching still works (browser engine).` }));
  else if (parity?.same) parts.push(h('span', { class: 'ok', text: `✓ lasso engine agrees with the browser on this text (${plural(parity.steps, 'step')})` }));
  else if (parity && parity.same === false) parts.push(h('span', { class: 'bad', text: '✕ lasso engine and the browser disagree on this text: please report the pattern' }));
  else if (parity?.limited) parts.push(h('span', { class: 'bad', text: 'lasso engine stopped after 400,000 steps on this text: heavy backtracking, see Safety' }));
  if (native.timeout) parts.push(h('span', { class: 'bad', text: 'The browser engine ran over 1.5 s and was stopped (catastrophic backtracking?)' }));
  parts.push(h('span', { text: 'Matching runs in a sandboxed worker' }));
  $('#status').replaceChildren(...parts);
}

const groupLabel = (j) => (parsed?.groupNames[j + 1] ? parsed.groupNames[j + 1] : `#${j + 1}`);
function selectMatch(k) {
  selected = k;
  const m = native.matches[k];
  drawBackdrop();
  textEl.focus();
  textEl.setSelectionRange(m.index, m.end);
  if (state.tab === 'matches') drawAll();
}

function renderMatches() {
  if (native.error) return h('div', { class: 'desc', text: 'Fix the syntax error above to see matches.' });
  if (native.timeout) return h('div', {}, h('p', { class: 'desc', text: 'The browser’s engine took longer than 1.5 seconds on this text and was stopped. That is the signature of catastrophic backtracking.' }), h('button', { onclick: () => { state.tab = 'safety'; drawAll(); } }, 'Open the Safety tab'));
  const ms = native.matches;
  if (!ms.length) return [h('p', { class: 'desc', text: state.text ? 'No match in the test text.' : 'Type some test text on the left.' }), state.text && compiled ? h('button', { onclick: () => { state.tab = 'debug'; drawAll(); } }, 'Debug why it does not match') : null];
  const nGroups = ms[0].groups.length;
  return [
    h('p', { class: 'desc', text: `${plural(ms.length, 'match', 'matches')}${ms.length >= 5000 ? ' (stopped at 5,000)' : ''}${nGroups ? `, each with ${plural(nGroups, 'group')}` : ''}. Click a row to select it in the text.` }),
    h('table', { class: 'grid' }, h('thead', {}, h('tr', {}, h('th', { text: '#' }), h('th', { text: 'At' }), h('th', { text: 'Match' }), nGroups ? h('th', { text: 'Groups' }) : null)),
      h('tbody', {}, ms.slice(0, 500).map((m, k) => h('tr', { class: 'click', 'aria-selected': String(k === selected), onclick: () => selectMatch(k) },
        h('td', { text: String(k + 1) }), h('td', { text: `${m.index}–${m.end}` }), h('td', {}, vis(state.text.slice(m.index, m.end))),
        nGroups ? h('td', {}, m.groups.map((g, j) => h('div', {}, h('span', { class: 'gname' }, h('i', { class: `c${j % 6}` }), groupLabel(j)), g ? vis(state.text.slice(g[0], g[1]), 120) : h('span', { class: 'undef', text: 'did not take part' })))) : null)))),
    ms.length > 500 ? h('p', { class: 'hint', text: `Showing the first 500 of ${ms.length.toLocaleString()}.` }) : null,
  ];
}

function needEngine() {
  return h('p', { class: 'desc', text: parseError ? (parseError.unsupported ? `This needs the lasso engine, which does not support this pattern: ${parseError.message}.` : 'Fix the syntax error first.') : 'Type a pattern.' });
}
function hoverable(el, a, b) {
  el.addEventListener('mouseenter', () => { hover = [a, b]; drawPattern(); });
  el.addEventListener('mouseleave', () => { hover = null; drawPattern(); });
  return el;
}

function renderExplain() {
  if (!parsed) return needEngine();
  const { root, notes } = explain(parsed);
  const item = (n) => {
    const li = h('li', {}, hoverable(h('div', {}, h('span', { text: n.text }), h('code', { text: state.source.slice(n.start, n.end).slice(0, 40) })), n.start, n.end));
    if (n.kids.length) li.append(h('ul', { class: 'tree' }, n.kids.map(item)));
    return li;
  };
  return [notes.length ? h('ul', { class: 'notes' }, notes.map((t) => h('li', { text: t }))) : null,
    h('p', { class: 'hint', text: 'Hover a line to see the part of the pattern it describes.' }), h('ul', { class: 'tree' }, item(root))];
}

function renderDiagram() {
  if (!parsed) return needEngine();
  const svg = railroad(parsed);
  svg.addEventListener('mouseover', (e) => { const t = e.target.closest('[data-start]'); if (t) { hover = [+t.dataset.start, +t.dataset.end]; drawPattern(); } });
  svg.addEventListener('mouseleave', () => { hover = null; drawPattern(); });
  return [h('p', { class: 'hint', text: 'Follow the track from left to right; every path that reaches the end is a way to match. Loops underneath repeat, bypasses over the top skip.' }), h('div', { class: 'rr-wrap' }, svg)];
}

// ---------- debugger ----------
function renderDebug() {
  if (!compiled) return needEngine();
  const key = state.source + state.flags + state.text;
  const firstMatch = native.matches?.[selected >= 0 ? selected : 0];
  const startInput = h('input', { type: 'number', min: '0', max: String(state.text.length), value: String(dbg?.start ?? firstMatch?.index ?? 0), 'aria-label': 'Start position' });
  const searchBox = h('input', { type: 'checkbox', checked: dbg ? dbg.search : !firstMatch });
  const go = () => {
    const start = Math.max(0, Math.min(state.text.length, +startInput.value || 0));
    const trace = [];
    let res, limited = false;
    try { res = exec(compiled, state.text, searchBox.checked ? { from: start, trace, limit: 300000 } : { only: start, trace, limit: 300000 }); } catch (e) { if (!(e instanceof StepLimit)) throw e; limited = true; }
    dbg = { key, start, search: searchBox.checked, trace, res, limited, i: 0, playing: false };
    drawAll();
  };
  const controls = h('div', { class: 'dbg-controls' }, h('span', { class: 'hint', text: 'Attempt at position' }), startInput,
    h('label', { class: 'hint' }, searchBox, ' keep searching forward'), h('button', { class: 'primary', onclick: go }, dbg ? 'Run again' : 'Step through'));
  const intro = h('p', { class: 'desc', text: 'Runs the pattern on the lasso engine and records every step: which instruction ran, where in the text it was, and every backtrack.' });
  if (!dbg || dbg.key !== key) return [intro, controls];
  const { trace, res, limited } = dbg;
  const summary = limited ? `Stopped after 300,000 steps: this pattern backtracks heavily here (see Safety). Showing the first ${trace.length.toLocaleString()} events.`
    : res.match ? `Matched ${JSON.stringify(state.text.slice(res.match.index, res.match.end).slice(0, 60))} at ${res.match.index} in ${plural(res.steps, 'step')}, ${plural(res.backtracks, 'backtrack')}.`
      : `No match ${dbg.search ? `from position ${dbg.start} onward` : `at position ${dbg.start}`}: ${plural(res.steps, 'step')}, ${plural(res.backtracks, 'backtrack')}.`;
  const progs = [compiled.main, ...compiled.subs];
  const slider = h('input', { type: 'range', min: '0', max: String(Math.max(0, trace.length - 1)), value: String(dbg.i), 'aria-label': 'Step' });
  const view = h('div');
  const show = (i) => { dbg.i = i; slider.value = String(i); view.replaceChildren(...stepView(i, progs)); };
  slider.addEventListener('input', () => show(+slider.value));
  let timer = null;
  const play = h('button', { class: 'icon', title: 'Play', 'aria-label': 'Play', onclick: () => {
    if (timer) { clearInterval(timer); timer = null; play.textContent = '▶'; return; }
    play.textContent = '❚❚';
    timer = setInterval(() => { if (!slider.isConnected || dbg.i >= trace.length - 1) { clearInterval(timer); timer = null; play.textContent = '▶'; return; } show(dbg.i + 1); }, 1000 / +speed.value);
  } }, '▶');
  const speed = h('select', { 'aria-label': 'Speed' }, [4, 15, 60, 240].map((v) => h('option', { value: String(v), selected: v === 15 }, `${v}/s`)));
  const backs = () => trace.map((e, k) => (e.k === 'back' ? k : -1)).filter((k) => k >= 0);
  const player = h('div', { class: 'player' },
    h('button', { class: 'icon', title: 'First step', 'aria-label': 'First step', onclick: () => show(0) }, '⏮'),
    h('button', { class: 'icon', title: 'Previous step (←)', 'aria-label': 'Previous step', onclick: () => show(Math.max(0, dbg.i - 1)) }, '◀'),
    play,
    h('button', { class: 'icon', title: 'Next step (→)', 'aria-label': 'Next step', onclick: () => show(Math.min(trace.length - 1, dbg.i + 1)) }, '▶|'),
    h('button', { class: 'icon', title: 'Last step', 'aria-label': 'Last step', onclick: () => show(trace.length - 1) }, '⏭'),
    slider, speed,
    h('button', { class: 'small', title: 'Jump to the next backtrack', onclick: () => { const n = backs().find((k) => k > dbg.i); if (n !== undefined) show(n); } }, 'next backtrack'));
  slider.addEventListener('keydown', (e) => { if (e.key === ' ') { e.preventDefault(); play.click(); } });
  show(dbg.i);
  return [intro, controls, h('p', { class: 'desc', text: summary }), player, view, depthChart(trace, slider)];
}

function stepView(i, progs) {
  const e = dbg.trace[i];
  const src = state.source, text = state.text;
  const ins = progs[e.prog]?.[e.pc];
  let attempt = 0;
  for (let k = i; k >= 0; k--) if (dbg.trace[k].k === 'start') { attempt = dbg.trace[k].pos; break; }
  const node = e.k === 'start' ? null : ins?.node;
  const patStrip = h('div', { class: 'strip' }, h('span', { class: 'lbl', text: 'PATTERN' }));
  if (node) patStrip.append(src.slice(0, node.start), h('span', { class: 'cur', text: src.slice(node.start, node.end) || ' ' }), src.slice(node.end));
  else patStrip.append(src);
  const lo = Math.max(0, Math.min(attempt, e.pos) - 40), hi = Math.min(text.length, Math.max(attempt, e.pos) + 60);
  const inStrip = h('div', { class: 'strip' }, h('span', { class: 'lbl', text: `TEXT ${lo ? `(from ${lo})` : ''}` }));
  const a = Math.min(attempt, e.pos), b = Math.max(attempt, e.pos);
  const shown = (s) => s.replace(/\n/g, '↵').replace(/\t/g, '→');
  inStrip.append(shown(text.slice(lo, a)));
  inStrip.append(h('span', { class: `done${attempt === a ? ' start' : ''}`, text: shown(text.slice(a, b)) }));
  inStrip.append(h('span', { class: 'caret', text: shown(text.slice(b, b + 1)) || ' ' }), shown(text.slice(b + 1, hi)));
  const kind = { start: 'new attempt', step: 'step', back: 'backtrack', match: 'match', fail: 'attempt failed' }[e.k];
  const caps = [];
  for (let g = 1; g * 2 < e.caps.length; g++) {
    const s = e.caps[g * 2], t = e.caps[g * 2 + 1];
    caps.push(h('div', {}, h('span', { class: 'gname' }, h('i', { class: `c${(g - 1) % 6}` }), groupLabel(g - 1)), s >= 0 && t >= 0 ? vis(text.slice(Math.min(s, t), Math.max(s, t)), 60) : s >= 0 ? h('span', { class: 'undef', text: `open at ${s}` }) : h('span', { class: 'undef', text: 'not set' })));
  }
  const info = h('dl', { class: 'kv' },
    h('dt', { text: 'Step' }), h('dd', { text: `${(i + 1).toLocaleString()} of ${dbg.trace.length.toLocaleString()}` }),
    h('dt', { text: 'Event' }), h('dd', {}, h('span', { class: `ev ${e.k}`, text: kind })),
    h('dt', { text: 'Instruction' }), h('dd', { text: e.k === 'start' ? `try a match starting at ${e.pos}` : `${e.pc}: ${disassemble(ins, src)}${e.prog ? ` (inside lookaround ${e.prog})` : ''}` }),
    h('dt', { text: 'Position' }), h('dd', { text: `${e.pos}${e.pos < text.length ? ` before ${charName(text.codePointAt(e.pos))}` : ' (end of text)'}` }),
    h('dt', { text: 'Choices saved' }), h('dd', { text: `${e.sp} on the backtrack stack` }),
    caps.length ? h('dt', { text: 'Groups' }) : null, caps.length ? h('dd', {}, caps) : null);
  const list = h('div', { class: 'code-list', 'aria-label': 'Compiled program' });
  let onEl = null;
  progs.forEach((prog, p) => {
    if (p) list.append(h('div', { class: 'sub-title', text: `lookaround sub-program ${p}` }));
    prog.forEach((ins2, k) => {
      const row = h('div', { class: p === e.prog && k === e.pc && e.k !== 'start' ? 'on' : '' }, h('span', { class: 'pc', text: String(k) }), disassemble(ins2, src));
      if (row.className) onEl = row;
      list.append(row);
    });
  });
  requestAnimationFrame(() => { if (onEl && list.isConnected) list.scrollTop = onEl.offsetTop - list.clientHeight / 2; });
  return [patStrip, inStrip, info, h('div', { class: 'sec-head', text: 'COMPILED PROGRAM' }), list];
}

function depthChart(trace, slider) {
  const W = 600, H = 46, n = trace.length;
  const maxSp = Math.max(1, ...trace.map((e) => e.sp));
  const step = Math.max(1, Math.floor(n / 600));
  let d = '';
  for (let k = 0; k < n; k += step) d += `${k ? 'L' : 'M'}${((k / Math.max(1, n - 1)) * W).toFixed(1)},${(H - 2 - (trace[k].sp / maxSp) * (H - 6)).toFixed(1)}`;
  const svg = sv('svg', { class: 'spark', viewBox: `0 0 ${W} ${H}`, preserveAspectRatio: 'none', role: 'img', 'aria-label': 'Backtrack stack depth over time' });
  svg.append(sv('path', { d, class: 'line' }));
  const cur = sv('line', { class: 'cursor', y1: '0', y2: String(H) });
  const place = () => { const x = (+slider.value / Math.max(1, n - 1)) * W; cur.setAttribute('x1', x); cur.setAttribute('x2', x); };
  place();
  slider.addEventListener('input', place);
  svg.append(cur);
  svg.addEventListener('click', (e) => { const r = svg.getBoundingClientRect(); slider.value = String(Math.round(((e.clientX - r.left) / r.width) * (n - 1))); slider.dispatchEvent(new Event('input')); });
  return h('div', { class: 'sec' }, h('div', { class: 'sec-head', text: `BACKTRACK STACK DEPTH (max ${maxSp}) · click to jump` }), svg);
}

// ---------- safety ----------
function renderSafety() {
  if (!compiled) return needEngine();
  const key = state.source + state.flags;
  if (!analysis || analysisKey !== key) {
    setTimeout(() => {
      if (analysisKey === key && analysis) return;
      try { analysis = analyze(compiled); } catch (e) { analysis = { error: e.message, findings: [], verdict: { kind: 'linear', text: '' } }; }
      analysisKey = key;
      if (state.tab === 'safety') drawAll(); else drawTabs();
    }, 30);
    return h('p', { class: 'desc', text: 'Measuring how the work grows with longer inputs…' });
  }
  const v = analysis.verdict;
  const out = [h('div', { class: `verdict ${v.kind}` }, h('span', { class: 'badge', text: { linear: 'SAFE', polynomial: 'SLOW', exponential: 'DANGEROUS' }[v.kind] }), h('div', {}, h('div', { text: v.text }),
    h('div', { class: 'hint', text: v.kind === 'linear' ? 'No input makes this pattern do disproportionate work.' : 'An attacker who controls the text can make a server spend seconds or hours on one match: a ReDoS (regular-expression denial of service).' })))];
  const series = [];
  analysis.findings.forEach((f, k) => {
    series.push({ name: `finding ${k + 1}`, points: f.points });
    const n = f.verdict.kind === 'exponential' ? 26 : 3000;
    const attack = f.attack.prefix + f.attack.pump.repeat(n) + f.attack.suffix;
    out.push(h('div', { class: 'finding' },
      h('div', { class: 'sec-head', text: `FINDING ${k + 1} · ${f.verdict.kind.toUpperCase()}` }),
      hoverable(h('p', {}, h('code', { text: state.source.slice(f.node.start, f.node.end) })), f.node.start, f.node.end),
      h('p', { class: 'desc', text: f.message }),
      h('p', { class: 'hint', text: `Attack: ${JSON.stringify(f.attack.prefix)} + ${JSON.stringify(f.attack.pump)} × n + ${JSON.stringify(f.attack.suffix)}. ${f.verdict.text}` }),
      h('button', { class: 'small', onclick: () => { textEl.value = attack; state.text = attack; update(); toast(`Put a ${attack.length}-character attack string in the test text`); } }, `Try it on the browser engine (n = ${n})`)));
  });
  if (analysis.baseline) series.push({ name: 'longest repetition', points: analysis.baseline.points });
  if (!analysis.findings.length) out.push(h('p', { class: 'desc', text: analysis.baseline ? 'No risky shapes found (no nested or overlapping repetition). The measurement below confirms linear growth.' : 'This pattern has no unbounded repetition.' }));
  if (customSeries) series.push(customSeries);
  if (series.length) out.push(h('div', { class: 'sec' }, h('div', { class: 'sec-head', text: 'STEPS FOR ONE MATCH ATTEMPT VS INPUT LENGTH (LOG SCALE)' }), chart(series)));
  const pre = h('input', { type: 'text', placeholder: 'prefix', 'aria-label': 'Attack prefix', style: 'width:90px' });
  const pump = h('input', { type: 'text', placeholder: 'repeat', value: analysis.findings[0]?.attack.pump || 'a', 'aria-label': 'Repeated part', style: 'width:90px' });
  const suf = h('input', { type: 'text', placeholder: 'suffix', value: '!', 'aria-label': 'Attack suffix', style: 'width:90px' });
  out.push(h('div', { class: 'sec' }, h('div', { class: 'sec-head', text: 'YOUR OWN ATTACK STRING' }),
    h('div', { class: 'row' }, pre, h('span', { class: 'hint', text: '+' }), pump, h('span', { class: 'hint', text: '× n +' }), suf,
      h('button', { onclick: () => {
        if (!pump.value) return toast('The repeated part cannot be empty', true);
        const points = measure(compiled, pre.value, pump.value, suf.value);
        customSeries = { name: 'your attack', points, verdict: classify(points) };
        drawAll();
      } }, 'Measure')),
    customSeries ? h('p', { class: 'hint', text: `Your attack: ${customSeries.verdict.text}` }) : null,
    h('p', { class: 'hint', text: 'Measured on the lasso engine, one attempt at position 0, up to 3,000,000 steps. A real search retries at every position, which multiplies the work by up to n again.' })));
  return out;
}

function chart(series) {
  const W = 420, H = 190, L = 54, B = 26, T = 8, R = 10;
  const xs = series.flatMap((s) => s.points.map((p) => p.n)), ys = series.flatMap((s) => s.points.map((p) => Math.max(1, p.steps)));
  const x0 = Math.log2(Math.min(...xs)), x1 = Math.log2(Math.max(...xs)) || x0 + 1;
  const y1 = Math.ceil(Math.log10(Math.max(...ys, 10)));
  const X = (n) => L + ((Math.log2(n) - x0) / Math.max(1, x1 - x0)) * (W - L - R);
  const Y = (s) => T + (1 - Math.log10(Math.max(1, s)) / y1) * (H - T - B);
  const svg = sv('svg', { class: 'chart', viewBox: `0 0 ${W} ${H}`, role: 'img', 'aria-label': 'Steps against input length' });
  for (let e = 0; e <= y1; e++) {
    svg.append(sv('line', { class: 'grid', x1: L, x2: W - R, y1: Y(10 ** e), y2: Y(10 ** e) }));
    svg.append(sv('text', { class: 'tick', x: L - 6, y: Y(10 ** e) + 3, 'text-anchor': 'end' }, e < 3 ? String(10 ** e) : e < 6 ? `${10 ** (e - 3)}k` : `${10 ** (e - 6)}M`));
  }
  [...new Set(xs)].forEach((n) => svg.append(sv('text', { class: 'tick', x: X(n), y: H - 8, 'text-anchor': 'middle' }, String(n))));
  svg.append(sv('text', { class: 'tick', x: W - R, y: H - 8 + 0, 'text-anchor': 'end' }, ''));
  svg.append(sv('line', { class: 'axis', x1: L, x2: L, y1: T, y2: H - B }), sv('line', { class: 'axis', x1: L, x2: W - R, y1: H - B, y2: H - B }));
  series.forEach((s, k) => {
    const d = s.points.map((p, i) => `${i ? 'L' : 'M'}${X(p.n).toFixed(1)},${Y(p.steps).toFixed(1)}`).join('');
    svg.append(sv('path', { d, class: `ln s${k % 4}` }));
    s.points.forEach((p) => { const c = sv('circle', { cx: X(p.n), cy: Y(p.steps), r: 3.5, class: `pt s${k % 4}` }); c.append(sv('title', {}, `${s.name}: n = ${p.n}, ${p.capped ? 'over ' : ''}${p.steps.toLocaleString()} steps`)); svg.append(c); });
  });
  const legend = h('div', { class: 'legend' }, series.map((s, k) => h('span', {}, h('i', { style: `background:var(--${['g4', 'g0', 'g3', 'g2'][k % 4]})` }), s.name)), h('span', { class: 'muted', text: 'x: repeats (n), y: steps' }));
  return h('div', {}, svg, legend);
}

// ---------- replace, tests, code ----------
function renderReplace() {
  const input = h('input', { type: 'text', value: state.replace, 'aria-label': 'Replacement', style: 'width:100%', oninput: debounce((e) => { state.replace = e.target.value; update(); }, 200) });
  const result = native.replaced;
  return [h('p', { class: 'desc', text: 'Replacement text. $1 or $<name> inserts a group, $& the whole match, $` and $\' the text before and after, $$ a dollar sign.' }),
    input,
    h('div', { class: 'sec-head', style: 'margin-top:14px', text: state.flags.includes('g') ? 'RESULT (EVERY MATCH REPLACED)' : 'RESULT (FIRST MATCH ONLY: ADD g FOR ALL)' }),
    result == null ? h('p', { class: 'hint', text: native.timeout ? 'Stopped: the pattern took too long.' : '—' }) : h('div', { class: 'strip', style: 'white-space:pre-wrap' }, result),
    result != null ? h('button', { class: 'small', onclick: () => copy(result, 'Result copied') }, 'Copy result') : null];
}

function testResults() {
  const cases = parseTests();
  return cases.map((c, k) => {
    const r = native.tests?.[k];
    const pass = !r ? false : c.kind === '+' ? r.matched : c.kind === '-' ? !r.matched : r.full;
    return { ...c, r, pass };
  });
}
function renderTests() {
  const ta = h('textarea', { class: 'plain', rows: '7', spellcheck: 'false', style: 'width:100%', 'aria-label': 'Test cases', oninput: debounce((e) => { state.tests = e.target.value; update(); }, 250) });
  ta.value = state.tests;
  const res = testResults();
  const passed = res.filter((r) => r.pass).length;
  return [h('p', { class: 'desc' }, 'One case per line. ', h('code', { text: '+ text' }), ' must match, ', h('code', { text: '- text' }), ' must not, ', h('code', { text: '= text' }), ' must match the whole line.'),
    ta,
    res.length ? h('div', { class: 'sec-head', style: 'margin-top:14px', text: `${passed} OF ${res.length} PASSING` }) : null,
    h('table', { class: 'grid' }, h('tbody', {}, res.map((r) => h('tr', {},
      h('td', {}, h('span', { class: r.pass ? 'result-ok' : 'result-bad', text: r.pass ? '✓' : '✕' })),
      h('td', { text: { '+': 'should match', '-': 'should not match', '=': 'whole line' }[r.kind] }),
      h('td', {}, vis(r.text, 120)),
      h('td', {}, r.r?.match != null ? vis(r.r.match, 60) : h('span', { class: 'undef', text: r.r ? 'no match' : '…' }))))))];
}

function escapeSlashes(src) {
  let out = '', inClass = false;
  for (let i = 0; i < src.length; i++) {
    const c = src[i];
    if (c === '\\') { out += c + (src[i + 1] ?? ''); i++; continue; }
    if (c === '[') inClass = true; else if (c === ']') inClass = false;
    out += c === '/' && !inClass ? '\\/' : c;
  }
  return out;
}
function renderCode() {
  const src = state.source, f = state.flags;
  const named = parsed?.groupNames.some(Boolean);
  const hasLook = /\(\?<?[=!]/.test(src), hasBack = parsed ? (() => { let b = false; walk(parsed.ast, (n) => { if (n.type === 'Backref') b = true; }); return b; })() : /\\[1-9]|\\k</.test(src);
  const hasProp = /\\[pP]\{/.test(src);
  const lookbehindVar = parsed ? (() => { let v = false; walk(parsed.ast, (n) => { if (n.type === 'Look' && n.behind) walk(n.body, (m) => { if (m.type === 'Quant' && m.min !== m.max) v = true; }); }); return v; })() : false;
  const snippet = (title, code, warnings = []) => h('div', { class: 'snippet' }, h('div', { class: 'sec-head', text: title }), h('pre', { text: code }), h('button', { class: 'small copy', onclick: () => copy(code, `${title} copied`) }, 'Copy'), warnings.map((w) => h('div', { class: 'warnline', text: `⚠ ${w}` })));
  const js = `const re = /${escapeSlashes(src)}/${f};\n${f.includes('g') ? `for (const m of text.matchAll(re)) {\n  console.log(m.index, m[0]${named ? ', m.groups' : ''});\n}` : `const m = re.exec(text);\nif (m) console.log(m.index, m[0]${named ? ', m.groups' : ''});`}`;
  const py = src.replace(/\(\?<(?![=!])/g, '(?P<').replace(/\\k<([^>]+)>/g, '(?P=$1)');
  const pyQuote = !py.includes("'") ? `r'${py}'` : !py.includes('"') ? `r"${py}"` : `r'''${py}'''`;
  const pyFlags = [f.includes('i') && 're.IGNORECASE', f.includes('m') && 're.MULTILINE', f.includes('s') && 're.DOTALL', !f.includes('u') && 're.ASCII'].filter(Boolean);
  const pyCode = `import re\n\npattern = re.compile(${pyQuote}${pyFlags.length ? `, ${pyFlags.join(' | ')}` : ''})\n${f.includes('g') ? 'for m in pattern.finditer(text):\n    print(m.start(), m.group(0))' : 'm = pattern.search(text)\nif m:\n    print(m.start(), m.group(0))'}`;
  const pyWarn = [hasProp && 'Python’s re has no \\p{…}; use the third-party "regex" module.', lookbehindVar && 'Python’s re needs fixed-width lookbehind.', f.includes('y') && 'No sticky flag in Python: use pattern.match(text, pos).'].filter(Boolean);
  const goInline = ['i', 'm', 's'].filter((x) => f.includes(x)).join('');
  const goSrc = (goInline ? `(?${goInline})` : '') + src.replace(/\(\?<(?![=!])/g, '(?P<');
  const goCode = `re := regexp.MustCompile(${goSrc.includes('`') ? JSON.stringify(goSrc) : `\`${goSrc}\``})\n${f.includes('g') ? 'for _, m := range re.FindAllStringIndex(text, -1) {\n\tfmt.Println(m[0], text[m[0]:m[1]])\n}' : 'if loc := re.FindStringIndex(text); loc != nil {\n\tfmt.Println(loc[0], text[loc[0]:loc[1]])\n}'}`;
  const goWarn = [hasLook && 'Go’s RE2 engine has no lookahead or lookbehind.', hasBack && 'Go’s RE2 engine has no back-references.', 'RE2 never backtracks, so ReDoS cannot happen there, at the cost of these features.'].filter(Boolean);
  const javaFlags = [f.includes('i') && 'Pattern.CASE_INSENSITIVE', f.includes('i') && f.includes('u') && 'Pattern.UNICODE_CASE', f.includes('m') && 'Pattern.MULTILINE', f.includes('s') && 'Pattern.DOTALL'].filter(Boolean);
  const javaCode = `Pattern re = Pattern.compile(${JSON.stringify(src)}${javaFlags.length ? `, ${javaFlags.join(' | ')}` : ''});\nMatcher m = re.matcher(text);\n${f.includes('g') ? 'while (m.find()) {\n    System.out.println(m.start() + " " + m.group());\n}' : 'if (m.find()) System.out.println(m.start() + " " + m.group());'}`;
  const javaWarn = [hasProp && 'Java writes Unicode properties as \\p{L} or \\p{IsGreek}; check property names.', lookbehindVar && 'Java needs lookbehind with a bounded length.'].filter(Boolean);
  return [h('p', { class: 'desc', text: 'The same pattern for other languages, with the differences that matter flagged.' }),
    snippet('JAVASCRIPT', js), snippet('PYTHON', pyCode, pyWarn), snippet('GO', goCode, goWarn), snippet('JAVA', javaCode, javaWarn)];
}

// ---------- chrome ----------
const menu = $('#menu-lib');
menu.replaceChildren(...LIBRARY.map((p) => h('button', { role: 'menuitem', onclick: () => {
  closeMenu();
  Object.assign(state, { source: p.source, flags: p.flags, text: p.text });
  pat.value = p.source; textEl.value = p.text; selected = -1; dbg = null;
  update();
  toast(p.note);
} }, h('span', { class: 'm-title', text: p.name }), h('span', { class: 'm-sub', text: `/${p.source}/${p.flags}` }))));
const closeMenu = () => { menu.hidden = true; $('#btn-lib').setAttribute('aria-expanded', 'false'); };
$('#btn-lib').onclick = (e) => { e.stopPropagation(); menu.hidden = !menu.hidden; $('#btn-lib').setAttribute('aria-expanded', String(!menu.hidden)); if (!menu.hidden) menu.querySelector('button')?.focus(); };
document.addEventListener('click', (e) => { if (!menu.hidden && !e.target.closest('.menu-wrap')) closeMenu(); });
menu.addEventListener('keydown', (e) => {
  const items = [...menu.querySelectorAll('button')], i = items.indexOf(document.activeElement);
  if (e.key === 'ArrowDown') { items[(i + 1) % items.length].focus(); e.preventDefault(); }
  if (e.key === 'ArrowUp') { items[(i - 1 + items.length) % items.length].focus(); e.preventDefault(); }
  if (e.key === 'Escape') { closeMenu(); $('#btn-lib').focus(); }
});

async function pipe(bytes, stream) { return new Uint8Array(await new Response(new Blob([bytes]).stream().pipeThrough(stream)).arrayBuffer()); }
$('#btn-share').onclick = async () => {
  const payload = { source: state.source, flags: state.flags, text: state.text.slice(0, 40000), replace: state.replace, tests: state.tests };
  const bytes = await pipe(new TextEncoder().encode(JSON.stringify(payload)), new CompressionStream('deflate-raw'));
  let bin = '';
  for (let i = 0; i < bytes.length; i += 0x8000) bin += String.fromCharCode(...bytes.subarray(i, i + 0x8000));
  copy(`${location.origin}${location.pathname}#r=${btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '')}`, 'Link copied: it contains the pattern, flags and test text');
};
async function openFromHash() {
  const m = /^#r=([A-Za-z0-9_-]+)$/.exec(location.hash);
  if (!m) return;
  try {
    const raw = Uint8Array.from(atob(m[1].replace(/-/g, '+').replace(/_/g, '/')), (c) => c.charCodeAt(0));
    if (raw.length > 1e6) throw new Error('too large');
    const data = JSON.parse(new TextDecoder().decode(await pipe(raw, new DecompressionStream('deflate-raw'))));
    for (const k of ['source', 'text', 'replace', 'tests']) if (typeof data[k] === 'string') state[k] = data[k].slice(0, 400000);
    if (typeof data.flags === 'string') state.flags = [...new Set(data.flags.replace(/[^dgimsuy]/g, ''))].join('');
    history.replaceState(null, '', location.pathname);
    toast('Opened the shared pattern');
  } catch { toast('That link could not be opened.', true); }
}

function showHelp() {
  const dlg = $('#dlg');
  const rows = [['Alt 1 – 8', 'Switch tab'], ['← / →', 'Step back / forward (debugger slider)'], ['Space', 'Play / pause (debugger slider)'], ['?', 'This help']];
  dlg.replaceChildren(h('h2', { text: 'lasso' }),
    h('p', { text: 'A regex workbench with its own step-by-step engine. Matching uses your browser’s engine in a sandboxed worker, so a runaway pattern cannot freeze the page.' }),
    h('div', { class: 'keys' }, rows.flatMap(([k, v]) => [h('span', {}, k.split(' ').map((x) => (['/', '–'].includes(x) ? ` ${x} ` : h('kbd', { text: x })))), h('span', { text: v })])),
    h('div', { class: 'actions' }, h('button', { class: 'primary', onclick: () => dlg.close() }, 'Close')));
  dlg.showModal();
}
$('#btn-help').onclick = showHelp;
$('#btn-theme').onclick = () => {
  const next = document.documentElement.dataset.theme === 'light' ? 'dark' : 'light';
  document.documentElement.dataset.theme = next;
  LS.set('lasso.theme', next);
};
document.addEventListener('keydown', (e) => {
  if (e.altKey && /^[1-8]$/.test(e.key)) { e.preventDefault(); state.tab = TABS[+e.key - 1][0]; persist(); drawAll(); return; }
  if (e.target.closest('input, textarea, select') || $('#dlg').open) return;
  if (e.key === '?') showHelp();
});

// ---------- start ----------
const theme = LS.get('lasso.theme', null);
if (theme) document.documentElement.dataset.theme = theme;
else if (matchMedia('(prefers-color-scheme: light)').matches) document.documentElement.dataset.theme = 'light';
await openFromHash();
pat.value = state.source;
textEl.value = state.text;
update();
