// Runs the browser's own RegExp off the main thread. A pattern with catastrophic backtracking can
// spin for minutes inside a single exec() call and cannot be interrupted; here the page just
// terminates this worker after a deadline and starts a fresh one.

const MAX_MATCHES = 5000;

function matchesOf(re, text) {
  const out = [];
  const pack = (m) => ({ index: m.index, end: m.index + m[0].length, groups: m.indices ? m.indices.slice(1).map((g) => g || null) : [], named: m.groups ? Object.keys(m.groups) : [] });
  if (!re.global && !re.sticky) { const m = re.exec(text); if (m) out.push(pack(m)); return out; }
  re.lastIndex = 0;
  for (;;) {
    const m = re.exec(text);
    if (!m) break;
    out.push(pack(m));
    if (!re.global || out.length >= MAX_MATCHES) break;
    if (m[0] === '') re.lastIndex = re.unicode && text.codePointAt(re.lastIndex) > 0xffff ? re.lastIndex + 2 : re.lastIndex + 1;
  }
  return out;
}

self.onmessage = (e) => {
  const { id, source, flags, text, replace, tests } = e.data;
  try {
    const withIndices = flags.includes('d') ? flags : `${flags}d`;
    const re = new RegExp(source, withIndices);
    const t0 = performance.now();
    const result = { id, matches: matchesOf(re, text) };
    result.ms = performance.now() - t0;
    if (replace != null) {
      const r2 = new RegExp(source, flags);
      result.replaced = text.replace(r2, replace);
    }
    if (tests) {
      result.tests = tests.map((t) => {
        const r3 = new RegExp(source, flags.replace(/[gy]/g, ''));
        const m = r3.exec(t.text);
        return { matched: !!m, full: !!m && m.index === 0 && m[0].length === t.text.length, match: m ? m[0] : null };
      });
    }
    self.postMessage(result);
  } catch (err) {
    self.postMessage({ id, error: String(err.message || err) });
  }
};
