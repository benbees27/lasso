// Plain-English explanation of a parsed pattern, as a tree whose nodes point back at the pattern
// text they describe (so hovering an explanation can highlight the source).

const NAMED = { 9: 'tab', 10: 'newline', 13: 'carriage return', 32: 'space', 11: 'vertical tab', 12: 'form feed', 0: 'NUL', 8: 'backspace' };
export function charName(cp) {
  if (NAMED[cp]) return NAMED[cp];
  if (cp < 32 || (cp >= 127 && cp < 160)) return `control U+${cp.toString(16).toUpperCase().padStart(4, '0')}`;
  return `"${String.fromCodePoint(cp)}"`;
}
const CLASS_TEXT = {
  d: 'a digit (0–9)', D: 'any character except a digit',
  w: 'a word character (letter, digit or _)', W: 'any character except a letter, digit or _',
  s: 'whitespace (space, tab, line break…)', S: 'any character except whitespace',
};
const plural = (n, w) => `${n} ${w}${n === 1 ? '' : 's'}`;

function count(q) {
  const { min, max } = q;
  let t;
  if (min === 0 && max === Infinity) t = 'zero or more times';
  else if (min === 1 && max === Infinity) t = 'one or more times';
  else if (min === 0 && max === 1) t = 'optionally';
  else if (max === Infinity) t = `${min} or more times`;
  else if (min === max) t = `exactly ${plural(min, 'time')}`;
  else t = `between ${min} and ${max} times`;
  if (min === max) return t;
  return `${t}, ${q.greedy ? 'as many as possible' : 'as few as possible (lazy)'}`;
}

function setItem(it) {
  if (it.k === 'cp') return charName(it.cp);
  if (it.k === 'range') return `${charName(it.lo)} to ${charName(it.hi)}`;
  if (it.k === 'class') return CLASS_TEXT[it.name];
  return `${it.negate ? 'not ' : ''}Unicode ${it.body}`;
}

export function explain(parsed) {
  const { flags } = parsed;
  const icase = flags.includes('i'), multi = flags.includes('m'), dotAll = flags.includes('s');
  const node = (n, text, kids = []) => ({ text, start: n.start, end: n.end, kids });
  const atomText = (n) => {
    switch (n.type) {
      case 'Char': return `${charName(n.cp)}${icase && String.fromCodePoint(n.cp).toLowerCase() !== String.fromCodePoint(n.cp).toUpperCase() ? ' (either case)' : ''}`;
      case 'Dot': return dotAll ? 'any character' : 'any character except a line break';
      case 'Class': return CLASS_TEXT[n.name];
      case 'Prop': return n.negate ? `a character without the Unicode property ${n.body}` : `a character with the Unicode property ${n.body}`;
      case 'Set':
        if (!n.items.length) return n.negate ? 'any character at all' : 'nothing (an empty set never matches)';
        return `${n.negate ? 'one character that is not' : 'one of'}: ${n.items.map(setItem).join(', ')}`;
      case 'Backref': return `the same text that group ${n.name ? `"${n.name}"` : `#${n.index}`} matched`;
      case 'Assert': return { '^': multi ? 'the start of a line' : 'the start of the text', $: multi ? 'the end of a line' : 'the end of the text', b: 'a word boundary', B: 'a position that is not a word boundary' }[n.kind];
      default: return null;
    }
  };
  function go(n) {
    const simple = atomText(n);
    if (simple) return node(n, n.type === 'Assert' ? `Assert ${simple}` : `Match ${simple}`);
    switch (n.type) {
      case 'Seq': {
        if (!n.items.length) return node(n, 'Match nothing (the empty string)');
        const kids = [];
        for (let k = 0; k < n.items.length; k++) {
          const it = n.items[k];
          // Runs of plain characters read better as one string.
          if (it.type === 'Char' && !it.escaped) {
            let e = k;
            while (e + 1 < n.items.length && n.items[e + 1].type === 'Char' && !n.items[e + 1].escaped) e++;
            if (e > k) {
              const text = n.items.slice(k, e + 1).map((c) => String.fromCodePoint(c.cp)).join('');
              kids.push({ text: `Match the text "${text}"${icase ? ' (any case)' : ''}`, start: it.start, end: n.items[e].end, kids: [] });
              k = e;
              continue;
            }
          }
          kids.push(go(it));
        }
        return kids.length === 1 ? kids[0] : node(n, 'In this order:', kids);
      }
      case 'Alt': return node(n, `Either of ${n.alts.length} options:`, n.alts.map((a, k) => ({ ...go(a), text: `Option ${k + 1}: ${go(a).text}` })));
      case 'Group': {
        const inner = go(n.body);
        if (!n.capture) return { ...inner, start: n.start, end: n.end };
        return node(n, `Capture as group #${n.index}${n.name ? ` "${n.name}"` : ''}:`, [inner]);
      }
      case 'Look': {
        const what = n.behind ? (n.negate ? 'Only if NOT preceded by' : 'Only if preceded by') : (n.negate ? 'Only if NOT followed by' : 'Only if followed by');
        return node(n, `${what} (without consuming it):`, [go(n.body)]);
      }
      case 'Quant': {
        const inner = go(n.body);
        if (!inner.kids.length) return node(n, `${inner.text}, ${count(n)}`);
        return node(n, `Repeat ${count(n)}:`, [inner]);
      }
    }
    return node(n, n.type);
  }
  const root = go(parsed.ast);
  const notes = [];
  if (icase) notes.push('Ignore case (i): letters match in either case.');
  if (flags.includes('g')) notes.push('Global (g): find every match, not just the first.');
  if (multi) notes.push('Multiline (m): ^ and $ match at line breaks too.');
  if (dotAll) notes.push('Dot-all (s): the dot also matches line breaks.');
  if (flags.includes('u')) notes.push('Unicode (u): work in whole characters (emoji count as one) and allow \\p{…}.');
  if (flags.includes('y')) notes.push('Sticky (y): only match exactly where the last match ended.');
  if (flags.includes('d')) notes.push('Indices (d): report where each group matched.');
  return { root, notes };
}
