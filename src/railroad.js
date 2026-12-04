// Railroad (syntax) diagram of a parsed pattern, drawn as SVG. Each element is laid out as a box
// with an axis height where the track enters on the left and leaves on the right; sequences chain
// boxes, alternatives stack them, repetitions add a loop back underneath and optional pieces a
// bypass over the top. Text goes in through text nodes only.

const NS = 'http://www.w3.org/2000/svg';
function el(tag, attrs = {}, text) {
  const e = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) if (v != null) e.setAttribute(k, v);
  if (text != null) e.textContent = text;
  return e;
}
const CH = 7.3, TH = 26;
const track = (d) => el('path', { d, class: 'rr-track' });

function terminal(label, cls, node) {
  const text = label.length > 30 ? `${label.slice(0, 29)}…` : label;
  const w = Math.max(30, text.length * CH + 20);
  return {
    w, h: TH, ay: TH / 2,
    draw(g, x, y) {
      const t = el('g', { class: `rr-term ${cls}`, 'data-start': node?.start, 'data-end': node?.end });
      t.append(el('rect', { x, y, width: w, height: TH, rx: cls === 'lit' ? 13 : 4 }), el('text', { x: x + w / 2, y: y + TH / 2 + 4, 'text-anchor': 'middle' }, text));
      if (label.length > 30) t.append(el('title', {}, label));
      g.append(t);
    },
  };
}

function seq(items) {
  if (!items.length) return { w: 24, h: 10, ay: 5, draw: (g, x, y) => g.append(track(`M${x},${y + 5}h24`)) };
  if (items.length === 1) return items[0];
  const GAP = 16;
  const ay = Math.max(...items.map((i) => i.ay));
  const below = Math.max(...items.map((i) => i.h - i.ay));
  return {
    w: items.reduce((s, i) => s + i.w, 0) + GAP * (items.length - 1), h: ay + below, ay,
    draw(g, x, y) {
      let cx = x;
      items.forEach((it, k) => {
        if (k) { g.append(track(`M${cx - GAP},${y + ay}h${GAP}`)); }
        it.draw(g, cx, y + ay - it.ay);
        cx += it.w + GAP;
      });
    },
  };
}

function choice(alts) {
  const GAP = 10, PAD = 24;
  const inner = Math.max(...alts.map((a) => a.w));
  const tops = [];
  let h = 0;
  for (const a of alts) { tops.push(h); h += a.h + GAP; }
  h -= GAP;
  const ay = alts[0].ay;
  return {
    w: inner + PAD * 2, h, ay,
    draw(g, x, y) {
      const w = inner + PAD * 2;
      alts.forEach((a, k) => {
        const axis = y + tops[k] + a.ay;
        a.draw(g, x + PAD, y + tops[k]);
        if (a.w < inner) g.append(track(`M${x + PAD + a.w},${axis}H${x + PAD + inner}`));
        if (k === 0) {
          g.append(track(`M${x},${y + ay}H${x + PAD}`), track(`M${x + PAD + inner},${y + ay}H${x + w}`));
        } else {
          g.append(track(`M${x},${y + ay}c${PAD * 0.55},0 ${PAD * 0.45},${axis - y - ay} ${PAD},${axis - y - ay}`));
          g.append(track(`M${x + PAD + inner},${axis}c${PAD * 0.55},0 ${PAD * 0.45},${y + ay - axis} ${PAD},${y + ay - axis}`));
        }
      });
    },
  };
}

function optional(item) {
  const PAD = 18, TOP = 16;
  return {
    w: item.w + PAD * 2, h: item.h + TOP, ay: item.ay + TOP,
    draw(g, x, y) {
      const ay = y + TOP + item.ay, w = item.w + PAD * 2;
      g.append(track(`M${x},${ay}H${x + PAD}`), track(`M${x + PAD + item.w},${ay}H${x + w}`));
      g.append(track(`M${x},${ay}c${PAD * 0.7},0 ${PAD * 0.3},${y + 4 - ay} ${PAD},${y + 4 - ay}H${x + w - PAD}c${PAD * 0.7},0 ${PAD * 0.3},${ay - y - 4} ${PAD},${ay - y - 4}`));
      item.draw(g, x + PAD, y + TOP);
    },
  };
}

function loop(item, label) {
  const PAD = 18, BOT = 16;
  const extra = label ? 14 : 0;
  return {
    w: item.w + PAD * 2, h: item.h + BOT + extra, ay: item.ay,
    draw(g, x, y) {
      const ay = y + item.ay, w = item.w + PAD * 2, low = y + item.h + 8;
      g.append(track(`M${x},${ay}H${x + PAD}`), track(`M${x + PAD + item.w},${ay}H${x + w}`));
      g.append(track(`M${x + PAD + item.w},${ay}c${PAD * 0.6},0 ${PAD * 0.6},${low - ay} 0,${low - ay}H${x + PAD}c${-PAD * 0.6},0 ${-PAD * 0.6},${ay - low} 0,${ay - low}`));
      g.append(el('path', { d: `M${x + w / 2 + 4},${low - 4}l-6,4l6,4`, class: 'rr-arrow' }));
      if (label) g.append(el('text', { x: x + w / 2, y: low + 14, 'text-anchor': 'middle', class: 'rr-label' }, label));
      item.draw(g, x + PAD, y);
    },
  };
}

function box(item, label, cls, node) {
  const PX = 10, TOP = 18, PB = 8;
  return {
    w: item.w + PX * 2, h: item.h + TOP + PB, ay: item.ay + TOP,
    draw(g, x, y) {
      const w = item.w + PX * 2, h = item.h + TOP + PB;
      const frame = el('g', { class: `rr-box ${cls}`, 'data-start': node.start, 'data-end': node.end });
      frame.append(el('rect', { x, y, width: w, height: h, rx: 6 }), el('text', { x: x + 8, y: y + 12, class: 'rr-label' }, label));
      g.append(frame);
      g.append(track(`M${x},${y + TOP + item.ay}h${PX}`), track(`M${x + PX + item.w},${y + TOP + item.ay}h${PX}`));
      item.draw(g, x + PX, y + TOP);
    },
  };
}

const CLASS_LABEL = { d: 'digit', D: 'not digit', w: 'word char', W: 'not word char', s: 'whitespace', S: 'not whitespace' };
const ASSERT_LABEL = { '^': 'start', $: 'end', b: 'word boundary', B: 'not boundary' };

export function railroad(parsed) {
  const src = parsed.source;
  const text = (n) => src.slice(n.start, n.end);
  function render(n) {
    switch (n.type) {
      case 'Seq': {
        const out = [];
        for (let k = 0; k < n.items.length; k++) {
          const it = n.items[k];
          if (it.type === 'Char') {
            let e = k;
            while (e + 1 < n.items.length && n.items[e + 1].type === 'Char') e++;
            const str = n.items.slice(k, e + 1).map((c) => String.fromCodePoint(c.cp)).join('');
            out.push(terminal(JSON.stringify(str), 'lit', { start: it.start, end: n.items[e].end }));
            k = e;
          } else out.push(render(it));
        }
        return seq(out);
      }
      case 'Alt': return choice(n.alts.map(render));
      case 'Char': return terminal(JSON.stringify(String.fromCodePoint(n.cp)), 'lit', n);
      case 'Dot': return terminal('any character', 'cls', n);
      case 'Class': return terminal(CLASS_LABEL[n.name], 'cls', n);
      case 'Prop': return terminal(text(n), 'cls', n);
      case 'Set': return terminal(text(n), 'cls', n);
      case 'Assert': return terminal(ASSERT_LABEL[n.kind], 'anc', n);
      case 'Backref': return terminal(`same as ${n.name ? `"${n.name}"` : `#${n.index}`}`, 'ref', n);
      case 'Group': {
        const body = render(n.body);
        return n.capture ? box(body, `group #${n.index}${n.name ? ` ${n.name}` : ''}`, 'cap', n) : body;
      }
      case 'Look': return box(render(n.body), n.behind ? (n.negate ? 'not preceded by' : 'preceded by') : (n.negate ? 'not followed by' : 'followed by'), 'look', n);
      case 'Quant': {
        let body = render(n.body);
        const { min, max, greedy } = n;
        if (max === 0) return terminal('(skipped: {0})', 'anc', n);
        if (max > 1) {
          const label = (min === max ? `${min}×` : `${min}–${max === Infinity ? '∞' : max}×`) + (greedy ? '' : ' lazy');
          body = loop(body, min <= 1 && max === Infinity && greedy ? '' : label);
        } else if (!greedy) body = loop(body, 'lazy');
        return min === 0 ? optional(body) : body;
      }
    }
    return terminal(n.type, 'anc', n);
  }
  const root = render(parsed.ast);
  const M = 18;
  const W = root.w + M * 2 + 20, H = root.h + 24;
  const svg = el('svg', { class: 'railroad', viewBox: `0 0 ${W} ${H}`, width: W, height: H, role: 'img', 'aria-label': 'Railroad diagram of the pattern' });
  const g = el('g');
  const ay = 12 + root.ay;
  g.append(el('circle', { cx: 8, cy: ay, r: 4, class: 'rr-end' }), track(`M12,${ay}H${M + 10}`));
  root.draw(g, M + 10, 12);
  g.append(track(`M${M + 10 + root.w},${ay}H${W - 12}`), el('circle', { cx: W - 8, cy: ay, r: 4, class: 'rr-end' }));
  svg.append(g);
  return svg;
}
