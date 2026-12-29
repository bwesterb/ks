/* Draws the pages of the single graphs and the lists of graphs.
   Everything is worked out from the graph6 code and a little data in the page. */
'use strict';
const DIGITS = '0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ';
const NS = 'http://www.w3.org/2000/svg';

function el(tag, attrs = {}, ...kids) {
  const e = /^(svg|g|path|circle|text)$/.test(tag) ? document.createElementNS(NS, tag) : document.createElement(tag);
  for (const k in attrs) e.setAttribute(k, attrs[k]);
  e.append(...kids);
  return e;
}
const hex = name => [...name].map(c => c.charCodeAt(0).toString(16)).join('');

/* ---- graphs ---- */
function decode(name) {
  const c = [...name].map(x => x.charCodeAt(0) - 63), n = c[0], edges = [], adj = Array.from({ length: n }, () => new Set());
  let k = 0;
  for (let y = 1; y < n; y++) for (let x = 0; x < y; x++, k++)
    if (c[1 + (k / 6 | 0)] >> (5 - k % 6) & 1) { edges.push([x, y]); adj[x].add(y); adj[y].add(x); }
  return { n, edges, adj, ...split(edges, adj) };
}
/* the triangles, and the edges in no triangle */
function split(edges, adj) {
  const bases = [], rest = [];
  for (const [x, y] of edges) {
    const third = [...adj[x]].filter(z => adj[y].has(z));
    if (!third.length) rest.push([x, y]);
    for (const z of third) if (z > y) bases.push([x, y, z]);
  }
  return { bases, rest };
}

/* places the vertices so that distances in the picture follow distances in the graph;
   of several attempts the one with the fewest crossings is kept */
function layout({ n, edges, adj }, tries = 8) {
  const D = adj.map((_, s) => {
    const d = Array(n).fill(4); d[s] = 0;
    for (let ring = [s], k = 1; ring.length; k++) {
      const next = [];
      for (const v of ring) for (const w of adj[v]) if (w !== s && d[w] === 4 && k < 4) { d[w] = k; next.push(w); }
      ring = next;
    }
    return d;
  });
  let seed = 7, best = null, least = Infinity;
  const random = () => (seed = seed * 16807 % 2147483647) / 2147483647;
  const turn = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
  for (let t = 0; t < tries; t++) {
    let P = adj.map(() => [4 * random() - 2, 4 * random() - 2]);
    for (let it = 0; it < 120; it++) P = P.map((p, i) => {
      let x = 0, y = 0, W = 0;
      for (let j = 0; j < n; j++) if (j !== i) {
        const d = D[i][j], w = 1 / (d * d), dx = p[0] - P[j][0], dy = p[1] - P[j][1], r = Math.hypot(dx, dy) || 1e-6;
        x += w * (P[j][0] + d * dx / r); y += w * (P[j][1] + d * dy / r); W += w;
      }
      return [x / W, y / W];
    });
    let bad = 0;
    edges.forEach(([a, b], i) => {
      for (let j = 0; j < i; j++) {
        const [c, d] = edges[j];
        if (a !== c && a !== d && b !== c && b !== d && turn(P[a], P[b], P[c]) * turn(P[a], P[b], P[d]) < 0 && turn(P[c], P[d], P[a]) * turn(P[c], P[d], P[b]) < 0) bad++;
      }
      for (let v = 0; v < n; v++) if (v !== a && v !== b) {   // a vertex on top of an edge is worse
        const L = Math.hypot(P[b][0] - P[a][0], P[b][1] - P[a][1]), s = ((P[v][0] - P[a][0]) * (P[b][0] - P[a][0]) + (P[v][1] - P[a][1]) * (P[b][1] - P[a][1])) / L;
        if (s > 0 && s < L && Math.abs(turn(P[a], P[b], P[v])) / L < .18) bad += 3;
      }
    });
    if (bad < least) { least = bad; best = P; }
  }
  return best;
}

/* the picture of a graph; mark: vertices of an unembeddable part, labels: number the vertices */
function draw(g, { size = 120, labels = false, colour = 'var(--soft)', mark = null, marked = [] } = {}) {
  const P = layout(g), r = labels ? 11 : 3.2, pad = r + 4;
  const xs = P.map(p => p[0]), ys = P.map(p => p[1]), x0 = Math.min(...xs), y0 = Math.min(...ys);
  const w = Math.max(...xs) - x0, h = Math.max(...ys) - y0, k = (size - 2 * pad) / Math.max(w, h);
  const at = P.map(([x, y]) => [(size - k * w) / 2 + k * (x - x0), (size - k * h) / 2 + k * (y - y0)].map(c => c.toFixed(1)));
  const line = vs => 'M' + vs.map(v => at[v].join(' ')).join('L');
  const svg = el('svg', { viewBox: `0 0 ${size} ${size}`, 'aria-hidden': 'true' }), W = labels ? 2 : 1.4;
  const thin = { fill: 'none', 'stroke-width': W, 'stroke-linejoin': 'round' };
  if (g.bases.length) svg.append(el('path', { ...thin, d: g.bases.map(b => line(b) + 'Z').join(''), fill: 'var(--blue2)', stroke: 'var(--blue)' }));
  if (g.rest.length) svg.append(el('path', { ...thin, d: g.rest.map(line).join(''), stroke: colour }));
  if (marked.length) svg.append(el('path', { ...thin, d: marked.map(line).join(''), stroke: 'var(--bad)', 'stroke-width': 2.4 * W }));
  at.forEach(([x, y], v) => {
    const bad = mark && mark.has(v);
    svg.append(el('circle', { cx: x, cy: y, r, fill: bad ? 'var(--bad)' : 'var(--ink)' }));
    if (labels) svg.append(el('text', { x, y: +y + 4, 'text-anchor': 'middle', 'font-size': 12, 'font-weight': 650, fill: 'var(--paper)' }, v));
  });
  return svg;
}

/* ---- the drawing on the sphere, which can be turned ---- */
function sphere(g, rays, labels = true) {
  const R = 170, C = 200, U = rays.map(v => { const l = Math.hypot(...v); return v.map(c => c / l); });
  const svg = el('svg', { viewBox: '0 0 400 400', tabindex: 0, role: 'img', class: 'sphere', 'aria-label': 'The directions as points on a sphere. Turn it with the arrow keys or by dragging.' });
  let a = .55, b = .5;
  function paint() {
    const ca = Math.cos(a), sa = Math.sin(a), cb = Math.cos(b), sb = Math.sin(b);
    const Q = U.map(([x, y, z]) => {
      const p = [-sa * x + ca * y, -sb * (ca * x + sa * y) + cb * z, cb * (ca * x + sa * y) + sb * z];
      return p[2] < 0 ? p.map(c => -c) : p;            // a direction and its opposite are the same
    });
    const at = p => `${(C + R * p[0]).toFixed(1)} ${(C - R * p[1]).toFixed(1)}`;
    const arc = ([v, w]) => {
      const s = [];
      for (let i = 0; i <= 16; i++) { const t = i * Math.PI / 32, c = Math.cos(t), d = Math.sin(t); const p = Q[v].map((q, j) => c * q + d * Q[w][j]), l = Math.hypot(...p); s.push(at(p.map(q => q / l))); }
      return 'M' + s.join('L');
    };
    const inBase = g.bases.flatMap(([x, y, z]) => [[x, y], [y, z], [x, z]]), line = { fill: 'none', 'stroke-width': 2 };
    svg.replaceChildren(el('circle', { cx: C, cy: C, r: R, fill: 'var(--ball)', stroke: 'var(--axis)' }),
      el('path', { ...line, d: g.rest.map(arc).join('') || 'M0 0', stroke: 'var(--pair)' }),
      el('path', { ...line, d: inBase.map(arc).join('') || 'M0 0', stroke: 'var(--blue)' }));
    Q.forEach((p, v) => {
      const [x, y] = at(p).split(' ');
      svg.append(el('circle', { cx: x, cy: y, r: labels ? 11 : 7, fill: 'var(--ink)' }));
      if (labels) svg.append(el('text', { x, y: +y + 4, 'text-anchor': 'middle', 'font-size': 12, 'font-weight': 650, fill: 'var(--paper)' }, v));
    });
  }
  const turn = (da, db) => { a += da; b = Math.max(-1.5, Math.min(1.5, b + db)); paint(); };
  let last = null;
  svg.addEventListener('pointerdown', e => { last = [e.clientX, e.clientY]; svg.setPointerCapture(e.pointerId); });
  svg.addEventListener('pointermove', e => { if (last) { turn((last[0] - e.clientX) / 120, (e.clientY - last[1]) / 120); last = [e.clientX, e.clientY]; } });
  for (const x of ['pointerup', 'pointercancel']) svg.addEventListener(x, () => { last = null; });
  svg.addEventListener('keydown', e => {
    const d = { ArrowLeft: [.15, 0], ArrowRight: [-.15, 0], ArrowUp: [0, -.15], ArrowDown: [0, .15] }[e.key];
    if (d) { e.preventDefault(); turn(...d); }
  });
  paint();
  return svg;
}

/* ---- the reduce script; the inverse of pack_script in code/generateSite.py ---- */
function script(p) {
  const x = Array.from({ length: p.n }, (_, i) => 'v' + i);
  const pairs = s => (s.match(/../g) || []).map(q => `${x[DIGITS.indexOf(q[0])]},${x[DIGITS.indexOf(q[1])]}`);
  for (let i = 0; i < p.x.length; i += 2) x.push(`k(${pairs(p.x.slice(i, i + 2))[0]})`);
  const q = pairs(p.q);
  return `
load_package redlog;
rlset R;

procedure d(x,y);
    (first x) * (first y) +
    (second x) * (second y) +
    (third x) * (third y);

procedure k(x,y);
    {(second x)*(third y) - (third x)*(second y),
     (third x)*(first y) - (first x)*(third y),
     (first x)*(second y) - (second x)*(first y)};

v0c1 := 1; v0c2 := 0; v0c3 := 0;
v1c1 := 0; v1c2 := 1; v1c3 := 0;
` + Array.from({ length: p.n }, (_, i) => `\nv${i} := {v${i}c1, v${i}c2, v${i}c3}; `).join('')
    + p.s.map(l => '\n' + l).join('')
    + q.map((e, i) => `\nneq${i} := k(${e}); `).join('') + p.g + '\nphi := '
    + q.map((_, i) => `\n       (first neq${i} neq 0 or\n        second neq${i} neq 0 or\n        third neq${i} neq 0) and `).join('')
    + pairs(p.d).map(e => `\n       d(${e}) = 0 and `).join('')
    + '\n        true;\nrlqe ' + p.e.map(v => `\n     ex(${v},`).join('') + 'phi' + ')'.repeat(p.e.length) + ';\n';
}

/* ---- a proof with sines; the notation is explained in code/generateSite.py ---- */
function sines(g, text) {
  const left = new Map(), up = [], down = [];
  const pow = n => n > 1 ? el('sup', {}, n) : '', f = (name, u, v, n = 1) => [name + '²(' + u + ',' + v + ')', pow(n)];
  const add = (name, u, v, n) => { const k = [name, ...[u, v].sort((a, b) => a - b)].join(); if (!g.adj[u].has(v)) left.set(k, (left.get(k) || 0) + n); };
  for (const token of text.split(' ')) {
    const [, m, digits] = /^(?:(-?\d+)\*|(?=-))?(-?\w+)$/.exec(token), minus = digits[0] === '-';
    const n = minus ? -1 : +(m || 1), v = [...digits.slice(minus ? 1 : 0)].map(c => DIGITS.indexOf(c)), [a, b, c, d] = v;
    const right = v.length === 4 ? [[a, c], [b, d]] : [[a, c]], cos = v.length === 4 ? [a, d] : [a, b];
    add('cos', ...cos, -n);
    for (const s of right) add('sin', ...s, n);
    const line = el('li', {}, ...f('cos', ...cos), v.length === 4 ? ' = ' : ' ≤ ', ...right.filter(s => !g.adj[s[0]].has(s[1])).flatMap((s, i) => [i ? ' × ' : '', ...f('sin', ...s)]));
    if (n < -1 || n > 1) line.append('  (to the power ' + Math.abs(n) + ')');
    (n > 0 ? up : down).push(line);
  }
  const rest = [...left].filter(([, n]) => n).flatMap(([k, n], i) => { const [name, u, v] = k.split(','); return [i ? ' × ' : '', ...f(name, u, v, n)]; });
  return { up, down, rest, exact: !/(^| )(\d+\*)?\w{3}( |$)/.test(text) };
}

/* ---- the page of one graph ---- */
function page(d) {
  const g = decode(d.name), small = d.section === 'smallGraphs', main = el('main', { class: 'wrap graph' });
  const p = (...kids) => el('p', {}, ...kids), code = t => el('code', {}, t), link = (href, t) => el('a', { href }, t);
  const mark = d.sub && new Set(d.sub[1]), marked = d.sub ? decode(d.sub[0]).edges.map(e => e.map(v => d.sub[1][v])) : [];
  const facts = el('div'), pictures = el('div', { class: 'panels of2' });
  document.body.append(
    el('nav', { class: 'header' }, el('a', { class: 'title', href: '../' }, 'kochen-specker.info'), link('./', small ? 'all small graphs' : 'all candidates')),
    main);
  main.append(el('h1', {}, 'The graph ', code(d.name)), facts, pictures);
  facts.append(p(`${g.n} vertices, ${g.edges.length} edges, ${g.bases.length} triangle${g.bases.length === 1 ? '' : 's'}. ` + (
    !small ? 'It has no 010-colouring, and it is not embeddable.'
    : d.can === true ? 'It is embeddable: every edge can become a right angle.'
    : d.can === false ? 'It is not embeddable.'
    : 'It is not known whether it is embeddable.')));
  pictures.append(el('figure', {}, draw(g, { size: 400, labels: true, mark, marked, colour: 'var(--pair)' }),
    el('figcaption', {}, 'Blue: triangles. Green: the other edges.' + (mark ? ' Red: an unembeddable part.' : ''))));
  if (d.rays) {
    pictures.append(el('figure', {}, sphere(g, d.rays), el('figcaption', {}, 'The same graph on the sphere: every line spans a right angle. Drag to turn it.')));
    main.append(el('h2', {}, 'Coordinates'));
    const k = d.decimals;
    if (k) main.append(p(`These are rounded to ${k} decimals. ` + (d.script ? 'That exact ones exist was decided by Reduce, with the script below.' : 'Exact ones exist very close to these: a calculation with whole numbers proves it.')));
    main.append(el('ol', { start: 0, class: k ? 'embedding long' : 'embedding' }, ...d.rays.map(r => el('li', {}, `(${r.map(c => k ? (c / 10 ** k).toFixed(k) : c).join(', ')})`))));
  }
  if (d.sub) main.append(el('h2', {}, 'Why it is not embeddable'),
    p('It contains ', link(`../smallGraphs/${hex(d.sub[0])}.html`, code(d.sub[0])), ', which is not embeddable. The vertices of that graph, in order, are here:'),
    el('ol', { start: 0, class: 'embedding' }, ...d.sub[1].map(v => el('li', {}, v))));
  const reduce = link('https://reduce-algebra.sourceforge.io/', 'Reduce');
  if (small && d.can === false && !d.sub) {
    main.append(el('h2', {}, 'Why it is not embeddable'));
    if (d.why === 'signs') main.append(p('Suppose every vertex is an arrow in space. Any two arrows then make a sharp, a right or a blunt angle. A computer tried every choice of sharp and blunt, and none fits all the right angles in this graph. ', link('../#signs', 'How that works'), '.'));
    else if (d.why) {
      const s = sines(g, d.why);
      main.append(p('Suppose it is. For every path of three edges ', el('i', {}, 'p, q, r, t'), ', the angles then satisfy cos²(p,t) = sin²(p,r) × sin²(q,t). ', link('../#less', 'More about this'), '.' + (s.exact ? '' : ' And for an edge ab and another vertex w, cos²(w,a) ≤ sin²(w,b).') + ' The sine of a right angle is 1, and is left out here.'),
        p('Multiply these:'), el('ul', { class: 'equations' }, ...s.up));
      if (s.down.length) main.append(p('and divide by these:'), el('ul', { class: 'equations' }, ...s.down));
      main.append(p('Almost everything cancels. What is left is'), el('p', { class: 'eq' }, s.exact ? '1 = ' : '1 ≤ ', ...s.rest),
        p('But none of these numbers is more than 1, and at least one is less. So the graph is not embeddable.'));
    } else main.append(p(reduce, ' decided this, with the script below. We know no shorter reason.'));
    if (d.why) main.append(p(d.script ? 'For the paper, Reduce decided this with the script below. The reason given here was found in December 2026.'
      : 'When the paper was written, this was the only small graph for which it was not known. The reason given here was found in December 2026.'));
  }
  if (d.script) {
    const text = script(d.script), copy = el('button', { type: 'button' }, 'Copy');
    copy.addEventListener('click', () => navigator.clipboard.writeText(text).then(() => { copy.textContent = 'Copied'; }, () => {}));
    main.append(el('details', {}, el('summary', {}, 'Reduce script'),
      p('Whether the graph is embeddable comes down to a formula over the real numbers. This script asks Reduce whether it is true.'),
      copy, el('pre', { class: 'script', tabindex: 0 }, text)));
  }
}

/* ---- lists: tiles that are drawn when they come into view ---- */
function lists() {
  const seen = new IntersectionObserver(es => {
    for (const e of es) if (e.isIntersecting) {
      seen.unobserve(e.target);
      const { name, state } = e.target.dataset;
      e.target.prepend(draw(decode(name), { colour: { y: 'var(--pair)', n: 'var(--bad)' }[state] || 'var(--soft)' }));
    }
  }, { rootMargin: '300px' });
  for (const box of document.querySelectorAll('details[data-graphs]')) {
    const fill = () => {
      if (!box.open || box.querySelector('.tiles')) return;
      const tiles = el('div', { class: 'tiles' });
      for (const s of JSON.parse(box.dataset.graphs)) {
        const name = s.slice(1), a = el('a', { href: hex(name) + '.html', 'data-name': name, 'data-state': s[0] }, el('code', {}, name));
        tiles.append(a); seen.observe(a);
      }
      box.append(tiles);
    };
    box.addEventListener('toggle', fill); fill();
  }
}

const data = document.getElementById('graph');
if (data) page(JSON.parse(data.textContent)); else lists();
