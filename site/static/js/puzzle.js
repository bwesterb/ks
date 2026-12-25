/* The colouring puzzle on the front page.  The picture is there without this script. */
(() => {
  const box = document.getElementById('puzzle'), svg = box && box.querySelector('svg');
  if (!svg || typeof KS31 === 'undefined') return;
  const { at, pairs, bases, name } = KS31, n = at.length, NS = 'http://www.w3.org/2000/svg';
  const near = at.map(() => []);
  for (const [a, b] of pairs) { near[a].push(b); near[b].push(a); }
  const says = box.querySelector('.says'), undo = box.querySelector('.undo'), again = box.querySelector('.again');
  let picks = [], state = {};

  /* everything that follows from the chosen orange points; stops at the first contradiction */
  function follow(picks) {
    const c = new Map(), todo = picks.map(v => [v, 1]);
    while (todo.length) {
      const [v, x] = todo.shift();
      if (c.has(v)) {
        if (c.get(v) === x) continue;
        const w = near[v].find(u => c.get(u) === 1);
        return { c, clash: w === undefined ? [v] : [v, w] };
      }
      c.set(v, x);
      if (x) for (const w of near[v]) todo.push([w, 0]);
      for (const t of bases) {
        if (!t.includes(v)) continue;
        const open = t.filter(u => !c.has(u)), whites = t.filter(u => c.get(u) === 0);
        if (whites.length === 3) return { c, clash: t };
        if (whites.length === 2 && open.length) todo.push([open[0], 1]);
      }
    }
    return { c, clash: null };
  }

  const el = (tag, cls, parent, attrs) => {
    const e = document.createElementNS(NS, tag);
    e.setAttribute('class', cls);
    for (const k in attrs) e.setAttribute(k, attrs[k]);
    return parent.appendChild(e);
  };
  const clash = el('path', '', svg, { d: '' });
  const pts = at.map(([x, y], v) => {
    const g = el('g', 'pt free', svg, { transform: `translate(${x} ${y})`, tabindex: 0, role: 'button' });
    el('circle', 'halo', g, { r: 16 }); el('circle', 'face', g, { r: 9.5 });
    g.addEventListener('click', () => pick(v));
    g.addEventListener('keydown', e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); pick(v); } });
    return g;
  });

  function pick(v) {
    if (picks.includes(v)) picks = picks.filter(u => u !== v);
    else if (state.clash || state.c.has(v)) return;
    else picks.push(v);
    draw();
  }
  function draw() {
    state = follow(picks);
    const { c, clash: bad } = state;
    pts.forEach((g, v) => {
      const x = c.get(v);
      g.setAttribute('class', `pt ${x === undefined ? 'free' : x ? 'one' : 'zero'}${picks.includes(v) ? ' chosen' : ''}`);
      g.setAttribute('aria-label', `direction ${name[v]}, ${x === undefined ? 'not coloured' : x ? 'orange' : 'white'}`);
    });
    clash.setAttribute('class', bad && bad.length > 1 ? 'clash' : '');
    clash.setAttribute('d', bad && bad.length > 1 ? 'M' + bad.map(v => at[v].join(' ')).join('L') + (bad.length === 3 ? 'Z' : '') : '');
    clash.setAttribute('fill', 'none');
    undo.disabled = again.disabled = !picks.length;
    says.className = bad ? 'says stuck' : 'says';
    const left = n - c.size, tries = picks.length === 1 ? 'one choice' : `${picks.length} choices`;
    says.textContent = !picks.length ? 'Tap a point to colour it orange. Whatever follows from the two rules is filled in for you.'
      : bad ? `Stuck after ${tries}: ` + (bad.length === 3 ? 'the three marked directions are mutually perpendicular, and none of them can be orange any more.'
        : bad.length === 2 ? 'the two marked directions are perpendicular, and both are forced to be orange.' : 'one direction would have to be both orange and white.') + ' Undo and try another way.'
      : `${tries[0].toUpperCase() + tries.slice(1)} made, ${left} of the ${n} points still open. Tap another grey point.`;
  }
  undo.addEventListener('click', () => { picks.pop(); draw(); });
  again.addEventListener('click', () => { picks = []; draw(); });
  box.querySelector('.keys').hidden = false;
  draw();
})();
