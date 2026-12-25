/* The slider on the front page: how many directions are needed if a right angle may be a little off.
   Without this script the picture of the near miss with 30 directions is shown. */
(() => {
  const box = document.getElementById('tolerance');
  if (!box || typeof NEAR === 'undefined') return;
  const range = box.querySelector('input'), stage = box.querySelector('.stage'), angle = box.querySelector('.angle');
  const pick = c => box.querySelector(c);
  const views = NEAR.map(() => null);
  function show() {
    const i = +range.value, { n, off, rays, pairs } = NEAR[i];
    if (!views[i]) {
      const adj = rays.map(() => new Set());
      for (const [a, b] of pairs) { adj[a].add(b); adj[b].add(a); }
      views[i] = sphere({ n, ...split(pairs, adj) }, rays, false);
    }
    views[i].setAttribute('aria-label', `${n} directions as points on a sphere. Turn it with the arrow keys or by dragging.`);
    stage.replaceChildren(views[i]);
    const deg = off ? off.toFixed(off < 1 ? 2 : 1) + '°' : '0°';
    pick('.off').textContent = deg; pick('.count').textContent = n;
    range.setAttribute('aria-valuetext', `off by at most ${deg}: ${n} directions`);
    pick('.what').textContent = !off ? 'Exactly perpendicular. This is the system of Conway and Kochen, the smallest one known.'
      : n === 4 ? 'Four directions, each at the same angle to the others. Every three count as a triple.'
      : n < 26 ? 'All directions lie on a cone, equally spaced.' + (n < 11 ? ' According to our calculations it cannot be done with fewer.' : ' This is the best we know.')
      : n < 30 ? 'A graph left over from the search for a system of this size. This is the best we know.'
      : 'It looks perfect, but it cannot be repaired: exact algebra shows that this graph is not embeddable.';
    const t = off * Math.PI / 180, R = 78, at = a => `${(20 + R * Math.sin(a)).toFixed(1)} ${(90 - R * Math.cos(a)).toFixed(1)}`;
    angle.replaceChildren(el('path', { d: `M20 90L${at(-t)}A${R} ${R} 0 0 1 ${at(t)}Z`, fill: 'var(--one)', 'fill-opacity': off ? .55 : 0 }),
      el('path', { d: `M20 ${90 - R}V90H${20 + R}`, fill: 'none', stroke: 'var(--ink)', 'stroke-width': 3 }), el('path', { d: 'M20 76H34V90', fill: 'none', stroke: 'var(--ink)', 'stroke-width': 1.5 }));
  }
  range.max = NEAR.length - 1; range.value = 1;
  range.addEventListener('input', show);
  pick('.controls').hidden = false;
  show();
})();
