"""Figures for README.md: the setting and the smaller results."""
from fig import *

def rules():
    f = Fig('rules', 860, 250, 'The two rules of a 010-colouring')
    f.text(24, 32, 'What a colouring must do', 16, bold=True)
    def base(x, cols, ok, note):
        P = [(x, 80), (x - 42, 152), (x + 42, 152)]
        f.poly(P, close=True, fill=BLUE2, stroke=BLUE, sw=2)
        for p, c in zip(P, cols):
            f.dot(p, 13, ORANGE if c else '#fff', INK, 1.4); f.text(p[0], p[1] + 5, c, 13, INK, 'middle', bold=True)
        (f.tick if ok else f.cross)((x, 184), 8); f.text(x, 216, note, 12.5, SOFT, 'middle')
    base(90, (1, 0, 0), True, 'exactly one 1'); base(230, (1, 1, 0), False, 'two 1s'); base(370, (0, 0, 0), False, 'no 1')
    f.line((455, 56), (455, 222), stroke=GRID)
    def pair(x, cols, ok, note):
        P = [(x, 86), (x, 148)]; f.line(*P, stroke=AQUA, sw=3)
        for p, c in zip(P, cols):
            f.dot(p, 13, ORANGE if c else '#fff', INK, 1.4); f.text(p[0], p[1] + 5, c, 13, INK, 'middle', bold=True)
        (f.tick if ok else f.cross)((x, 184), 8); f.text(x, 216, note, 12.5, SOFT, 'middle')
    pair(540, (1, 0), True, 'fine'); pair(650, (0, 0), True, 'also fine'); pair(760, (1, 1), False, 'two orthogonal 1s')
    f.text(24, 56, 'three pairwise orthogonal rays: a base', 12.5, SOFT)
    f.text(480, 56, 'two orthogonal rays outside any base', 12.5, SOFT); f.save()

def cubes():
    f = Fig('known-systems', 860, 470, 'The systems of Conway-Kochen and Peres on a cube')
    C = system('ck31'); P = system('peres33')
    full = [(a, b, c) for a in range(-2, 3) for b in range(-2, 3) for c in range(-2, 3)]
    key = lambda v: tuple(round(x, 6) for x in unit(v if next(x for x in v if x) > 0 else [-x for x in v]))
    # the 37 rays: primitive vectors with entries 0, +-1, +-2 on the 5 x 5 grid of a face
    ck = {key(v) for v in C}
    # the 49 grid directions minus those with two entries +-2 and one +-1 are the 37 of the text
    fam = [v for v in full if any(v) and math.gcd(*v) == 1 and sorted(map(abs, v)) != [1, 2, 2]]
    fam = {key(v): v for v in fam}; assert len(fam) == 37 and ck <= set(fam)
    c = Cube(f, 215, 250, 172); c.draw()
    for k, v in fam.items(): 
        if k in ck: f.dot(c.at(v), 7, INK)
        else: f.dot(c.at(v), 6, '#fff', RED, 1.8)
    f.text(24, 34, 'Conway and Kochen: 31 rays', 16, bold=True)
    f.text(24, 54, 'coordinates 0, ±1, ±2;  17 bases, 71 orthogonal pairs', 12.5, SOFT)
    f.key(24, 450, [('dot', INK, 'in the system'), ('ring', RED, '6 of the 37 rays, left out')], horizontal=True)
    c = Cube(f, 640, 250, 172); c.draw(grid=(-.7071, 0, .7071))
    for v in P: f.dot(c.at(v), 7, INK)
    E = graph(P); T, X = split(33, E)
    f.text(450, 34, 'Peres: 33 rays', 16, bold=True)
    f.text(450, 54, 'coordinates 0, ±1, ±√2;  %d bases, %d orthogonal pairs' % (len(T), len(E)), 12.5, SOFT)
    f.text(450, 450, 'A ray is drawn where it leaves the cube.', 12.5, SOFT); f.save()

def sixcases():
    V = system('ck31'); n = 31; E = graph(V); T, X = split(n, E)
    N = [set() for _ in V]
    for a, b in E: N[a].add(b); N[b].add(a)
    def prop(c, v):
        """give v colour 1 and draw conclusions; returns colours and the failure (a base without 1 or a pair of 1s)"""
        c = dict(c); q = [(v, 1)]
        while q:
            v, x = q.pop(0)
            if c.get(v, x) != x:
                w = [u for u in N[v] if c.get(u) == 1]; return c, (v, w[0]) if w else (v,)
            if v in c: continue
            c[v] = x
            if x: q += [(w, 0) for w in N[v]]
            for t in T:
                z = [u for u in t if c.get(u) == 0]; r = [u for u in t if u not in c]
                if len(z) == 3: return c, t
                if len(z) == 2 and r: q.append((r[0], 1))
        return c, None
    f = Fig('six-cases', 860, 760, 'Six cases show that Conway-Kochen has no colouring')
    f.text(24, 34, 'Why the 31 rays of Conway and Kochen cannot be coloured: six cases', 16, bold=True)
    f.text(24, 55, 'Column: which coordinate axis gets colour 1.  Row: which ray of a second base does.  All else is forced.', 12.5, SOFT)
    ax = {i: next(k for k, v in enumerate(V) if [x != 0 for x in v] == [j == i for j in range(3)]) for i in range(3)}
    name = lambda v: '(' + ', '.join('%d' % x for x in V[v]).replace('-', '−') + ')'
    for col, i in enumerate((2, 1, 0)):
        a = ax[i]; c0, bad = prop({}, a); assert bad is None
        # a second base of which one ray is already 0 and both others fail
        t, (p, q) = next((t, fr) for t in T for fr in [[u for u in t if u not in c0]]
                         if len(fr) == 2 and all(prop(c0, u)[1] for u in fr))
        for row, u in enumerate((p, q)):
            c, bad = prop(c0, u); x, y = 150 + 280 * col, 215 + 325 * row
            k = Cube(f, x, y, 104); k.draw()
            if len(bad) > 1:
                pts = [k.at(V[v]) for v in bad]; f.poly(pts, close=len(bad) == 3, fill=RED2 if len(bad) == 3 else 'none', stroke=RED, sw=2.5)
            for v in range(n):
                if v not in c: f.dot(k.at(V[v]), 3.5, '#b9bfc6', '#fff', 1)
            for v, z in c.items():
                f.dot(k.at(V[v]), 7 if z else 5.5, ORANGE if z else '#fff', INK, 1.3)
            for v in (a, u): f.dot(k.at(V[v]), 11, 'none', ORANGE, 2)
            f.text(x, y - 118, name(a) + ' and ' + name(u), 12.5, INK, 'middle', bold=True)
            f.text(x, y + 124, {3: 'base left without a 1', 2: 'two orthogonal 1s', 1: 'ray forced both ways'}[len(bad)], 12.5, RED, 'middle')
    f.key(24, 740, [('dot', ORANGE, 'colour 1 (circled: chosen)'), ('ring', INK, 'colour 0'), ('dot', '#b9bfc6', 'not needed'), ('line', RED, 'contradiction')], horizontal=True)
    f.save()

def ckgraph():
    V = system('ck31'); E = graph(V); T, X = split(31, E)
    f = Fig('ck31-graph', 860, 470, 'The orthogonality graph of Conway-Kochen')
    P = min((fit(layout(31, E, T, seed=s, it=900), 40, 74, 520, 360) for s in range(1, 7)),
            key=lambda P: sum(crossing(P, a, b) for a in E for b in E if a < b))
    draw_graph(f, P, T, X, r=6)
    f.text(24, 34, 'The same system as a graph', 16, bold=True)
    f.text(24, 54, 'One vertex per ray, one edge per orthogonal pair.', 12.5, SOFT)
    f.key(600, 120, [('box', BLUE3, '17 bases (triangles)'), ('line', AQUA, '20 pairs in no base'), ('dot', INK, '31 rays')], gap=28)
    f.lines(600, 230, ['The search works on pictures', 'like this, without coordinates:', '', '1. place the triangles,', '2. add the other edges until no',
                       '    colouring is left,', '3. ask whether real rays exist', '    with these orthogonalities.'], size=13, dy=20); f.save()
def crossing(P, a, b):
    if set(a) & set(b): return 0
    o = lambda p, q, r: (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
    p, q, r, s = P[a[0]], P[a[1]], P[b[0]], P[b[1]]
    return o(p, q, r) * o(p, q, s) < 0 and o(r, s, p) * o(r, s, q) < 0

def squarefree():
    f = Fig('squarefree', 860, 300, 'Why the graph has no four-cycle')
    f.text(24, 34, 'Why there is no square in the graph', 16, bold=True)
    P = [(90, 90), (210, 90), (210, 210), (90, 210)]
    f.poly(P, close=True, stroke=AQUA, sw=3)
    for p, t, d in zip(P, 'abcd', ((-20, -6), (14, -6), (14, 14), (-20, 14))):
        f.dot(p, 8, INK); f.text(p[0] + d[0], p[1] + d[1], t, 15, italic=True)
    f.text(150, 250, 'a and c both orthogonal to b and d', 12.5, SOFT, 'middle')
    s = Sphere(f, 440, 160, 100, look=(1, .45, .5)); s.base()
    a, c = unit((1, -.35, .1)), unit((.55, .8, .05)); m = unit(cross(a, c))
    # b and d must both be the normal of the plane through a and c
    s.circle(a, pi / 2, stroke=BLUE, sw=2); s.circle(c, pi / 2, stroke=BLUE, sw=2)
    s.circle(a, pi / 2, back=True, stroke=BLUE3, sw=1, dash='4 4'); s.circle(c, pi / 2, back=True, stroke=BLUE3, sw=1, dash='4 4')
    if s.z(m) < 0: m = tuple(-x for x in m)
    for v, t in ((a, 'a'), (c, 'c')):
        if s.z(v) < 0: v = tuple(-x for x in v)
        q = s.xy(v); f.dot(q, 6, INK); f.text(q[0] + 9, q[1] + 14, t, 15, italic=True)
    q = s.xy(m); f.dot(q, 8, ORANGE); f.text(q[0] + 12, q[1] - 8, 'b = d', 15, bold=True, italic=True)
    f.lines(590, 110, ['The rays orthogonal to a form a great', 'circle, and so do those orthogonal to c.', 'Two great circles meet in one ray only,',
                       'so b and d are the same ray.', '', 'So the search looks at squarefree', 'graphs only.'], size=13, dy=20); f.save()

def gadget_xy(x, y, k=1.0):
    """the 8-vertex gadget: u, v cannot both be 1"""
    P = dict(u=(0, -120), p2=(-70, -60), q2=(70, -60), p1=(-42, 0), q1=(42, 0), p3=(-70, 60), q3=(70, 60), v=(0, 120))
    return {a: (x + k * b[0], y + k * b[1]) for a, b in P.items()}
GT = [('p1', 'p2', 'p3'), ('q1', 'q2', 'q3')]
GX = [('u', 'p2'), ('u', 'q2'), ('v', 'p3'), ('v', 'q3'), ('p1', 'q1')]
def gadget():
    f = Fig('gadget', 860, 370, 'The 8-vertex gadget')
    f.text(24, 34, 'The 8-vertex gadget: two rays that cannot both be 1', 16, bold=True)
    steps = [({}, 'eight rays, two bases'), (dict(u=1, v=1, p2=0, q2=0, p3=0, q3=0), 'u = v = 1 forces four 0s'),
             (dict(u=1, v=1, p2=0, q2=0, p3=0, q3=0, p1=1, q1=1), 'each base needs its 1')]
    for i, (c, note) in enumerate(steps):
        P = gadget_xy(150 + 280 * i, 190)
        for t in GT: f.poly([P[a] for a in t], close=True, fill=BLUE2, stroke=BLUE, sw=2)
        for a, b in GX: f.line(P[a], P[b], stroke=RED if i == 2 and a == 'p1' else AQUA, sw=5 if i == 2 and a == 'p1' else 2.5)
        for a, p in P.items():
            if a in c: f.dot(p, 11, ORANGE if c[a] else '#fff', INK, 1.4); f.text(p[0], p[1] + 5, c[a], 12.5, INK, 'middle', bold=True)
            else: f.dot(p, 8, INK)
        for a in 'uv': f.text(P[a][0] + 16, P[a][1] + 5, a, 15, italic=True)
        f.text(150 + 280 * i, 346, '%d.  %s' % (i + 1, note), 12.5, SOFT, 'middle')
        if i < 2: f.arrow((275 + 280 * i, 190), (305 + 280 * i, 190))
    f.text(736, 180, 'clash', 12.5, RED, 'middle'); f.save()

def timeline():
    f = Fig('history', 860, 400, 'Bounds on the size of a Kochen-Specker system')
    f.text(24, 34, 'How many rays are needed?', 16, bold=True)
    a = Axes(f, 60, 70, 660, 270, (1990, 2027), (14, 36))
    up = [(1991, 33), (1993, 31), (2027, 31)]; lo = [(2009, 18), (2014, 21), (2016, 22), (2022, 23), (2023, 24), (2026, 25), (2026.8, 28)]
    def steps(L, end):
        P = []
        for i, (x, y) in enumerate(L): P += [(x, y), (L[i + 1][0] if i + 1 < len(L) else end, y)]
        return P
    U, L = steps(up[:2], 2027), steps(lo, 2027)
    f.poly([a.p(*q) for q in [(2009, 31), (2027, 31)] + L[::-1]], close=True, fill=PALE)
    a.ygrid([15, 20, 25, 30, 35]); a.xticks([1990, 2000, 2010, 2020]); a.bottom(); a.titles(y='rays')
    a.plot(U, ORANGE); a.plot(L, BLUE)
    for q in up[:2]: f.dot(a.p(*q), 5, ORANGE)
    for q in lo + [(2026.8, 26)]: f.dot(a.p(*q), 5, AQUA if q[1] in (25, 28) else BLUE)
    f.dot(a.p(2026.8, 27), 5, BLUE)
    f.dot(a.p(2026.8, 29), 4.5, '#fff', BLUE, 2.5)
    T = lambda x, y, t, dx, dy, an='start', **k: f.text(a.X(x) + dx, a.Y(y) + dy, t, 12, k.get('c', INK), an)
    T(1991, 33, 'Penrose; Peres: 33', 8, -8); T(1993, 31, 'Conway and Kochen: 31', 10, -10)
    T(2009, 18, 'Arends, Ouaknine, Wampler: 18', -8, 5, 'end'); T(2014, 21, 'Uijlen and Westerbaan: 21, then 22', -10, 2, 'end')
    T(2022, 23, 'Li, Bright, Ganesh; Kirchweger, Peitl, Szeider: 23, 24', -10, -4, 'end'); T(2026, 25, 'Li and Ganesh: 25', 24, 10); T(2026.8, 26, 'Yu: 26', 12, 4); T(2026.8, 27, 'ZchengH20: 27', 12, 4); T(2026.8, 28, 'Kirchweger et al.: 28', 12, 4)
    T(2026.8, 29, 'provisional: 29', 12, 4); T(2017.4, 28, 'open', 0, 0, 'middle', c=SOFT)
    f.key(60, 386, [('line', ORANGE, 'smallest known system'), ('line', BLUE, 'lower bound'), ('dot', AQUA, 'checkers proved correct'), ('ring', BLUE, 'ours, provisional')], horizontal=True)
    f.save()

def literature():                                                  # literature.md
    f = Fig('literature-bounds', 860, 506, 'Lower bounds, and what each rests on')
    f.text(24, 34, 'The lower bounds and what they rest on', 16, bold=True)
    R = [('2009', 'Arends, Ouaknine, Wampler', 18, 'R', 'computer search', 1), ('2014', 'Uijlen, Westerbaan', 22, 'R', 'computer search', 1),
         ('2023', 'Li, Bright, Ganesh', 24, 'R and C', 'SAT proofs checked; geometry by z3', 1), ('2023', 'Kirchweger, Peitl, Szeider', 24, 'R', 'SAT, proofs in part; geometry by z3', 1),
         ('Nov 26', 'Li, Ganesh', 25, 'R', 'certificates checked in Lean', 1), ('13 Dec 26', 'archive of ZchengH20', 27, 'C', 'graphs certified; no log of the search', 1),
         ('17 Dec 26', 'Bu, Wu, Xu', 25, 'C', 'enumeration, exact certificates', 1),
         ('23 Dec 26', 'Yu', 26, 'R', 'certificates; also 27', 1),
         ('27 Dec 26', 'Kirchweger, Peitl, Szeider', 28, 'R', 'certificates checked in Lean', 1),
         ('29 Dec 26', 'here', 29, 'R', 'provisional, computed by an AI', 0)]
    a = Axes(f, 290, 84, 300, 366, (15, 32), (0, 1)); y = lambda i: 92 + 36 * i
    for v in (20, 25, 30): f.line((a.X(v), 78), (a.X(v), 450), stroke=GRID); f.text(a.X(v), 70, v, 12, SOFT, 'middle')
    f.line((a.X(31), 78), (a.X(31), 450), stroke=ORANGE, sw=2.5); f.text(a.X(31) + 6, 70, '31', 12.5, INK, bold=True)
    for i, (d, w, n, k, how, pub) in enumerate(R):
        f.text(24, y(i) + 15, d, 12, SOFT); f.text(104, y(i) + 15, w, 12.5)
        f.rect(a.X(15), y(i), a.X(n) - a.X(15), 22, AQUA if n in (25, 28) and k == 'R' else BLUE if pub else BLUE2, 4, AQUA if n in (25, 28) and k == 'R' else BLUE)
        f.text(a.X(n) - 8, y(i) + 16, n, 13, '#fff' if pub else INK, 'end', bold=True); f.text(a.X(15) + 8, y(i) + 16, k, 12, '#fff' if pub else INK)
        f.text(612, y(i) + 15, how, 12, SOFT)
    f.key(24, 484, [('box', BLUE, 'results of others'), ('box', AQUA, 'checkers proved correct'), ('box', BLUE2, 'ours, provisional'), ('line', ORANGE, 'smallest known')], horizontal=True)
    f.save()

ALL = [rules, cubes, sixcases, ckgraph, squarefree, gadget, timeline, literature]
