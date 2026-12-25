"""Figures for arithmetic.md"""
from fig import *
from itertools import product
def rays(m):
    out = []
    for v in product(range(-m, m + 1), repeat=3):
        if any(v) and math.gcd(*v) == 1 and next(x for x in v if x) > 0: out.append(v)
    return out
def colour(v):
    o = [i for i in range(3) if v[i] % 2]
    if len(o) == 3: return None
    if len(o) == 1: return int(o[0] == 0)
    e = 3 - sum(o); return int(e != 0 and v[o[0]] * v[o[1]] % 4 == 1)

def classes():
    f = Fig('parity-classes', 860, 380, 'The seven classes of rays modulo 2')
    f.text(24, 34, 'Rays with integer coordinates, seen modulo 2', 16, bold=True)
    c = (230, 215); E = [(c[0] + 52 * math.sin(2*pi*i/3), c[1] - 52 * math.cos(2*pi*i/3)) for i in range(3)]
    f.poly(E, close=True, fill=BLUE2, stroke=BLUE, sw=2)
    lab = ('100', '010', '001'); al = ('011', '101', '110')
    for i in range(3):
        t = 2 * pi * i / 3; d = (math.sin(t), -math.cos(t)); n = (-d[1], d[0]); m = (c[0] + 118 * d[0], c[1] + 118 * d[1])
        A = [(m[0] + 20 * s * n[0], m[1] + 20 * s * n[1]) for s in (1, -1)]
        f.poly([E[i]] + A, close=True, fill=BLUE2, stroke=BLUE, sw=2)
        f.dot(E[i], 14, '#fff', INK, 1.3); f.text(E[i][0], E[i][1] + 4, lab[i], 10.5, INK, 'middle')
        for p in A: f.dot(p, 14, AQUA2, INK, 1.3); f.text(p[0], p[1] + 4, al[i], 10.5, INK, 'middle')
    P = [(490, 130), (530, 130), (510, 170)]; f.poly(P, close=True, fill=BLUE2, stroke=BLUE, sw=2)
    for p, t, col in zip(P, ('011', '011', '111'), (AQUA2, AQUA2, ORANGE)): f.dot(p, 14, col, INK, 1.3); f.text(p[0], p[1] + 4, t, 10.5, INK, 'middle')
    f.text(230, 362, 'the four kinds of base without 111', 12.5, SOFT, 'middle')
    f.text(510, 204, '(and with 101 or 110', 12, SOFT, 'middle'); f.text(510, 220, 'in place of 011)', 12, SOFT, 'middle')
    f.key(600, 110, [('ring', INK, 'weight 1: one odd coordinate'), ('dot', AQUA, 'weight 2'), ('dot', ORANGE, 'weight 3: all odd')], gap=26, size=12.5)
    f.lines(600, 210, ['Orthogonal rays stay orthogonal', 'mod 2, so every base has one of', 'these shapes.', '', 'Without weight 3 a colouring', 'exists.  So a rational system', 'has a ray with all three', 'coordinates odd.'], size=12.5); f.save()

def parity():
    f = Fig('parity-colouring', 860, 440, 'The colouring of all rays of weight 1 and 2')
    R = rays(3); c = Cube(f, 230, 245, 185); c.draw(grid=())
    col = {v: colour(v) for v in R}; E = [(a, b) for i, a in enumerate(R) for b in R[:i] if dot(a, b) == 0]
    assert not any(col[a] == col[b] == 1 for a, b in E)
    f.text(24, 34, 'One rule colours every ray that has an even coordinate', 16, bold=True)
    for v in R:
        p = c.at(v)
        if col[v] is None: f.dot(p, 2.6, '#aab1b8', 'none', 0)
        else: f.dot(p, 4.4, ORANGE if col[v] else '#fff', INK, 1)
    f.key(470, 110, [('dot', ORANGE, 'colour 1'), ('ring', INK, 'colour 0'), ('dot', '#aab1b8', 'three odd coordinates: no colour')], gap=26)
    f.lines(470, 210, ['Shown: the %d rays with coordinates up to 3.' % len(R), '', 'One odd coordinate: 1 if it is the first.', '',
                       'Two odd coordinates: 1 if the even one is not', 'the first and the product of the odd ones is', '1 mod 4.', '',
                       'No two orthogonal rays are both orange, and', 'every base of coloured rays has one orange ray.'], size=13, dy=18); f.save()

def tower():
    f = Fig('residue-tower', 860, 350, 'Bounds from residues modulo powers of 2')
    f.text(24, 34, 'How many rays a rational system needs, from residues alone', 16, bold=True)
    a = Axes(f, 60, 74, 500, 220, (.4, 4.6), (0, 35)); a.ygrid([0, 10, 20, 30])
    for i, (m, k) in enumerate(((4, 17), (8, 22), (16, 24), (32, 25))): a.col(i + 1, k, 24, BLUE, label='25 or 26' if m == 32 else k)
    a.ref(31, 'smallest known system: 31', anchor='start'); a.xticks([1, 2, 3, 4], ['mod 4', 'mod 8', 'mod 16', 'mod 32']); a.bottom(); a.titles(y='rays')
    f.lines(600, 120, ['Round every ray to its class', 'mod m.  Orthogonal rays go to', 'orthogonal classes, so the', 'classes hit cannot be coloured', 'either.', '', 'Each doubling of m gains less,', 'while the work per step grows', 'about 16-fold per ray.'], size=12.5); f.save()

def perestree():
    d = DATA['tree']; par = {int(k): v for k, v in d['parent'].items()}; kids = {}
    for v, p in par.items(): kids.setdefault(p, []).append(v)
    f = Fig('peres-tree', 860, 480, 'The rays of Peres on a tree')
    f.text(24, 34, 'The 33 rays of Peres on a 3-regular tree', 16, bold=True)
    c = (270, 258); pos = {0: c}; RR = (0, 78, 142, 200)
    def place(v, a0, a1, d):
        K = sorted(kids.get(v, []))
        for i, k in enumerate(K):
            u = a0 + (a1 - a0) * (i + .5) / len(K); pos[k] = (c[0] + RR[d] * math.sin(u), c[1] - RR[d] * math.cos(u))
            place(k, a0 + (a1 - a0) * i / len(K), a0 + (a1 - a0) * (i + 1) / len(K), d + 1)
    place(0, -pi / 3, 2 * pi - pi / 3, 1)
    edges = {tuple(r['at']): r for r in d['rays'] if r['kind'] == 'e'}; assert len(edges) == 21
    matched, M = set(), set()                        # a perfect matching inside the picture, from the centre
    for v in sorted(pos, key=lambda v: (0 if v == 0 else math.hypot(pos[v][0]-c[0], pos[v][1]-c[1]))):
        if v not in matched and kids.get(v):
            w = next(k for k in sorted(kids[v]) if k not in matched); M.add(tuple(sorted((v, w)))); matched |= {v, w}
    def name(r):
        g = ['%s' % ({(0, 0): '0', (1, 0): '1', (-1, 0): '1̄', (0, 1): '√2', (0, -1): '−√2'}[(r['ray'][i], r['ray'][i+1])]) for i in (0, 2, 4)]
        return ' '.join(g).replace('1̄', '−1')
    for (a, b) in edges: f.line(pos[a], pos[b], stroke=ORANGE if (a, b) in M else BLUE3, sw=6 if (a, b) in M else 4)
    for v, p in pos.items(): f.dot(p, 5, INK)
    from collections import Counter
    C = Counter(r['at'] for r in d['rays'] if r['kind'] == 'v'); assert sorted(C.items()) == [(1, 4), (2, 4), (3, 4)]
    for v in C:
        f.dot(pos[v], 13, RED2, RED, 1.6); f.text(pos[v][0], pos[v][1] + 4.5, '4', 12.5, INK, 'middle', bold=True)
    for (a, b), r in edges.items():
        if 0 in (a, b):
            w = max(a, b); p = pos[w]; m = ((c[0] + p[0]) / 2, (c[1] + p[1]) / 2); n = (-(p[1] - c[1]) / 78 * 26, (p[0] - c[0]) / 78 * 26)
            f.text(m[0] + n[0], m[1] + n[1] + 4, name(r), 11.5, SOFT, 'middle')
    f.key(520, 110, [('line', BLUE3, 'an edge: a ray of square norm (21)'), ('line', ORANGE, 'the edges of a matching: colour 1'), ('dot', INK, 'a vertex: a base'), ('ring', RED, '4 rays of norm 3, sitting at a vertex (12)')], gap=28)
    f.lines(520, 252, ['The three edges at a vertex are orthogonal, so', 'a perfect matching colours them: one orange edge', 'at every vertex.  This works for all rays whose', 'norm is a square in the field.', '',
                       'The 12 other rays of Peres belong to vertices,', 'not to edges.  They are what makes the system', 'uncolourable.', '', 'Outermost vertices: only one of the three edges', 'is in the system.'], size=12.5, dy=18); f.save()

def cone_eps(n):
    k = n // 3; a, b = math.cos(2*pi*k/n), math.cos(2*pi*(k+1)/n); return (a - b) / (2 - a - b), 2 / (2 - a - b)
def cone():
    n = 7; e, s2 = cone_eps(n); f = Fig('cone-family', 860, 370, 'Rays on a cone that cannot be coloured when near is good enough')
    f.text(24, 34, 'Why "almost orthogonal" is too weak: seven rays on a cone', 16, bold=True)
    V = [(math.sqrt(s2) * math.cos(2*pi*i/n), math.sqrt(s2) * math.sin(2*pi*i/n), math.sqrt(1 - s2)) for i in range(n)]
    off = [min(abs(dot(V[0], V[k])) for _ in (0,)) for k in range(1, n)]
    E = [(i, j) for j in range(n) for i in range(j) if abs(dot(V[i], V[j])) <= e + 1e-9]; assert len(E) == 14 and max(off) > e
    s = Sphere(f, 175, 205, 130, (1, .2, .75)); s.base()
    s.circle((0, 0, 1), math.acos(math.sqrt(1 - s2)), stroke=AXIS, sw=1.2)
    for v in V:
        f.line((s.cx, s.cy), s.xy(v), stroke=BLUE if s.z(v) >= 0 else BLUE3, sw=2)
    for v in V: f.dot(s.xy(v), 6, INK)
    f.line((s.cx, s.cy), s.xy((0, 0, 1)), stroke=SOFT, sw=1.2, dash='4 4')
    f.text(175, 356, 'n = 7 rays, equally spaced on a cone', 12.5, SOFT, 'middle')
    P = [(480 + 115 * math.sin(2*pi*i/n), 200 - 115 * math.cos(2*pi*i/n)) for i in range(n)]
    f.poly([P[0], P[2], P[5]], close=True, fill=BLUE2)
    for a, b in E: f.line(P[a], P[b], stroke=AQUA, sw=2)
    f.poly([P[0], P[2], P[5]], close=True, stroke=BLUE, sw=3)
    for p in P: f.dot(p, 7, INK)
    f.text(480, 356, 'pairs within %.1f° of a right angle' % math.degrees(math.asin(e)), 12.5, SOFT, 'middle')
    f.lines(640, 110, ['The blue triangle and its', 'turned copies are 7 triangles', 'that contain each ray 3 times.', '', 'A colouring would have 7/3', 'rays with colour 1.', '', 'With more rays the angles get', 'closer to 90°, so for every',
                       'tolerance some cone is', 'uncolourable, whether or not', 'real systems are near.'], size=12.5); f.save()

def staircase():
    f = Fig('tolerance-staircase', 860, 400, 'Tolerance needed for an uncolourable set')
    f.text(24, 34, 'How far from orthogonal must an uncolourable set of n rays be?', 16, bold=True)
    f.text(24, 54, 'Smallest tolerance found (numerical).  Exactly orthogonal is infinitely far down.', 12.5, SOFT)
    a = Axes(f, 70, 92, 520, 240, (3, 32), (.005, .5), ylog=True); a.ygrid([.01, .03, .1, .3], ['0.01', '0.03', '0.1', '0.3']); a.xticks([5, 10, 15, 20, 25, 30]); a.bottom(); a.titles('rays n', 'largest |cos| allowed')
    C = [(n, cone_eps(n)[0]) for n in range(4, 32) if n % 3]; a.plot([c for c in C if c[0] % 3 == 1], BLUE, 2, 4.5)
    e = DATA['eps']; K = [(25, e['25'][0]), (26, e['26'][0]), (27, e['27'][0]), (28, e['sym28'][0]), (30, e['sym30'][0])]
    for q in K: f.dot(a.p(*q), 6, ORANGE)
    f.text(a.X(30) - 12, a.Y(K[-1][1]) + 4, 'near miss on 30 rays: 0.4°', 12, INK, 'end'); f.text(a.X(27) - 12, a.Y(K[2][1]) + 8, 'order 27: 2.4°', 12, INK, 'end')
    f.key(620, 130, [('dot', BLUE, 'rays on a cone'), ('dot', ORANGE, 'best candidate of the search')], gap=26)
    f.lines(620, 210, ['A bound of 28 by tolerance', 'would need less than 0.042, a', 'net of more than 5,400 points.', 'Working mod 16 took 448', 'classes and gave 24.'], size=12.5); f.save()

def minus_six():
    """the 37 rays with coordinates in {0, 1, -1, 2, -2} and the six ways to leave out six of them"""
    from itertools import permutations
    prim = lambda v: v if next(x for x in v if x) > 0 else tuple(-x for x in v)
    R = [v for v in rays(2) if sorted(map(abs, v)) != [1, 2, 2]]; n = len(R); assert n == 37
    E = [(i, j) for j in range(n) for i in range(j) if dot(R[i], R[j]) == 0]; T = triangles(n, E); adj = [0] * n
    for a, b in E: adj[a] |= 1 << b; adj[b] |= 1 << a
    M = [sum(1 << v for v in t) for t in T]; full = (1 << n) - 1
    def colourable(keep, one=0, zero=0):
        best = None
        for m in M:
            if m & ~keep or m & one: continue
            free = m & ~zero
            if not free: return False
            if best is None or free.bit_count() < best.bit_count(): best = free
        if best is None: return True
        for v in range(n):
            if best >> v & 1:
                if colourable(keep, one | 1 << v, zero | adj[v]): return True
                zero |= 1 << v
        return False
    L = {0}; sizes = []                              # sets that can be left out, by size
    while L:
        sizes.append(len(L)); last = L; L = {r | 1 << v for r in L for v in range(n) if not r >> v & 1 and not colourable(full & ~(r | 1 << v))}
    assert len(sizes) == 7 and sizes[6] == 6         # six ways to leave out six, none to leave out seven
    CK = {prim(tuple(map(int, v))) for v in system('ck31')}; sets = [{R[v] for v in range(n) if r >> v & 1} for r in last]
    D = set(R) - CK; assert CK <= set(R) and D in sets
    G = [lambda v, p=p, s=s: prim(tuple(s[i] * v[p[i]] for i in range(3))) for p in permutations(range(3)) for s in product((1, -1), repeat=3)]
    assert {frozenset(map(g, D)) for g in G} == {frozenset(s) for s in sets}
    sets.sort(key=lambda s: (s != D, sorted(s)))
    f = Fig('conway-kochen-37', 860, 420, 'Conway-Kochen as 37 rays minus six')
    f.text(24, 34, 'Conway-Kochen: a symmetric set of 37 rays with two columns left out', 16, bold=True)
    c = Cube(f, 185, 222, 160); c.draw()
    for v in R: f.dot(c.at(v), 6.5, ORANGE if v in D else INK)
    f.text(185, 408, '37 rays; without the orange six: Conway-Kochen', 12.5, SOFT, 'middle')
    for k, s in enumerate(sets):
        c = Cube(f, 400 + 95 * (k % 3), 145 + 130 * (k // 3), 48); c.draw(grid=())
        for v in R: f.dot(c.at(v), 3.2 if v in s else 1.8, ORANGE if v in s else '#8d949b', '#fff', .6)
    f.text(495, 408, 'the only six ways', 12.5, SOFT, 'middle')
    f.lines(664, 110, ['The 37 rays have all the', 'symmetries of the cube.', '', 'Left out: three rays in a', 'line on one face and three', 'on the next.  The six ways', 'differ by a symmetry of', 'the cube.', '', 'Leaving out any seven gives', 'a set that can be coloured.'], size=12.5); f.save()
ALL = [classes, parity, tower, perestree, cone, staircase, minus_six]
