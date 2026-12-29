"""Figures for notebook/28: three forced 1s, four cases, and three squared cosines round a base"""
from fig import *

def four_cases():
    f = Fig('four-cases', 900, 330, 'Four ways for three bases to share their 0s'); f.text(24, 34, 'Three 1s that a loose base needs: four ways to force them', 16, bold=True)
    # each case: three bases as lists of the names of their 0s; shared names are drawn once
    C = [('A', 'one 0 in all three', '4 zeros', [('p', 'a'), ('p', 'b'), ('p', 'c')]), ('B', 'two shared 0s', '4 zeros', [('p', 'q'), ('p', 'b'), ('q', 'c')]),
         ('C', 'one shared 0', '5 zeros', [('p', 'a'), ('p', 'b'), ('c', 'd')]), ('D', 'nothing shared', '6 zeros', [('a', 'b'), ('c', 'd'), ('e', 'g')])]
    pos = {'A': {'p': (105, 130), 'a': (45, 190), 'b': (105, 212), 'c': (165, 190), 'w': [(55, 118), (138, 190), (155, 118)]},
           'B': {'p': (75, 140), 'q': (135, 140), 'b': (35, 200), 'c': (175, 200), 'w': [(105, 90), (75, 212), (135, 212)]},
           'C': {'p': (75, 140), 'a': (30, 200), 'b': (90, 212), 'c': (150, 205), 'd': (180, 145), 'w': [(35, 110), (118, 160), (142, 118)]},
           'D': {'a': (25, 190), 'b': (62, 190), 'c': (86, 130), 'd': (124, 130), 'e': (148, 190), 'g': (185, 190), 'w': [(43, 158), (105, 98), (167, 158)]}}
    for i, (n, t, z, B) in enumerate(C):
        x = 18 + 216 * i; P = pos[n]; at = lambda q: (x + q[0], q[1] + 14); assert len({v for b in B for v in b}) == int(z[0])
        f.rect(x, 52, 208, 250, PALE, 8); f.text(x + 14, 78, n, 18, bold=True); f.text(x + 36, 77, t, 13)
        for (u, v), w in zip(B, P['w']): f.poly([at(w), at(P[u]), at(P[v])], close=True, fill=BLUE2, stroke=BLUE, sw=1.5)
        for v in {v for b in B for v in b}: f.dot(at(P[v]), 9 if sum(v in b for b in B) > 1 else 7, BLUE)
        for w in P['w']: f.dot(at(w), 8, ORANGE)
        f.text(x + 104, 286, z, 13, SOFT, 'middle')
    f.text(24, 322, 'Triangle: a base.  Orange: always 1.  Blue: never 1; large if shared.', 12.5, SOFT); f.save()

def three_squares():
    f = Fig('three-squares', 880, 372, 'Three rays round a base cannot all be close together'); f.text(24, 34, 'Three rays, one perpendicular to each ray of a base', 16, bold=True)
    s = Sphere(f, 200, 210, 146, unit((1, .8, .62))); s.base(); E = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for e in E: s.circle(e, math.pi / 2, stroke=BLUE3, sw=1.5)
    U = [unit((0, .75, .66)), unit((.72, 0, .69)), unit((.7, .71, 0))]
    c = [dot(U[0], U[1]) ** 2, dot(U[0], U[2]) ** 2, dot(U[1], U[2]) ** 2]; assert sum(c) < 1
    for i, j in ((0, 1), (0, 2), (1, 2)): s.arc(U[i], U[j], stroke=ORANGE, sw=3)
    for e, n, d in zip(E, 'abc', ((-20, 6), (12, 6), (-5, -13))): p = s.xy(e); f.dot(p, 7, BLUE); f.text(p[0] + d[0], p[1] + d[1], n, 15, bold=True)
    for u, n, d in zip(U, 'uvw', ((10, -8), (-20, -8), (-5, 24))): p = s.xy(u); f.dot(p, 7, ORANGE); f.text(p[0] + d[0], p[1] + d[1], n, 15, bold=True)
    f.key(420, 78, [('dot', BLUE, 'a base a, b, c'), ('line', BLUE3, 'the rays perpendicular to a, to b, to c'), ('dot', ORANGE, 'u, v, w: one on each of these circles')])
    f.text(420, 172, 'The squared cosines of the three orange', 14, bold=True); f.text(420, 191, 'angles add up to at most 1.', 14, bold=True)
    x = 420
    for v, col in zip(c, (ORANGE, '#f79a6b', '#fbc3a6')): f.rect(x, 214, 400 * v, 28, col); f.text(x + 200 * v, 233, '%.2f' % v, 13, INK, 'middle'); x += 400 * v
    f.rect(420, 214, 400, 28, 'none', 0, INK, 1.5); f.text(820, 260, '1', 13, INK, 'middle'); f.text(420, 260, '0', 13, INK, 'middle')
    f.lines(420, 296, ['In this picture they add up to %.2f.' % sum(c), 'Three angles of 45° would give 1.5: impossible.'], size=13); f.save()

def stretched_cube():
    f = Fig('stretched-cube', 880, 360, 'Eleven rays of a cube, and the same graph stretched'); f.text(24, 34, 'Eleven of the 13 rays, with one freedom: stretch the cube', 16, bold=True)
    Q = lambda t: [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, -1, 0), (0, 1, t), (0, -t, 1), (1, 0, t), (t, 0, -1), (1, 1, t), (t, t, -1)]
    k = unit((.8, .47, .5)); up = lambda v: v if dot(v, k) >= 0 else tuple(-x for x in v); E0 = None
    for i, (t, h) in enumerate(((1, 'the cube'), (1.8, 'stretched by 1.8'))):
        V = [unit(v) for v in Q(t)]; E = graph(V, 1e-9); assert len(E) == 18 and E0 in (None, sorted(E)); E0 = sorted(E)
        s = Sphere(f, 150 + 270 * i, 190, 112, k); s.base()
        for a, b, c in triangles(11, E):
            for x, y in ((a, b), (a, c), (b, c)): s.arc(up(V[x]), up(V[y]), stroke=BLUE3, sw=1.6)
        for j, v in enumerate(V): f.dot(s.xy(up(v)), 7, ORANGE if j > 8 else BLUE)
        f.text(150 + 270 * i, 332, h, 13.5, INK, 'middle', bold=True)
    f.key(580, 100, [('dot', BLUE, 'four bases'), ('dot', ORANGE, 'two space diagonals')])
    f.lines(580, 170, ['Both have the same 18 right angles.', '', 'A third space diagonal allows only', 'the cube itself.'], size=13.5); f.save()

def two_pairs():
    L = [('63.4°', 11, 23, 17), ('45°', 15, 31, 19), ('36.9°', 15, 31, 23), ('35.3°', 17, 35, 24)]; TP = os.path.join(HERE, '../../experiments/two-pairs/')
    for _, _, _, n in L: assert sum(1 for l in open(TP + 'tie-%d.txt' % n) if l.strip() and l[0] != '#') == n
    f = Fig('two-pairs', 880, 340, 'Two impossible pairs share most of their rays'); f.text(24, 34, 'Two impossible pairs together cost little more than one', 16, bold=True)
    a = Axes(f, 70, 62, 500, 210, (-.5, 3.5), (0, 40)); a.ygrid([0, 10, 20, 30, 40]); a.bottom(); a.titles('angle of both pairs, at most', 'rays')
    for i, (t, one, two, n) in enumerate(L):
        for d, v, c in ((-.27, one, BLUE3), (0, n, ORANGE), (.27, two, GRID)): a.col(i + d, v, 30, c, label=str(v))
        f.text(a.X(i), 290, t, 13, INK, 'middle')
    f.key(610, 92, [('box', BLUE3, 'one pair'), ('box', ORANGE, 'both together, smallest found'), ('box', GRID, 'both, sharing nothing')])
    f.lines(610, 190, ['The two pairs are tied as in case B.', 'At 35.3° the first and last number', 'are lower limits.'], size=13); f.save()

ALL = [four_cases, three_squares, stretched_cube, two_pairs]
