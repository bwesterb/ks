"""Figures for cells.md"""
from fig import *
R2 = 1 / math.sqrt(2); D = unit((1, 1, 1))
def side(j, phi):
    v = [0, 0, 0]; v[j] = 1; v[(j+1) % 3] = math.cos(phi); v[(j+2) % 3] = math.sin(phi); return tuple(x * R2 for x in v)
def normal(j, phi):
    v = [0, 0, 0]; v[j] = 1; v[(j+1) % 3] = -math.cos(phi); v[(j+2) % 3] = -math.sin(phi); return unit(v)
ORDER = (0, 2, 1)                                    # going round the piece, cap by cap
def outline(n=60): return [side(j, pi / 2 * k / n) for j in ORDER for k in range(n + 1)]
def polygon(ph):
    """vertices of the polygon bounded by the tangents at the angles ph[j] (degrees) on cap j"""
    N = [normal(j, math.radians(a)) for j in ORDER for a in ph[j]]; out = []
    for a, b in zip(N, N[1:] + N[:1]):
        v = unit(cross(a, b)); out.append(v if dot(v, D) > 0 else tuple(-x for x in v))
    return out
def arcs(P, n=8):
    out = []
    for a, b in zip(P, P[1:] + P[:1]):
        out += [unit(tuple((1 - k / n) * x + k / n * y for x, y in zip(a, b))) for k in range(n)]
    return out
def rot(v, axis, t):
    k = unit(axis); c = cross(k, v); d = dot(k, v)
    return tuple(math.cos(t) * a + math.sin(t) * b + (1 - math.cos(t)) * d * e for a, b, e in zip(v, c, k))

def piece():
    f = Fig('cusped-piece', 860, 370, 'The cusped piece')
    f.text(24, 34, 'Where one base fails: eight cusped triangles', 16, bold=True)
    s = Sphere(f, 180, 205, 130, (1, .8, .72)); s.base()
    s.region(lambda p: .5 - max(x * x for x in p), step=1.5, fill=ORANGE2, stroke=ORANGE, sw=1.4)
    for i in range(3): e = tuple(float(i == k) for k in range(3)); f.dot(s.xy(e), 5, INK)
    for g in (1, -1):
        for i in range(3): s.circle(tuple(g * (i == k) for k in range(3)), pi / 4, stroke=BLUE, sw=1.3)
    f.text(180, 356, 'outside the six caps of 45° around ± the rays', 12.5, SOFT, 'middle')
    s = Sphere(f, 500, 220, 215, D); P = [s.xy(p) for p in outline()]
    f.poly(P, close=True, fill=ORANGE2, stroke=ORANGE, sw=2.2)
    f.text(500, 226, '0.1906 sr', 14, INK, 'middle', bold=True); f.text(500, 356, 'one piece, enlarged', 12.5, SOFT, 'middle')
    f.lines(665, 130, ['sides: arcs of 45° circles,', 'curved inwards', '', 'corners: cusps, where two', 'caps touch', '', 'T bases have 8T pieces.', 'By area alone 66 are needed', 'for the sphere: 9 bases.'], size=12.5); f.save()

PH = {3: [[45]] * 3, 6: [[30, 60]] * 3, 9: [[22.5, 45, 67.5]] * 3}
def polygons():
    f = Fig('polygons-in-piece', 860, 350, 'The largest straight-sided cells in a piece')
    f.text(24, 34, 'The largest cells with straight sides that fit in a piece', 16, bold=True)
    for i, (k, pc, need) in enumerate(((3, '76.9%', '86 pieces'), (6, '89.9%', '74 pieces'), (9, '94.3%', '70 pieces'))):
        s = Sphere(f, 150 + 280 * i, 170, 200, D)
        f.poly([s.xy(p) for p in outline()], close=True, fill=ORANGE2, stroke=ORANGE, sw=1.6)
        Q = polygon(PH[k]); f.poly([s.xy(p) for p in arcs(Q)], close=True, fill=BLUE3, stroke=BLUE, sw=2)
        for p in Q: f.dot(s.xy(p), 4, BLUE)
        f.text(150 + 280 * i, 312, '%d sides' % k, 13.5, INK, 'middle', bold=True)
        f.text(150 + 280 * i, 332, '%s of the piece, so %s' % (pc, need), 12.5, SOFT, 'middle')
    f.save()

def sides():
    f = Fig('cell-sides', 860, 370, 'Bases needed against the number of sides of a cell')
    f.text(24, 34, 'What a bound on straight cells would give', 16, bold=True)
    a = Axes(f, 60, 80, 540, 230, (2.5, 12.5), (8, 11.5)); a.ygrid([8, 9, 10, 11]); a.xticks(range(3, 13)); a.bottom(); a.titles('sides of the cell', 'bases')
    P = [(3, 10.72), (4, 10.25), (5, 9.73), (6, 9.17), (7, 9.03), (8, 8.89), (9, 8.74), (10, 8.68), (11, 8.62), (12, 8.55)]
    a.ref(8.24, 'area alone: 8.24', anchor='start'); a.plot(P, BLUE, 2.2, 5); f.dot(a.p(6, 9.17), 8, ORANGE)
    f.text(a.X(6) + 12, a.Y(9.17) - 10, "Euler's formula: 6 on average, 9.17", 12.5)
    f.text(a.X(3) + 12, a.Y(10.72) - 2, 'triangles: 10.72', 12.5)
    f.lines(630, 120, ['Rounded up, the average cell', 'gives at least 10 bases,', 'which was known.', '', 'For 11 bases the curve at six', 'sides would have to be', 'above 10.'], size=12.5); f.save()

def crescents():
    f = Fig('crescents', 860, 330, 'Why the cells need not have straight sides')
    f.text(24, 34, 'What goes wrong: nearly identical pieces', 16, bold=True)
    s = Sphere(f, 200, 180, 200, D); far = [side(j, pi / 4) for j in range(3)]
    for j in range(3):                               # moved outwards over the middle of side j
        m = far[j]; ax = cross(D, m); P = [rot(p, ax, math.radians(4)) for p in outline()]
        f.poly([s.xy(p) for p in P], close=True, fill=BLUE2, stroke=BLUE, sw=1.5)
    f.poly([s.xy(p) for p in outline()], close=True, fill=ORANGE2, stroke=ORANGE, sw=2)
    f.text(200, 312, 'a piece (orange) on top of three shifted copies', 12.5, SOFT, 'middle')
    f.lines(420, 100, ['The orange cell is a whole piece and has only three neighbours.', "With curved sides the number of neighbours therefore says", 'nothing about the area of a cell.', '',
                       'The waste is in the copies: each one spends a whole piece on', 'a thin crescent.  A valid argument has to charge a piece', 'together with its neighbours.'], size=13, dy=20); f.save()

def freechart():
    f = Fig('free-pieces', 860, 390, 'How much free pieces and whole bases leave uncovered')
    f.text(24, 34, 'Taking the bases apart: what the best covers found leave open', 16, bold=True)
    a = Axes(f, 66, 80, 560, 246, (70, 106), (0, 9)); a.ygrid([0, 2, 4, 6, 8], ['0%', '2%', '4%', '6%', '8%']); a.xticks([72, 80, 88, 96, 104]); a.bottom(); a.titles('number of pieces', 'uncovered part of the sphere')
    F = [(72, 6.8), (74, 5.4), (76, 4.2), (78, 3.3), (80, 2.0), (84, .48), (86, .23), (88, .03), (92, 0)]; W = [(80, 8.0), (88, 3.7), (96, 1.8), (104, 0)]
    a.plot(W, BLUE, 2.2, 5); a.plot(F, ORANGE, 2.2, 5)
    for (x, y), t in zip(W, ('10 bases', '11 bases', '12 bases', '13 bases')): f.text(a.X(x) + 8, a.Y(y) - 9, t, 12)
    f.text(a.X(72) + 10, a.Y(6.8) + 3, '72 pieces', 12)
    f.key(650, 130, [('line', BLUE, 'whole bases (8 pieces each)'), ('line', ORANGE, 'free pieces')], size=12)
    f.lines(650, 200, ['An argument about single', 'pieces cannot see that eight', 'of them move together, so it', 'cannot prove 12 bases:', '92 free pieces (11.5 bases)', 'already cover the test grid.'], size=12.5); f.save()

def freecover():
    f = Fig('free-cover', 860, 370, '92 free pieces covering the sphere')
    L = [list(map(float, l.split())) for l in open(os.path.join(HERE, '../../experiments/free-pieces/cover92.txt'))]
    B = [[tuple(l[i:i + 3]) for i in (0, 3, 6)] for l in L]; assert len(B) == 92
    f.text(24, 34, '92 free pieces that cover the sphere (up to a grid of 400,000 points)', 16, bold=True)
    for i, look in enumerate(((1, .3, .4), (-1, -.3, -.4))):
        s = Sphere(f, 170 + 300 * i, 200, 130, look); s.base()
        for b in B:
            g = lambda p: min(min(R2 - x, x) for x in (dot(p, v) for v in b))
            if s.z(unit(tuple(map(sum, zip(*b))))) > -.65: s.region(g, step=2.6, fill=BLUE3, op=.45, stroke=BLUE, sw=.7)
        f.dot((s.cx, s.cy), 130, 'none', AXIS, 1.2); f.text(s.cx, 356, ('front', 'back')[i], 12.5, SOFT, 'middle')
    f.lines(640, 150, ['Dark: covered several times.', '', 'By area 66 pieces would do.', 'The thin spikes make close', 'packing impossible, so about', 'a quarter goes to waste.'], size=12.5); f.save()
ALL = [piece, polygons, sides, crescents, freechart, freecover]
