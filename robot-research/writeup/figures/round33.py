"""Figures for notebook/33: three forced 0s, one-mistake colourings and islands, the pattern rule"""
from fig import *
from itertools import combinations

def islands():
    V = [unit(v) for v in system('ck31')]; n = len(V); G = {(i, j) for i in range(n) for j in range(n) if abs(dot(V[i], V[j])) < 1e-9}; T = [t for t in combinations(range(n), 3) if all(p in G for p in combinations(t, 2))]
    import random; r = random.Random(3); K = set()
    for _ in range(60000):
        p = unit([r.gauss(0, 1) for _ in range(3)]); D = frozenset(i for i in range(n) if dot(p, V[i]) ** 2 > .5)
        if sum(not D & set(t) for t in T) == 1: K.add(D)
    assert len(K) == 52
    f = Fig('islands', 760, 560, 'The islands of Conway-Kochen'); f.text(24, 34, 'Directions for which exactly one base goes wrong', 16, bold=True); S = Sphere(f, 262, 300, 224, look=(1, .62, .48)); S.base()
    for D in K: S.region(lambda p, R=[V[i] for i in D]: min(dot(p, x) ** 2 for x in R) - .5, step=2.4, fill=BLUE3, stroke=BLUE, sw=.7)
    f.key(520, 120, [('box', BLUE3, 'one base goes wrong'), ('box', '#fafafa', 'two or more do')], gap=26, size=13.5)
    f.lines(520, 200, ['Conway-Kochen has 52', 'islands.  Each is one', 'colouring with a single', 'mistake.  Two islands', 'touch in points at most.'], size=13.5, dy=21); f.save()

def three_zeros():
    f = Fig('three-forced-zeros', 860, 330, 'A system is three sets that force a 0'); f.text(24, 34, 'No colouring = the three rays of one base are all forced to 0', 16, bold=True); c = (300, 190)
    for a, col, w in ((90, BLUE, BLUE2), (210, ORANGE, ORANGE2), (330, AQUA, AQUA2)):
        x, y = c[0] + 62 * math.cos(math.radians(a)), c[1] - 62 * math.sin(math.radians(a)); f.dot((x, y), 78, w, col, 1.6, op=.6)
    P = [(c[0] + 44 * math.cos(math.radians(a)), c[1] - 44 * math.sin(math.radians(a))) for a in (90, 210, 330)]; f.poly(P, close=True, fill='#fff', stroke=INK, sw=2)
    for p, t, a in zip(P, 'abc', (90, 210, 330)): f.dot(p, 9, '#fff', INK, 1.8); f.text(p[0], p[1] + 4, '0', 12, INK, 'middle', bold=True); f.text(p[0] + 26 * math.cos(math.radians(a)), p[1] - 26 * math.sin(math.radians(a)) + 5, t, 15, INK, 'middle', bold=True)
    f.lines(500, 120, ['Blue: bases without a, they force a to 0.', 'Orange: the same for b.  Green: for c.', '', 'Each has at least 20 rays, so in 29 or', '30 rays the three share most of theirs.'], size=13.5, dy=22); f.save()

def pattern_rule():
    f = Fig('pattern-rule', 900, 420, 'The pattern rule'); f.text(24, 34, 'A base that goes wrong is weighed by the neighbours in the circle', 16, bold=True)
    for X, inn, w, t in ((150, (0, 1, 2), 'weight high', 'all three rays blocked'), (450, (0, 2), 'weight lower', 'b is free: it could get the 1'), (750, (), 'weight low', 'nothing blocks this base')):
        y = 180; f.dot((X, y), 66, '#fff1ea', ORANGE, 1.8); f.dot((X, y), 3.5, ORANGE, 'none'); f.text(X + 7, y - 5, 'p', 13, ORANGE, bold=True)
        R = [(X + 100 * math.cos(math.radians(a)), y - 100 * math.sin(math.radians(a))) for a in (90, 210, 330)]
        for i, (q, l) in enumerate(zip(R, 'abc')):
            a = (90, 210, 330)[i]; k = 44 if i in inn else 84; b = (X + k * math.cos(math.radians(a + 26 if k < 50 else a + 38)), y - k * math.sin(math.radians(a + 26 if k < 50 else a + 38)))
            f.line(q, b, AQUA, 2); f.dot(b, 7, ORANGE if i in inn else '#fff', INK, 1.4)
        f.poly(R, close=True, stroke=BLUE, sw=2)
        for i, (q, l) in enumerate(zip(R, 'abc')):
            f.dot(q, 9, '#fff', INK, 1.6); f.text(q[0] + (15 if i != 1 else -15), q[1] + 5, l, 14, INK, 'start' if i != 1 else 'end', bold=True)
            if i in inn: f.cross(q, 5)
        f.text(X, 288, t, 13.5, INK, 'middle'); f.text(X, 312, w, 14, INK, 'middle', bold=True)
    f.lines(24, 356, ['Orange circle: directions within 45 degrees of p.  Filled dots get the 1.  The graph fixes the weights: wherever bases go wrong, their', 'weights add up to at least 1.  Space limits how often each case occurs.  If the average stays below 1, the graph is no system.'], size=13, dy=21); f.save()

def pattern_values():
    L = [('26 rays, no. 1', 1.046, .7315), ('27 rays, no. 8', 1.040, .8151), ('27 rays, no. 9', 1.040, .8151), ('27 rays, no. 10', 1.040, .8151), ('27 rays, no. 11', 1.040, .8151), ('27 rays, no. 12', 1.040, .8151), ('27 rays, no. 16', 1.051, .8619), ('29 rays, three loose', None, .6897), ('Peres, 16 bases', None, 1.054), ('Conway-Kochen, 17', None, 1.002)]
    f = Fig('pattern-values', 860, 420, 'Values of the pattern rule'); f.text(24, 34, 'Below 1 a graph is no system', 16, bold=True); X = lambda v: 220 + 520 * (v - .5) / .65
    for v in (.6, .8, 1): f.line((X(v), 56), (X(v), 374), INK if v == 1 else GRID, 1.6 if v == 1 else 1); f.text(X(v), 394, v, 12.5, INK, 'middle')
    for i, (t, o, v) in enumerate(L):
        y = 74 + 31 * i; f.text(208, y + 5, t, 13, INK, 'end'); real = i > 7
        if o: f.line((X(v) + 8, y), (X(o) - 7, y), AXIS, 1.4); f.dot((X(o), y), 6, '#fff', SOFT, 1.8)
        f.dot((X(v), y), 7.5, AQUA if real else BLUE); 
    f.key(24, 412, [('ring', SOFT, 'best earlier rule'), ('dot', BLUE, 'pattern rule, certified, 11 bases'), ('dot', AQUA, 'real system')], horizontal=True); f.save()

ALL = [islands, three_zeros, pattern_rule, pattern_values]
