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

def coin():
    f = Fig('coin', 900, 330, 'The coin'); f.text(24, 34, 'Blame for a base that goes wrong: the coin', 16, bold=True)
    def base(x, y, free, names, out=()):
        R = [(x + 52 * math.cos(math.radians(a)), y - 52 * math.sin(math.radians(a))) for a in (90, 210, 330)]
        for i, q in enumerate(R):
            if i in out: continue
            a = math.radians((90, 210, 330)[i]); b = (q[0] + 44 * math.cos(a), q[1] - 44 * math.sin(a)); f.line(q, b, AQUA, 2); f.dot(b, 7, '#fff' if i in free else ORANGE, INK, 1.4)
        f.poly(R, close=True, stroke=BLUE, sw=2)
        for i, q in enumerate(R):
            f.dot(q, 9, '#fff', INK, 1.6)
            if i not in free: f.cross(q, 5)
            if names[i]: f.text(q[0], q[1] + 25, names[i], 14, INK, 'middle', bold=True)
        return R
    base(140, 175, (), ('', '', '')); f.text(140, 276, 'all three rays blocked', 13.5, INK, 'middle'); f.text(140, 300, 'blame 1', 15, INK, 'middle', bold=True)
    P = base(400, 175, (2,), ('', '', 'b'), (2,)); Q = base(640, 175, (1,), ('', 'e', ''), (1,)); f.line((P[2][0] + 9, P[2][1]), (Q[1][0] - 9, Q[1][1]), AQUA, 2.4)
    f.text(520, 180, 'only one of b and e', 12.5, SOFT, 'middle'); f.text(520, 226, 'can get the 1', 12.5, SOFT, 'middle')
    f.text(400, 276, 'b is free', 13.5, INK, 'middle'); f.text(400, 300, 'blame 1/2', 15, INK, 'middle', bold=True); f.text(640, 276, 'e is free', 13.5, INK, 'middle'); f.text(640, 300, 'blame 1/2', 15, INK, 'middle', bold=True)
    f.lines(738, 110, ['Orange: has the 1.', 'Crossed: blocked by it.', '', 'One base alone with a', 'free ray would be', 'repaired: a colouring.'], size=13, dy=20); f.save()

def three_numbers():
    f = Fig('three-numbers', 900, 372, 'Three numbers from space'); f.text(24, 34, 'How often one base goes wrong, at a random direction', 16, bold=True)
    A = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]; v, w = unit((0, 1, 1)), unit((1, 0, -1)); gap = lambda p: .5 - max(x * x for x in p); near = lambda p, u: dot(p, u) ** 2 - .5
    for X, g, t, n, U in ((150, gap, 'it goes wrong', '12.13%', ()), (450, lambda p: min(gap(p), near(p, v)), '... and one neighbour has the 1', 'at most 5.1%', (v,)), (750, lambda p: min(gap(p), near(p, v), near(p, w)), '... and two neighbours have it', 'at most 2.3%', (v, w))):
        S = Sphere(f, X, 180, 108, look=(-.55, 1, .8)); S.base(); S.region(gap, step=1.6, fill='#f0f0f0', stroke=AXIS, sw=.8); S.region(g, step=1.6, fill=ORANGE2, stroke=ORANGE, sw=1)
        for u in U: S.circle(u, pi / 4, stroke=AQUA, sw=1.6)
        for a in A:
            q = a if S.z(a) > 0 else tuple(-x for x in a); f.dot(S.xy(q), 6, BLUE, '#fff', 1.2)
        for u in U:
            q = u if S.z(u) > 0 else tuple(-x for x in u); f.dot(S.xy(q), 6, AQUA, '#fff', 1.2)
        f.text(X, 316, t, 13.5, INK, 'middle'); f.text(X, 338, n, 15, INK, 'middle', bold=True)
    f.key(24, 362, [('dot', BLUE, 'the base'), ('dot', AQUA, 'neighbours, each with its circle of 45 degrees'), ('box', ORANGE2, 'directions counted')], horizontal=True); f.save()

# experiments/pattern-rule/three-numbers.py on three-numbers.g6: (with the numbers proved in Lean, with the true numbers)
VALUES = {'26 and 27 rays': [(.7854, .6869)] + [(.8552, .7631)] * 5 + [(.8884, .8025)],
    '29 rays, three loose': [(.7550, .6585), (.8550, .7731), (.7257, .6514), (.8672, .7489), (.8953, .7912), (.8278, .7321), (.7459, .6585), (.7671, .6811), (.7580, .6869), (.8490, .7605), (.8610, .7860), (.7883, .7095), (.8778, .7831), (.8831, .7876), (.8186, .7321)],
    '29 rays, the hardest': [(.8672, .7715), (.8793, .7773), (.9005, .7999), (.8870, .7831), (.9322, .8269), (.9537, .8477), (.9612, .8567), (.7671, .6811), (.8612, .7744), (.9520, .8625), (1.0011, .8974), (.8329, .7379), (.9486, .8365), (.9142, .8136), (.8444, .7605), (.9067, .8044), (1.0035, .9116)],
    'Conway-Kochen, Peres': [(1.3581, 1.2235), (1.3581, 1.2390)]}
def pattern_values():
    f = Fig('pattern-values', 860, 330, 'Values of the pattern rule'); f.text(24, 34, 'Below 1 a graph is no system: 39 graphs with 11 bases, and two real systems', 16, bold=True); X = lambda v: 210 + 600 * (v - .6) / .8
    for v in (.6, .8, 1, 1.2, 1.4): f.line((X(v), 56), (X(v), 270), INK if v == 1 else GRID, 1.8 if v == 1 else 1); f.text(X(v), 290, v, 12.5, INK, 'middle')
    assert [len(l) for l in VALUES.values()] == [7, 15, 17, 2]
    for i, (t, l) in enumerate(VALUES.items()):
        y = 82 + 54 * i; f.text(196, y + 5, t, 13, INK, 'end')
        for a, b in l: f.dot((X(a), y + 9), 5, '#fff', SOFT, 1.6); f.dot((X(b), y - 7), 5.5, AQUA if i == 3 else BLUE, '#fff', .8, op=.8)
    f.key(24, 320, [('dot', BLUE, 'with the true numbers'), ('dot', AQUA, 'the same, real system'), ('ring', SOFT, 'with the numbers proved in Lean')], horizontal=True); f.save()

ALL = [islands, three_zeros, pattern_rule, coin, three_numbers, pattern_values]
