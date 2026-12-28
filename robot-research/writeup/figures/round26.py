"""Figures for notebook/26: rays forced to 1, when a base fits, the needed bases of Peres, small systems with every ray in two bases"""
from fig import *
from itertools import combinations
FR = os.path.join(HERE, '../../experiments/forced-rays/'); FB = os.path.join(HERE, '../../experiments/few-bases/')

def colourings(n, A, T, first=False):
    out = set()
    def go(one, zero):
        best = None
        for t in T:
            if one & set(t): continue
            free = [v for v in t if v not in zero]
            if best is None or len(free) < len(best): best = free
        if best is None: out.add(one); return True
        z = zero
        for v in best:
            if go(one | {v}, z | A[v]) and first: return True
            z = z | {v}
        return False
    go(frozenset(), frozenset()); return out

def forced_thirty():
    V = [tuple(map(int, l.split())) for l in open(FR + 'always-1-on-30.txt') if l[0] != '#']; n = len(V); E = graph(V); T = triangles(n, E); A = [frozenset(j for e in E if i in e for j in e if j != i) for i in range(n)]
    C = colourings(n, A, T); assert n == 30 and len(C) == 1; one = next(iter(C)); print(len(one), 'always 1')
    U = [unit(v) for v in V]
    def frame(t):                                                   # a frame a, b, c with a, b, c perpendicular to the three rays, if there is one
        w1, w2, w3 = (U[i] for i in t); p = unit(cross(w1, (.3, .5, .81))); q = cross(w1, p); g = lambda s: tuple(math.cos(s) * x + math.sin(s) * y for x, y in zip(p, q))
        def h(s): a = g(s); b = cross(a, w2); return dot(cross(a, b), w3)
        for k in range(720):
            s, e = k * pi / 720, (k + 1) * pi / 720
            if h(s) * h(e) < 0:
                for _ in range(50):
                    m = (s + e) / 2
                    if h(s) * h(m) <= 0: e = m
                    else: s = m
                a = g(s); b = unit(cross(a, w2)); return a, b, unit(cross(a, b))
    F = [(t, frame(t)) for t in combinations(sorted(one), 3)]; F = [x for x in F if x[1] and sum(abs(dot(b, u)) < 1e-9 for b in x[1] for u in U) == 3 and max(abs(dot(b, u)) for b in x[1] for u in U) < 1 - 1e-9]; assert F; t, B = F[0]
    assert all(abs(dot(b, U[i])) < 1e-9 for b, i in zip(B, t)) and max(abs(dot(B[0], B[1])), abs(dot(B[0], B[2]))) < 1e-9
    assert sum(abs(dot(b, u)) < 1e-9 for b in B for u in U) == 3, 'more right angles'
    AA = [set(a) for a in A] + [set(), set(), set()]
    for q in range(3):
        for j in [i for i in range(n) if abs(dot(B[q], U[i])) < 1e-9] + [n + r for r in range(3) if r != q]: AA[n + q].add(j); AA[j].add(n + q)
    assert not colourings(n + 3, [frozenset(a) for a in AA], T + [(n, n + 1, n + 2)])          # 33 rays, no colouring
    f = Fig('forced-thirty', 900, 430, 'Thirty rays with a single colouring'); f.text(24, 34, 'Thirty rays, one good colouring: three forced 1s stop a base', 16, bold=True)
    k = unit((.62, .5, .6)); up = lambda v: v if dot(v, k) >= 0 else tuple(-x for x in v)
    S = Sphere(f, 215, 235, 165, k); S.base()
    for b, i in zip(B, t): S.arc(up(b), up(U[i]), stroke=AQUA, sw=2.6)
    for i, j in combinations(range(3), 2): S.arc(up(B[i]), up(B[j]), stroke=INK, sw=1.4, dash='5 4')
    for v in range(n): f.dot(S.xy(up(U[v])), 7 if v in one else 5.5, ORANGE if v in one else BLUE3)
    for b in B: p = S.xy(up(b)); f.rect(p[0] - 7, p[1] - 7, 14, 14, INK, 2)
    f.key(440, 96, [('dot', ORANGE, 'always 1: nine rays'), ('dot', BLUE3, 'never 1: 21 rays'), ('box', INK, 'an extra base, three new rays'), ('line', AQUA, 'its only right angles to the thirty')], gap=26, size=13.5)
    f.lines(440, 222, ['Each new ray is perpendicular to a ray that is always 1.', 'So all three must be 0, and the base has no 1:', '33 rays, not colourable.', '', 'Without the condition that a base fits, 29 rays can', 'force five rays to 1. They lie too close together.'], size=13.5, fill=SOFT, dy=21); f.save()

def base_fits():
    f = Fig('base-fits', 900, 380, 'When a base fits on three rays'); f.text(24, 34, 'A base fits exactly when the three acute angles add up to 180° or more', 16, bold=True)
    for cx, A, t1, t2, c in ((160, 45, '45° each: no base fits', 'the rays lie too close together', RED), (450, 67, '67° each: a base fits', 'and one direction is near all three', AQUA), (740, 85, '85° each: a base fits', 'but no direction is within 45° of all', ORANGE)):
        s = math.sin(math.radians(A / 2)) / math.sin(pi / 3); r = math.asin(s); k = unit((1, 1, 1)); S = Sphere(f, cx, 180, 112, k); S.base()
        e1 = unit((1, -1, 0)); e2 = cross(k, e1); W = [tuple(math.cos(r) * k[i] + math.sin(r) * (math.cos(p) * e1[i] + math.sin(p) * e2[i]) for i in range(3)) for p in (pi / 2, pi / 2 + 2 * pi / 3, pi / 2 + 4 * pi / 3)]
        assert all(abs(math.degrees(math.acos(dot(a, b))) - A) < 1e-6 for a, b in combinations(W, 2)); g = sum(dot(a, b) ** 2 for a, b in combinations(W, 2)) + 2 * dot(W[0], W[1]) * dot(W[0], W[2]) * dot(W[1], W[2]); assert (g <= 1) == (3 * A >= 180) and (math.degrees(r) <= 45) == (A < 75.5)
        S.region(lambda p: math.cos(pi / 4) * -1 + dot(p, k), fill=BLUE2)
        for a, b in combinations(W, 2): S.arc(a, b, stroke=c, sw=2.4)
        for w in W: f.dot(S.xy(w), 7, ORANGE)
        f.text(cx, 322, t1, 14, INK, 'middle', bold=True); f.text(cx, 342, t2, 13, SOFT, 'middle')
    f.text(450, 368, 'orange: three rays that are always 1; blue: within 45° of the middle', 12.5, SOFT, 'middle'); f.save()

def peres_needed():
    V = [unit(v) for v in system('peres33')]; n = len(V); E = graph(V, 1e-7); T = triangles(n, E); A = [frozenset(j for e in E if i in e for j in e if j != i) for i in range(n)]; assert (n, len(T)) == (33, 16)
    D = [d for d in combinations(T, 3) if not colourings(n, A, [t for t in T if t not in d], True)]; assert len(D) == 1, len(D)
    assert not any(not colourings(n, A, [t for t in T if t not in D[0] and t != x], True) for x in T if x not in D[0]); D = D[0]
    f = Fig('peres-needed', 880, 400, 'Peres needs only 13 of its 16 bases'); f.text(24, 34, 'The 33 rays of Peres: 13 of the 16 bases do all the work', 16, bold=True)
    k = unit((.8, .47, .55)); up = lambda v: v if dot(v, k) >= 0 else tuple(-x for x in v); S = Sphere(f, 210, 220, 155, k); S.base()
    for t in [t for t in T if t not in D] + list(D):
        for a, b in combinations(t, 2): S.arc(up(V[a]), up(V[b]), stroke=ORANGE if t in D else BLUE3, sw=2.8 if t in D else 1.2)
    for v in range(n): f.dot(S.xy(up(V[v])), 5, INK)
    f.key(430, 100, [('line', BLUE3, 'the 13 bases that are needed'), ('line', ORANGE, 'three bases that may go without a 1')], gap=26, size=13.5)
    f.lines(430, 176, ['Drop the demand of a 1 for the three orange bases:', 'still no colouring. All 33 rays stay necessary.', 'Drop any fourth base, and there is one.', '', 'The same 13 bases are the ones whose gaps cover', 'the sphere (numerical). Conway-Kochen needs all', 'of its 17 bases.'], size=13.5, fill=SOFT, dy=21); f.save()

def two_bases():
    f = Fig('two-bases-record', 860, 330, 'Systems with every ray in at most two bases'); f.text(24, 34, 'The smallest known system with every ray in at most two bases', 16, bold=True)
    L = [('round 15', 72, BLUE3), ('round 25', 66, BLUE3), ('round 26', 55, BLUE), ('two needed bases', 42, ORANGE), ('Conway-Kochen', 31, AXIS)]; X = lambda v: 190 + 8.2 * v
    assert sum(1 for l in open(FB + 'flat55.txt') if l.strip()) == 55 and sum(1 for l in open(FB + 'weak42.txt') if l.strip()) == 42
    f.rect(X(28), 62, X(30) - X(28), 208, ORANGE2)
    for i, (t, v, c) in enumerate(L): y = 70 + 40 * i; f.text(176, y + 18, t, 13.5, INK, 'end'); f.rect(X(0), y, X(v) - X(0), 26, c, 3); f.text(X(v) + 8, y + 18, '%d rays' % v, 13.5, bold=True)
    f.line((X(0), 60), (X(0), 270), stroke=AXIS); f.text(X(29), 288, '28 to 30: open', 12.5, SOFT, 'middle')
    f.text(24, 314, 'Orange bar: a base that is not needed does not count. Conway-Kochen has rays in three bases; it is here for size only.', 12.5, SOFT); f.save()

ALL = [forced_thirty, base_fits, peres_needed, two_bases]
