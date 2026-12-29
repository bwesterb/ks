"""Figures for notebook/35: taking over the 1, four ways of counting, extra right angles"""
from fig import *

def take_over():
    f = Fig('take-over', 900, 350, 'Taking over the 1'); f.text(24, 34, 'A ray may take the 1 from a ray of its base that lies in no other base', 16, bold=True)
    for X, one, t in ((190, 'u', 'first u gets the 1'), (640, 'v', 'later v takes it over')):
        v = (X, 176); A = [(X - 96, 112), (X - 96, 240)]; C = [(X + 96, 112), (X + 96, 240)]
        for T in ([v] + A, [v] + C): f.poly(T, close=True, fill=BLUE2, stroke=BLUE, sw=2)
        for q in A + C + [v]: f.dot(q, 9, '#fff', INK, 1.6)
        f.dot(A[0] if one == 'u' else v, 9, ORANGE, INK, 1.6)
        for q, l, dx, dy in ((A[0], 'u', -20, 5), (v, 'v', 0, -18)): f.text(q[0] + dx, q[1] + dy, l, 15, INK, 'middle', bold=True)
        w = (X, 290); f.line((v[0], v[1] + 9), w, AQUA, 2); f.dot(w, 7, '#fff', INK, 1.4); f.text(X + 14, 296, 'extra right angle', 12.5, SOFT)
        f.text(X, 76, t, 14, INK, 'middle')
    f.line((360, 176), (452, 176), INK, 2); f.poly([(452, 168), (468, 176), (452, 184)], close=True, fill=INK)
    f.lines(24, 326, ['The left base keeps a 1, the right one gains one.  So only the extra right angles can still keep v from getting the 1.'], size=13.5, dy=20); f.save()

# experiments/pattern-rule/take-over.py
SUMS = [('every failure counts', 2.061, 1.947), ('with take-over', 1.279, 1.130), ('and half when two or more fail', 1.014, 1.001)]
def blame_sums():
    f = Fig('blame-sums', 860, 300, 'Total blame in two real systems'); f.text(24, 34, 'Total blame in two real systems: at least 1, and hardly more', 16, bold=True); X = lambda v: 290 + 240 * v
    for v in (0, .5, 1, 1.5, 2): f.line((X(v), 56), (X(v), 246), INK if v == 1 else GRID, 1.8 if v == 1 else 1); f.text(X(v), 264, v, 12.5, INK, 'middle')
    for i, (t, a, b) in enumerate(SUMS):
        y = 66 + 60 * i; f.text(276, y + 27, t, 13.5, INK, 'end')
        for j, (z, c) in enumerate(((a, BLUE), (b, AQUA))): f.rect(X(0), y + 22 * j, X(z) - X(0), 19, c, 2); f.text(X(z) + 7, y + 22 * j + 14, '%.3f' % z, 12.5)
    f.key(290, 288, [('box', BLUE, 'Conway-Kochen, 17 bases'), ('box', AQUA, 'Peres, 16 bases')], horizontal=True); f.save()

# experiments/pattern-rule/extra-pairs.py; groups: numerical, padded by 1.5 per cent
ONE = {25: .8808, 26: .9334, 27: .9440, 28: .9741, 29: 1.0268, 30: 1.0373, 31: 1.0478, 32: 1.0584, 33: 1.0689, 34: 1.0742, 35: 1.0795, 36: 1.0849}
GROUP = {29: .9637, 30: .9879, 31: 1.0121, 32: 1.0257, 33: 1.0392, 34: 1.0467, 35: 1.0541, 36: 1.0594}
def blame_extra():
    f = Fig('blame-extra', 860, 372, 'Blame and extra right angles'); f.text(24, 34, 'Three loose bases and four bow-ties: the most blame there can be', 16, bold=True); X = lambda e: 90 + 62 * (e - 25); Y = lambda v: 292 - 960 * (v - .86)
    for v in (.9, 1, 1.1): f.line((70, Y(v)), (790, Y(v)), INK if v == 1 else GRID, 1.8 if v == 1 else 1); f.text(60, Y(v) + 4, '%.1f' % v, 12.5, INK, 'end')
    for e in ONE: f.text(X(e), 316, e, 12.5, INK, 'middle')
    for D, c in ((ONE, BLUE), (GROUP, ORANGE)): f.poly([(X(e), Y(v)) for e, v in D.items()], stroke=c, sw=2); [f.dot((X(e), Y(v)), 5.5, c, '#fff', 1) for e, v in D.items()]
    f.text(430, 336, 'extra right angles', 13, SOFT, 'middle'); f.text(796, Y(1) + 4, 'needed', 12.5)
    f.key(90, 360, [('dot', BLUE, 'each base alone (certified)'), ('dot', ORANGE, 'a bow-tie counts once (numerical)')], horizontal=True); f.save()

def blame_polygons():
    f = Fig('blame-polygons', 900, 452, 'Where a base cannot fail'); f.text(24, 34, 'Three polygons in which the base cannot fail', 16, bold=True)
    A = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]; C = [BLUE2, AQUA2, '#ece4fa']; r = math.sqrt(.5)
    N = [[(0, r, r), (0, r, -r)], [(r, 0, r), (r, 0, -r)], [(r, r, 0), (r, -r, 0)]]; q = lambda p, v: abs(dot(p, v))
    free = lambda i: lambda p: q(p, A[i]) - max(q(p, w) for w in [A[j] for j in range(3) if j != i] + N[i])
    S = Sphere(f, 220, 222, 150, look=(1, .8, .62)); S.base(ORANGE)
    for i in range(3): S.region(free(i), step=1.5, fill=C[i], stroke=INK, sw=1)
    S2 = Sphere(f, 660, 222, 150, look=(1, 0, 0)); S2.base('#fafafa'); S2.region(free(0), step=1.5, fill=C[0], stroke=INK, sw=1.2); S2.circle(A[0], pi / 4, stroke=BLUE, sw=1.6, dash='5 4')
    for i in range(3): x, y = S.xy(A[i]); f.dot((x, y), 5, INK); f.text(x + 9, y - 8, 'abc'[i], 15, INK, bold=True)
    f.dot((660, 222), 5, INK); f.text(669, 214, 'a', 15, INK, bold=True)
    for w, t in ((A[1], 'b'), (A[2], 'c'), (N[0][0], ''), (N[0][1], '')):
        for s in (1, -1):
            x, y = S2.xy(tuple(s * z for z in w)); f.dot((x, y), 5, INK if t else '#fff', INK, 1.4)
            if t: f.text(x + (14 if t == 'b' else 0) * (1 if x > 660 else -1), y + (5 if t == 'b' else -10 if y < 222 else 20), t, 14, INK, 'middle', bold=True)
    f.text(220, 418, 'orange: here the base can fail, 9.33%', 13.5, INK, 'middle'); f.text(660, 418, 'seen along a: eight sides, all touching 45 degrees', 13.5, INK, 'middle')
    f.text(660, 438, 'white dots: the two neighbours of a', 12.5, SOFT, 'middle'); f.save()

ALL = [take_over, blame_sums, blame_extra, blame_polygons]
