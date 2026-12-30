"""Figures for notebook/40: one group"""
from fig import *

def one_group():
    f = Fig('one-group', 930, 430, 'One group, three questions'); f.text(24, 34, 'One group per graph: every question is about where it can be sent', 16, bold=True)
    f.rect(30, 165, 230, 110, BLUE2, 8, BLUE, 1.8); f.text(145, 195, 'the group G of the graph', 14.5, INK, 'middle', bold=True)
    f.text(145, 220, 'one half turn per direction', 13, INK, 'middle'); f.text(145, 240, 'twice = nothing', 13, INK, 'middle'); f.text(145, 260, 'base: a · b · c = nothing', 13, INK, 'middle')
    R = ((62, 'rotations of space', 'no half turn becomes "nothing"', 'a placement in space', ORANGE, ORANGE2), (180, 'three half turns i, j, k', 'no half turn becomes "nothing"', 'a colouring with three colours', AQUA, AQUA2), (298, '+1 and -1', 'no base becomes +1, +1, +1', 'a colouring with 0 and 1', SOFT, '#f0f0f0'))
    for y, t, c, q, col, fill in R:
        f.arrow((264, 220), (396, y + 40), col, 2); f.rect(400, y, 215, 80, fill, 8, col, 1.8); f.text(507, y + 32, t, 14, INK, 'middle', bold=True); f.text(507, y + 56, c, 12, SOFT, 'middle')
        f.text(640, y + 45, '= ' + q, 14.5, INK, bold=True)
    f.arrow((560, 178), (560, 145), AQUA, 1.8); f.text(570, 166, 'is a part of', 12, SOFT)
    f.arrow((560, 262), (560, 296), AQUA, 1.8); f.text(570, 283, 'one colour against the two others', 12, SOFT)
    f.text(24, 412, 'A Kochen-Specker system: the arrow to the top exists (with different directions apart), the one to the bottom does not.', 13, SOFT); f.save()

def half_turns():
    f = Fig('half-turns', 900, 370, 'The three half turns of a base'); f.text(24, 34, 'Two half turns about perpendicular axes make the half turn about the third', 16, bold=True)
    V = ((1, 0, 0), (0, 1, 0), (0, 0, 1)); p = unit((.5, .75, .5)); A = lambda v, x: tuple(2 * dot(v, x) * a - b for a, b in zip(v, x)); S = Sphere(f, 200, 205, 135, look=(1, .62, .5)); S.base()
    for v in V: S.circle(v, pi / 2, stroke=AXIS, sw=1)
    q = A(V[0], p); r = A(V[1], q); assert max(abs(a - b) for a, b in zip(r, A(V[2], p))) < 1e-12
    for v, c, t, dx, dy in zip(V, (BLUE, ORANGE, AQUA), 'abc', (-4, 14, 0), (24, 18, -14)): x = S.xy(v); f.line((200, 205), x, c, 2.5); f.dot(x, 7, c); f.text(x[0] + dx, x[1] + dy, t, 16, c, 'middle', bold=True)
    X = [S.xy(x) for x in (p, q, r)]; f.arrow(X[0], X[1], BLUE, 2); f.arrow(X[1], X[2], ORANGE, 2); f.arrow(X[0], X[2], AQUA, 2, dash='5 4')
    for x, t in zip(X, ('p', 'after a', 'after a and b')): f.dot(x, 5, INK); f.text(x[0] + 9, x[1] - 8, t, 13, INK)
    f.lines(410, 95, ['a · a = b · b = c · c = nothing', 'a · b = b · a = c', 'a · b · c = nothing'], size=15, dy=26, bold=True)
    f.lines(410, 200, ['Turn p by a, then by b (solid arrows).  The half', 'turn about c does the same in one step (dashed).'], size=13.5, dy=20)
    f.lines(410, 262, ['Conversely: two different half turns commute only if', 'their axes are perpendicular.  So the rules of the group', 'know when two directions are at a right angle.'], size=13.5, dy=20, fill=SOFT); f.save()

CK = {1: 88, 2: 240, 3: 609, 4: 960, 5: 1346, 6: 1643, 7: 1444, 8: 1505, 9: 1503, 10: 1309, 11: 1319, 12: 998, 13: 806, 14: 668, 15: 564, 16: 441, 17: 301, 18: 225, 19: 98, 20: 116, 21: 47, 22: 35, 23: 34, 24: 29, 25: 10, 26: 12, 27: 12, 28: 6, 29: 6, 30: 4, 32: 1, 33: 4, 37: 1}
def bad_bases():
    assert sum(CK.values()) == 2 ** 14 and sum(k * v for k, v in CK.items()) * 4 == 37 * 2 ** 14
    f = Fig('bad-bases', 900, 340, 'The 16,384 sign choices of Conway-Kochen'); f.text(24, 34, 'Conway-Kochen: all 16,384 sign choices have a bad base', 16, bold=True)
    for k in range(38):
        x, v = 50 + 21.5 * k, CK.get(k, 0); h = 210 * v / 1643
        if v: f.rect(x, 280 - max(h, 1), 17, max(h, 1), BLUE3 if k > 1 else ORANGE, 1)
        if k % 5 == 0 or k == 37: f.text(x + 8, 298, str(k), 12.5, SOFT, 'middle')
    f.line((44, 280), (872, 280), AXIS, 1.2); f.text(58, 262, '0', 16, RED, 'middle', bold=True); f.text(80, 262 - 4, '88', 12.5, INK, 'middle', bold=True)
    f.text(460, 325, 'number of bases that become +1, +1, +1 (of 37)', 13, INK, 'middle')
    f.lines(560, 90, ['A colouring would be a choice with 0 bad bases.', 'There is none; 88 choices have only one.', 'The average is a quarter of 37.'], size=13.5, dy=20); f.save()

def looser_world():
    f = Fig('looser-world', 880, 360, 'Two of six colours'); f.text(24, 34, 'Two of six colours per ray: the rules for bases and right angles hold, but this is not space', 16, bold=True)
    C = ((0, 1), (2, 3), (0, 4), (1, 2), (3, 4)); H = (BLUE, ORANGE, AQUA, '#8e5bd0', '#e0b000'); P = [(180 + 110 * math.sin(2 * pi * i / 5), 205 - 110 * math.cos(2 * pi * i / 5)) for i in range(5)]
    for i in range(5): assert not set(C[i]) & set(C[i - 1]) and len(set(C[i]) & set(C[(i + 2) % 5])) == 1
    for i in range(5): f.line(P[i], P[(i + 2) % 5], H[(set(C[i]) & set(C[(i + 2) % 5])).pop()], 2, dash='6 5')
    for i in range(5): f.line(P[i], P[(i + 1) % 5], INK, 2.2)
    for (x, y), c in zip(P, C):
        f.rect(x - 24, y - 13, 48, 26, '#fff', 13, INK, 1.2)
        for k, j in enumerate(c): f.dot((x - 10 + 20 * k, y), 9, H[j]); f.text(x - 10 + 20 * k, y + 4.5, str(j + 1), 12, '#fff', 'middle', bold=True)
    f.key(370, 100, [('line', INK, 'right angle: no colour in common, c = 0')]); f.line((370, 118), (385, 118), BLUE, 2, dash='4 3'); f.text(392, 122, 'one of two colours in common, c = 1/2', 12.5, SOFT)
    f.lines(370, 170, ['Five other pairs, 1/2 each: 2.5 in total.', 'In space it is at most 2.'], size=15, dy=24, bold=True)
    f.lines(370, 232, ['So the ring of five is a rule about three dimensions.', 'The two older rules are not.'], size=13.5, dy=20, fill=SOFT); f.save()

def one_axis():
    f = Fig('one-axis', 900, 350, 'All turns about one axis commute'); f.text(24, 34, 'A law of space that the group does not know: turns about one axis commute', 16, bold=True)
    S = Sphere(f, 190, 200, 125, look=(1, .35, .6)); S.base(); S.circle((0, 0, 1), pi / 2, stroke=AXIS, sw=1.4); v = S.xy((0, 0, 1)); f.line((190, 200), v, BLUE, 2.5); f.dot(v, 8, BLUE); f.text(v[0], v[1] - 14, 'v', 16, BLUE, 'middle', bold=True)
    A = [math.radians(x) for x in (-48, 2, 58)]; Q = [(math.cos(t), math.sin(t), 0) for t in A]
    for q, t in zip(Q, 'abc'): x = S.xy(q); f.line((190, 200), x, INK, 1.6); f.dot(x, 7, INK); f.text(x[0] + (x[0] - 190) * .14, x[1] + 22, t, 16, INK, 'middle', bold=True)
    for (i, j), rad, c in (((0, 1), .52, ORANGE), ((0, 2), .74, AQUA)):
        P = [S.xy((rad * math.cos(t), rad * math.sin(t), 0)) for t in [A[i] + (A[j] - A[i]) * k / 30 for k in range(31)]]; f.poly(P[:-2], stroke=c, sw=2.5); f.arrow(P[-4], P[-1], c, 2.5)
    f.lines(390, 95, ['a, b and c are perpendicular to v.'], size=14.5, bold=True)
    f.key(390, 128, [('line', ORANGE, 'a · b: a turn about v by twice the angle between a and b'), ('line', AQUA, 'a · c: a turn about v by twice the angle between a and c')])
    f.lines(390, 200, ['In space: first one, then the other, or the other way', 'round: the same.'], size=14, dy=20)
    f.lines(390, 258, ['In the group of Conway-Kochen or Peres: not the same.', 'So that group is larger than what space shows.'], size=14, dy=20); f.save()

def folded_real():
    V = [(1,0,0),(0,1,0),(0,0,1),(0,1,1),(0,1,-1),(1,0,1),(1,0,-1),(1,1,0),(1,-1,0),(1,1,1),(1,-1,1),(1,1,-1)]
    E = [(i, j) for i in range(12) for j in range(i) if sum(a * b for a, b in zip(V[i], V[j])) == 0]; c = {0: 0, 1: 1, 2: 2}
    def go(i):
        if i == 12: return True
        for k in range(3):
            if all(c.get(a if b == i else b) != k for a, b in E if i in (a, b)):
                c[i] = k
                if go(i + 1): return True
                del c[i]
        return False
    assert go(3)
    pairs = ((9, 3), (10, 8), (11, 6)); H = (ORANGE, AQUA, '#8e5bd0'); hue = {v: H[k] for k, p in enumerate(pairs) for v in p}; assert all(c[a] == c[b] for a, b in pairs)
    f = Fig('folded-real', 900, 400, 'The same graph in space and folded'); f.text(24, 34, 'One graph, two kinds of placement, and no way from one to the other', 16, bold=True)
    for x0, real in ((200, 1), (560, 0)):
        S = Sphere(f, x0, 215, 125, look=(1, .45, .55)); S.base(); f.text(x0, 72, 'in space: 12 different rays' if real else 'folded: three lines', 14, INK, 'middle', bold=True)
        for k in range(3):
            a = S.xy([float(i == k) for i in range(3)]); f.line((x0, 215), a, AXIS, 1.6)
            if not real:
                L = [v for v in range(12) if c[v] == k]
                for i, v in enumerate(L): f.dot((a[0] + (i - (len(L) - 1) / 2) * 15, a[1]), 6.5, hue.get(v, INK))
        if real:
            Q = {}
            for v, x in enumerate(V):
                r = math.sqrt(sum(t * t for t in x)); u = [t / r for t in x]
                if u[0] + .45 * u[1] + .55 * u[2] < 0: u = [-t for t in u]
                Q[v] = S.xy(u)
            for (a, b), h in zip(pairs, H): f.line(Q[a], Q[b], h, 1.5, dash='4 4')
            for v in Q: f.dot(Q[v], 6.5, hue.get(v, INK))
    f.lines(710, 150, ['Each coloured pair is', '35 degrees apart in space', '(seen up to sign)', 'and coincides when folded.'], size=13.5, dy=20)
    f.lines(710, 255, ['Neither placement', 'can move.'], size=13.5, dy=20, bold=True); f.save()

def three_bases():
    f = Fig('three-bases', 900, 330, 'Three bases'); f.text(24, 34, 'Both planes at once would make two of the nine rays coincide', 16, bold=True)
    P = {'a0': (210, 85), 'a1': (330, 85), 'a2': (270, 150), 'b0': (430, 130), 'b1': (400, 225), 'b2': (470, 270), 'c0': (110, 130), 'c1': (140, 225), 'c2': (70, 270)}
    for t in 'abc': f.poly([P[t + k] for k in '012'], fill='#e9eef6', stroke=AXIS, sw=1.2, close=True)
    for p, q in (('a0', 'c0'), ('a1', 'b0')): f.line(P[p], P[q], INK, 2.2)
    for k, h, m, o in (('1', BLUE, 205, -4), ('2', ORANGE, 292, 4)):
        for x in ('b' + k, 'c' + k): f.line((270 + o, m), P[x], h, 2, dash='6 5')
        f.line((270 + o, m), (270 + o, 150), h, 2, dash='6 5')
    for x, p in P.items(): f.dot(p, 13, INK if x[1] == '0' or x[0] == 'a' else BLUE if x[1] == '1' else ORANGE); f.text(p[0], p[1] + 4, x, 11, '#fff', 'middle', bold=True)
    f.key(540, 110, [('line', INK, 'right angle'), ('line', BLUE, 'a2, b1, c1 in one plane'), ('line', ORANGE, 'a2, b2, c2 in one plane')])
    f.lines(540, 205, ['Shaded: the bases A, B and C.', 'One of the two planes is possible, both are not.'], size=13.5, dy=22); f.save()

ALL = [one_group, half_turns, bad_bases, looser_world, one_axis, folded_real, three_bases]
