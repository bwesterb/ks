"""Figures for notebook/42: nine structures left"""
import math
from fig import *

def five_and_nine():
    f = Fig('five-and-nine', 900, 400, 'A group of five bases and a group of nine')
    f.text(24, 34, 'The case that was left out: a group of five bases and a group of nine', 16, bold=True)
    def group(cx, cy, r, n, chords, x=None):
        P = [(cx + r * math.sin(2 * math.pi * i / n), cy - r * math.cos(2 * math.pi * i / n)) for i in range(n)]
        E = [(i, (i + 1) % n) for i in range(n)] + chords; deg = [sum(v in e for e in E) for v in range(n)]
        assert len({frozenset(e) for e in E}) == len(E) and all(d in (2, 3) for d in deg)
        for a, b in E: f.line(P[a], P[b], BLUE, 2.4)
        k = 0
        for v, p in enumerate(P):
            if deg[v] == 2:
                k += 1; q = (cx + (p[0] - cx) * (r + 38) / r, cy + (p[1] - cy) * (r + 38) / r)
                f.line(p, q, ORANGE, 2.4); f.dot(q, 6, ORANGE)
                if v == x: f.text(q[0] + 12, q[1] + 5, 'x', 16, bold=True)
        for p in P: f.dot(p, 12, INK)
        return len(E), k
    assert group(150, 205, 75, 5, [], 0) == (5, 5); assert group(440, 205, 100, 9, [(1, 5), (4, 8), (7, 2)]) == (12, 3)
    f.text(150, 365, '5 bases, 10 directions', 13.5, INK, 'middle'); f.text(440, 365, '9 bases, 15 directions', 13.5, INK, 'middle')
    f.key(630, 90, [('dot', INK, 'a base'), ('line', BLUE, 'a direction in two bases'), ('line', ORANGE, 'a direction in one base')])
    f.lines(630, 180, ['Take x out of play and choose', 'something else in the five.', 'Nine bases are left, but the', 'argument handles only seven.'], size=13.5, dy=20)
    f.lines(630, 285, ['Repair: each group still has', 'two orange directions. Four', 'right angles between two and', 'two can’t happen in space.'], size=13.5, dy=20, bold=True); f.save()

def nine_left():
    import round41
    flat = {'0,1,2 0,3,4 5,6,7 5,8,9 10,11,12 10,13,14 1,15,16': '042c', '0,1,2 0,3,4 5,6,7 5,8,9 10,11,12 10,13,14 15,16,17 15,18,19': '043c'}
    W = dict(round41.WHY)
    for i, s in enumerate(round41.S18):
        T = [tuple(t.split(',')) for t in s.split()]; r = {}
        for t in T:
            for v in t: r[v] = r.get(v, 0) + 1
        if s in flat: W[i] = flat[s]
        # 024: one ray in three bases, and it shares no base with a ray in two bases
        if i not in W and 3 in r.values() and all(sum(r[v] > 1 for v in t) == 1 for t in T if any(r[v] == 3 for v in t)): W[i] = '024'
    assert len(W) == 9, W; round41.eighteen('nine-left', W)

def twelve_interior():
    X = system('ck31'); f = Fig('twelve-interior', 900, 450, 'Conway-Kochen: twelve directions off the three planes')
    f.text(24, 34, 'Three planes at right angles, and the 31 directions of Conway and Kochen', 16, bold=True)
    Q = Cube(f, 235, 250, 175); Q.draw(grid=())
    for a, b in (((1, -1, 0), (1, 1, 0)), ((1, 0, -1), (1, 0, 1)), ((-1, 1, 0), (1, 1, 0)), ((0, 1, -1), (0, 1, 1)), ((-1, 0, 1), (1, 0, 1)), ((0, -1, 1), (0, 1, 1))): f.line(Q.xy(a), Q.xy(b), BLUE, 3)
    k = [0, 0, 0]
    for v in X:
        z = sum(abs(x) < 1e-9 for x in v); k[z] += 1
        if z: f.dot(Q.at(v), 6 if z == 1 else 9, BLUE)
    for v in X:
        if all(abs(x) > 1e-9 for x in v): f.dot(Q.at(v), 8, ORANGE)
    assert k == [12, 16, 3], k
    f.key(480, 95, [('line', BLUE, 'where the three planes cut the cube'), ('dot', BLUE, 'on a plane: 3 axes and 16 others'), ('dot', ORANGE, 'off all three planes: 12')], gap=26, size=13.5)
    f.lines(480, 205, ['A direction is drawn as the point where its', 'line leaves the cube.'], size=13.5, dy=20, fill=SOFT)
    f.lines(480, 270, ['Turn the three planes any way you like, in', 'any system: at least 12 are off them.'], size=14.5, dy=22, bold=True); f.save()

def ring_of_six():
    f = Fig('ring-of-six', 920, 400, 'A ring of six bases'); f.text(24, 34, 'Six bases in a ring: not every pair of neighbours can be turned by 45 degrees', 16, bold=True)
    c = (165, 215); at = lambda r, i: (c[0] + r * math.sin(pi * i / 3), c[1] - r * math.cos(pi * i / 3))
    for i in range(6): f.poly([at(82, i), at(82, i + 1), at(125, i + .5)], close=True, fill=BLUE2, stroke=BLUE, sw=1.6)
    for i in range(6): f.dot(at(125, i + .5), 5, BLUE); f.dot(at(82, i), 8, ORANGE)
    f.lines(165, 372, ['a triangle is a base, orange: in two bases'], size=13, fill=SOFT, anchor='middle')
    f.text(615, 76, 'Two neighbours, seen along the direction they share', 14, INK, 'middle', bold=True)
    tot = 0
    for j, (a, n, t) in enumerate(((45, 0, 'best for one pair'), (36.76, 4, 'four times in the ring'), (28.20, 2, 'twice in the ring'))):
        x, y = 420 + 195 * j, 185; F = math.cos(2 * a * pi / 180) ** 2; tot += n * F
        for k in range(2):
            for col, b in ((BLUE, 0), (AQUA, a)):
                w = (b + 90 * k) * pi / 180; d = (68 * math.cos(w), 68 * math.sin(w)); f.line((x - d[0], y - d[1]), (x + d[0], y + d[1]), col, 3)
        f.dot((x, y), 7, ORANGE); f.text(x, 285, 'turned by %s°' % ('45' if a == 45 else '%.1f' % a), 14, INK, 'middle', bold=True)
        f.text(x, 306, 'price %.2f' % F, 14, RED if F > .01 else INK, 'middle', bold=True); f.text(x, 326, t, 12.5, SOFT, 'middle')
    assert abs(tot - .9343) < 2e-3, tot
    f.text(615, 366, 'cheapest ring: 4 × 0.08 + 2 × 0.31 = 0.93 (proved: at least 0.92)', 14.5, INK, 'middle', bold=True); f.save()

def two_close():
    import random
    R = random.Random(5); g = lambda: unit([R.gauss(0, 1) for _ in range(3)]); t = 42 * pi / 180
    h, q = unit((.95, .1, .62)), None
    e = unit(cross(h, (0, 0, 1))); q = tuple(math.cos(t) * a + math.sin(t) * b for a, b in zip(h, e))
    f = Fig('two-close', 900, 440, 'Two directions at most 45 degrees apart'); f.text(24, 34, 'Two directions at most 45° apart, both 1, and four separate bases', 16, bold=True)
    S = Sphere(f, 225, 240, 165, look=unit(tuple(a + b for a, b in zip(h, q)))); S.base()
    flip = lambda v: v if S.z(v) >= 0 else tuple(-x for x in v)
    # each base gets a right angle to h or to q, so that something is forbidden
    B = []
    while len(B) < 4:
        k = len(B); p = (h, q)[k % 2]; a = unit(cross(p, g())); b = unit(cross(a, g())); T = [flip(v) for v in (a, b, cross(a, b))]
        if min(S.z(v) for v in T) > .16 and all(math.acos(min(1, abs(dot(u, v)))) > .2 for u in T for V in B + [[h, q]] for v in V): B.append(T)
    from itertools import product
    ok = lambda c: all(abs(dot(u, v)) > .06 for i, u in enumerate(c) for v in c[:i])
    C = max((c for c in product(*B) if ok(c + (h, q))), key=lambda c: min(abs(dot(u, v)) for i, u in enumerate(c + (h, q)) for v in (c + (h, q))[:i]))
    for p in (h, q): S.circle(p, pi / 2, stroke=RED, sw=1.8, dash='6 5')
    for T, c in zip(B, C):
        for i in range(3): S.arc(T[i], T[i - 1], stroke=BLUE, sw=1.5)
        for v in T: f.dot(S.xy(v), 8 if v is c else 5, AQUA if v is c else '#fff', AQUA if v is c else BLUE, 1.6)
    for p in (h, q): f.dot(S.xy(p), 10, ORANGE)
    f.key(470, 100, [('dot', ORANGE, 'the two directions, both 1 (here 42° apart)'), ('dash', RED, 'at a right angle to one of them: must be 0'), ('line', BLUE, 'four bases'), ('dot', AQUA, 'the 1 chosen in each base')], gap=26, size=13.5)
    f.lines(470, 230, ['With at most 45° between the two, this always', 'works: in every base one can be chosen so', 'that no two 1s are at a right angle.'], size=14.5, dy=22, bold=True); f.save()


def shared_by_bases():
    """Order 29: arrangements of bases by the largest number of bases at one direction."""
    D = {11: {2: 7, 3: 8, 4: 2, 5: 1}, 12: {2: 53, 3: 176, 4: 83, 5: 36}, 13: {2: 426, 3: 4698, 4: 2927, 5: 1337}, 14: {2: 3480, 3: 135749, 4: 102539, 5: 38762}}
    TOTAL = {11: 18, 12: 348, 13: 9388, 14: 280530}
    f = Fig('shared-by-bases', 900, 330, 'How many bases share a direction, by number of bases')
    f.text(24, 34, 'Most bases that share one direction, in all arrangements on 29 directions', 16, bold=True)
    C = {2: ORANGE, 3: '#9db8d9', 4: '#5f86b8', 5: BLUE}; x0, w = 215, 560
    for i, (m, d) in enumerate(D.items()):
        assert sum(d.values()) == TOTAL[m]; y = 65 + 52 * i; x = x0
        f.text(24, y + 23, '%d bases' % m, 14.5, bold=True); f.text(200, y + 23, format(TOTAL[m], ','), 13.5, INK, 'end')
        for k, v in d.items():
            b = w * v / TOTAL[m]; f.rect(x, y, max(b - 1.5, 1.5), 34, C[k]); x += b
        f.text(x0 + w + 12, y + 23, ('%.1f%%' if m > 12 else '%.0f%%') % (100 * d[2] / TOTAL[m]), 14.5, ORANGE, bold=True)
    for j, (k, t) in enumerate(((2, 'two: flat'), (3, 'three'), (4, 'four'), (5, 'five or more'))):
        f.rect(215 + 145 * j, 284, 18, 18, C[k]); f.text(240 + 145 * j, 298, t, 13.5)
    f.save()

def tables_and_lean():
    """How the tables of EighteenActive are made and checked."""
    f = Fig('tables-and-lean', 900, 250, 'The tables are made by a program and checked by Lean')
    f.text(24, 34, 'The program looks for the steps; Lean checks every one of them', 16, bold=True)
    B = [('cases.json', ['57 graphs,', '20 KB'], PALE), ('make-tables.sh', ['searches the steps,', 'about 20 minutes'], ORANGE2), ('twelve tables', ['1.1 million steps,', '34 MB'], PALE), ('Lean', ['checks each step,', 'about 9 minutes'], BLUE2)]
    for i, (t, l, c) in enumerate(B):
        x = 24 + 222 * i; f.rect(x, 65, 180, 96, c, 8); f.text(x + 90, 95, t, 15, INK, 'middle', bold=True)
        f.lines(x + 90, 120, l, size=13.5, dy=20, anchor='middle')
        if i: f.line((x - 38, 113), (x - 8, 113), INK, 2); f.poly([(x - 14, 107), (x - 6, 113), (x - 14, 119)], stroke=INK, sw=2)
    f.text(336, 192, 'need not be trusted', 13.5, ORANGE, 'middle', bold=True); f.text(780, 192, 'is all you have to trust here', 13.5, BLUE, 'middle', bold=True)
    f.text(24, 228, 'A wrong table makes Lean stop with an error. That the 57 graphs are all there are is a separate assumption.', 13.5)
    f.save()

ALL = [nine_left, twelve_interior, ring_of_six, two_close, five_and_nine, shared_by_bases, tables_and_lean]
