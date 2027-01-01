"""Figures for notebook/43: the space of bases.  A base is a rotation up to the 24 rotations of the cube; drawn by its
rotation vector n tan(angle/2).  Then all bases = a truncated cube, and the bases through one direction = straight pieces."""
import math, itertools, random
from fig import *

def mul(p, q):
    a, b = p[0], q[0]; u, v = p[1:], q[1:]; c = cross(u, v)
    return (a * b - dot(u, v),) + tuple(a * v[i] + b * u[i] + c[i] for i in range(3))
def turn(n, t): n = unit(n); return (math.cos(t / 2),) + tuple(math.sin(t / 2) * x for x in n)
def rot(q, v): return mul(mul(q, (0,) + tuple(v)), (q[0], -q[1], -q[2], -q[3]))[1:]
def group():
    G = [(1, 0, 0, 0)]; S = [turn((1, 0, 0), pi / 2), turn((0, 0, 1), pi / 2)]
    for g in G:
        for s in S:
            h = mul(g, s)
            if all(abs(abs(sum(a * b for a, b in zip(h, k))) - 1) > 1e-6 for k in G): G.append(h)
    assert len(G) == 24; return G
GROUP = group()
def rep(q):
    """the copy of the base in the truncated cube, and which of the 24 was used"""
    k = max(range(24), key=lambda k: (round(abs(mul(q, GROUP[k])[0]), 9), -k)); r = mul(q, GROUP[k])
    return tuple(x / r[0] for x in r[1:]), k
def perm(k): return tuple(max(range(3), key=lambda j: abs(rot(GROUP[k], [(1, 0, 0), (0, 1, 0), (0, 0, 1)][i])[j])) for i in range(3))
def from_frame(F):
    """quaternion of a right-handed orthonormal frame (columns)"""
    M = [[F[j][i] for j in range(3)] for i in range(3)]; best = None
    for q in ((1 + M[0][0] + M[1][1] + M[2][2], M[2][1] - M[1][2], M[0][2] - M[2][0], M[1][0] - M[0][1]),
              (M[2][1] - M[1][2], 1 + M[0][0] - M[1][1] - M[2][2], M[0][1] + M[1][0], M[0][2] + M[2][0]),
              (M[0][2] - M[2][0], M[0][1] + M[1][0], 1 - M[0][0] + M[1][1] - M[2][2], M[1][2] + M[2][1]),
              (M[1][0] - M[0][1], M[0][2] + M[2][0], M[1][2] + M[2][1], 1 - M[0][0] - M[1][1] + M[2][2])):
        n = math.sqrt(sum(x * x for x in q))
        if best is None or n > best[0]: best = (n, tuple(x / n for x in q))
    return best[1]
def frame(a, b): a, b = unit(a), unit(b); return [a, b, cross(a, b)]
def walk(q, n, t, N=360):
    """turn the base q about n by t: pieces inside the truncated cube, each (points, copy)"""
    out = []
    for i in range(N + 1):
        p, k = rep(mul(turn(n, t * i / N), q))
        if out and out[-1][1] == k and math.dist(out[-1][0][-1], p) < .2: out[-1][0].append(p)
        else: out.append(([p], k))
    return out
def loop(v, tilt=(1, 0, 0, 0)):
    v = rot(tilt, unit(v)); w = unit(cross(v, (.3, .5, .8))); return walk(from_frame(frame(v, w)), v, pi / 2)

C8 = math.tan(pi / 8)
def rad(a): return a * pi / 180
def unit4(q): n = math.sqrt(sum(x * x for x in q)); return tuple(x / n for x in q)
class Space:
    """orthographic view of the truncated cube"""
    def __init__(s, f, cx, cy, r, look=(1, .42, .36), up=(0, 0, 1)):
        s.f, s.cx, s.cy, s.r = f, cx, cy, r / C8; s.k = unit(look); s.i = unit(cross(up, s.k)); s.j = cross(s.k, s.i)
        c, d = C8, 1 - 2 * C8; s.V = [v for a in itertools.product((1, -1), repeat=3) for v in ((a[0] * c, a[1] * c, a[2] * d), (a[0] * c, a[1] * d, a[2] * c), (a[0] * d, a[1] * c, a[2] * c))]
        s.N = [tuple(e * (i == j) for i in range(3)) for j in range(3) for e in (1, -1)] + [unit(a) for a in itertools.product((1, -1), repeat=3)]
        s.F = [[v for v in s.V if abs(dot(v, n) - max(dot(w, n) for w in s.V)) < 1e-9] for n in s.N]
        for n, P in zip(s.N, s.F):
            a = unit(cross(n, (.31, .52, .79))); b = cross(n, a); P.sort(key=lambda v: math.atan2(dot(v, b), dot(v, a)))
        assert sorted(map(len, s.F)) == [3] * 8 + [8] * 6
    def xy(s, p): return (s.cx + s.r * dot(p, s.i), s.cy - s.r * dot(p, s.j))
    def back(s, tri=None):
        for n, P in zip(s.N, s.F):
            if dot(n, s.k) <= 0: s.f.poly([s.xy(v) for v in P], close=True, fill='#fbfbfb' if len(P) == 8 else '#f1f1f1', stroke=GRID, sw=1.2)
    def front(s):
        for n, P in zip(s.N, s.F):
            if dot(n, s.k) > 0: s.f.poly([s.xy(v) for v in P], close=True, stroke=AXIS, sw=1.4)
    def curve(s, W, col, sw=2.4, op=None):
        for P, k in W:
            if len(P) > 1: s.f.poly([s.xy(P[0]), s.xy(P[-1])], stroke=col, sw=sw, op=op)

def straight(W):
    return all(math.dist(P[0], P[-1]) > sum(math.dist(a, b) for a, b in zip(P, P[1:])) - 1e-6 for P, k in W)

def one_and_two():
    f = Fig('frame-space-loops', 940, 430, 'The space of bases, with the loops of one and two directions')
    f.text(24, 34, 'Every point in this shape is one position of a base; every direction is a loop', 16, bold=True)
    a, b, c = (.25, .2, 1), None, None; b = cross(a, (.55, 1, .1)); a = unit(a); b = unit(b); w = unit(cross(a, b)); c = tuple(math.cos(.6) * a[i] + math.sin(.6) * (.6 * b[i] + .8 * w[i]) for i in range(3))
    A, B, D = loop(a), loop(b), loop(c); assert straight(A + B + D) and abs(dot(a, b)) < 1e-9
    for x, (L, t, u) in enumerate((([(A, BLUE)], 'one direction', ['All bases that contain it. Leave through', 'a face, come back through the opposite', 'one: after a turn of 90° you’re back.']),
                                   ([(A, BLUE), (B, ORANGE)], 'two at a right angle', ['The loops cross in exactly one point: the', 'base that contains both directions.']),
                                   ([(A, BLUE), (D, AQUA)], 'two not at a right angle', ['The loops never meet. These two directions', 'are 34° apart, and so are the loops at', 'their closest.']))):
        S = Space(f, 165 + 305 * x, 212, 82); S.back()
        for W, col in L: S.curve(W, col, 3)
        if x == 1:
            p, _ = rep(from_frame(frame(a, b))); assert min(math.dist(p, q) for P, k in A for q in P) < .01 and min(math.dist(p, q) for P, k in B for q in P) < .01; f.dot(S.xy(p), 7, INK)
        S.front(); f.text(165 + 305 * x, 70, t, 14.5, INK, 'middle', bold=True); f.lines(38 + 305 * x, 362, u, size=12.5, dy=19)
    assert round(math.degrees(math.acos(abs(dot(a, c))))) == 34; f.save()

def whole(name='frame-space-ck31', tilt=(1, 0, 0, 0)):
    X = [unit(v) for v in system('ck31')]; f = Fig(name, 940, 500, 'Conway-Kochen in the space of bases')
    f.text(24, 34, 'The 31 directions of Conway and Kochen: 31 loops of the same length', 16, bold=True)
    S = Space(f, 260, 275, 142); S.back()
    for v in X:
        W = loop(v, tilt); assert straight(W); S.curve(W, BLUE, 1.7, .75)
    T = {}
    for i in range(31):
        for j in range(i):
            if abs(dot(X[i], X[j])) < 1e-9:
                c = cross(X[i], X[j]); k = [m for m in range(31) if abs(abs(dot(c, X[m])) - 1) < 1e-9]; T[tuple(sorted([i, j] + k))] = frame(X[i], X[j])
    n3 = sum(len(t) == 3 for t in T); assert (n3, len(T) - n3) == (17, 20)
    for t in sorted(T, key=len):
        p, _ = rep(mul(tilt, from_frame(T[t]))); f.dot(S.xy(p), 7 if len(t) == 3 else 5, ORANGE if len(t) == 3 else AQUA)
    S.front(); f.key(520, 110, [('line', BLUE, 'a direction'), ('dot', ORANGE, 'three loops cross: one of the 17 bases'), ('dot', AQUA, 'two loops cross: one of the 20 other right angles')], gap=28, size=14)
    f.lines(520, 235, ['Colouring means: choose loops, so that no', 'two chosen loops cross, and every orange', 'point lies on exactly one chosen loop.'], size=14.5, dy=23)
    f.lines(520, 330, ['For these 31 loops that’s impossible.'], size=14.5, bold=True); f.save()

def ring(want, seed, most=1):
    """random rings of five; the wanted effect with as few faces crossed as possible"""
    R = random.Random(seed); g = lambda: tuple(R.gauss(0, 1) for _ in range(3)); best = None
    for _ in range(4000):
        r0 = unit(g()); r1 = unit(cross(r0, g())); r2 = unit(cross(r1, g())); r4 = unit(cross(r0, g())); r3 = unit(cross(r2, r4)); r = [r0, r1, r2, r3, r4]
        if max(abs(dot(r[i], r[(i + 2) % 5])) for i in range(5)) > .97: continue
        q = from_frame(frame(r[0], r[1])); W = []; tot = 0; pts = [rep(q)[0]]
        for i in range(1, 6):
            a, x, b = r[i - 1], r[i % 5], r[(i + 1) % 5]
            t = math.atan2(dot(cross(a, b), x), dot(a, b)); t = (t + pi / 4) % (pi / 2) - pi / 4; tot += abs(t)
            W.append(walk(q, x, t, 60)); q = mul(turn(x, t), q); pts.append(rep(q)[0])
        # q is the first base again, with its axes moved
        q0 = from_frame(frame(r[0], r[1])); k = max(range(24), key=lambda k: abs(sum(a * b for a, b in zip(q, mul(q0, GROUP[k]))))); assert abs(sum(a * b for a, b in zip(q, mul(q0, GROUP[k])))) > 1 - 1e-9
        fixed = sum(i == j for i, j in enumerate(perm(k))); jumps = sum(len(w) - 1 for w in W); short = min(math.dist(P[0], P[-1]) for w in W for P, _ in w if len(P) > 1)
        if fixed == want and jumps <= most and (best is None or short > best[0]): best = (short, W, math.degrees(tot), pts, jumps)
    return best

def rings():
    f = Fig('frame-space-rings', 940, 450, 'Three rings of five bases in the space of bases'); f.text(24, 34, 'Five turns, back to the same base: did the axes move?', 16, bold=True)
    cols = [BLUE, AQUA, ORANGE, RED, '#7b61c4']
    for x, (want, seed, most, t, u) in enumerate(((3, 1, 0, 'stays inside', ['Nothing has moved.']), (1, 2, 1, 'once through an octagon', ['Two axes have swapped places, the third', 'one is where it was.']), (0, 3, 1, 'once through a triangle', ['All three axes have moved round. A', 'smallest system always has a ring like it.']))):
        b = ring(want, seed, most); assert b, want; short, W, tot, pts, jumps = b
        if want == 0: assert 190.5 < tot < 190.9
        if want == 1: assert tot > 90
        S = Space(f, 165 + 305 * x, 218, 84); S.back()
        for w, col in zip(W, cols): S.curve(w, col, 3.4)
        for p in pts[1:-1]: f.dot(S.xy(p), 5, INK)
        for p in (pts[0], pts[-1]): f.dot(S.xy(p), 8, INK)
        for w in W:
            for (P, _), (Q, _) in zip(w, w[1:]):
                for p in (P[-1], Q[0]): f.dot(S.xy(p), 7, '#fff', RED, 2.6)
        S.front(); f.text(165 + 305 * x, 72, t, 14.5, INK, 'middle', bold=True); f.lines(40 + 305 * x, 372, u + ['Turned %.1f° in total.' % tot], size=13, dy=20)
    f.save()

def saddle():
    """all directions at a right angle to a fixed one: with that one along the vertical axis their loops fill y = xz and x = -yz"""
    f = Fig('frame-space-saddle', 940, 430, 'The loops of all directions at a right angle to a fixed one')
    f.text(24, 34, 'All directions at a right angle to one fixed direction', 16, bold=True); z = (0, 0, 1); A = loop(z); n = 17
    L = [loop((math.cos(t), math.sin(t), 0)) for t in [pi * (i + .5) / (2 * n) - pi / 4 for i in range(2 * n)]]
    for i, W in enumerate(L):
        assert straight(W)
        for P, k in W:
            for x, y, h in P: assert min(abs(y - x * h), abs(x + y * h)) < 1e-6 or max(abs(x), abs(y), abs(h)) > C8 - 1e-6 or len(W) > 1
    for c, (R, t, u) in enumerate(((L[:n], 'a quarter turn of them', ['Each loop crosses the blue one once, at a right', 'angle. Together they fill a twisted strip: a saddle.']),
                                   (L, 'all of them', ['The next quarter turn gives a second saddle,', 'which crosses the first along the blue loop.']))):
        S = Space(f, 235 + 460 * c, 212, 92, look=(1, .55, .3)); S.back()
        for i, W in enumerate(R): S.curve(W, ORANGE if i < n else AQUA, 1.8, .85)
        S.curve(A, BLUE, 4); S.front(); f.text(235 + 460 * c, 70, t, 14.5, INK, 'middle', bold=True); f.lines(75 + 460 * c, 362, u, size=13, dy=20)
    f.save()

def cap():
    """choose p; every direction within 45 degrees of p gets a 1.  With p vertical: bases within 45 degrees of p's loop, a hyperboloid"""
    f = Fig('frame-space-cap', 940, 470, 'Colouring everything within 45 degrees of one direction, in the space of bases'); R = random.Random(4); z = (0, 0, 1)
    f.text(24, 34, 'Give a 1 to every direction within 45° of one chosen direction', 16, bold=True); c45 = math.sqrt(.5)
    for c, (t, u) in enumerate((('the loops that get a 1', ['Blue: the chosen direction. Green: directions at 22° from it;', 'their loops wind around the blue one. Grey: the wall of the', 'tube, 45° from the blue loop.']),
                                ('the bases without a 1', ['Red: bases outside the tube, 12% of the space. Large dots:', 'the 17 bases of Conway and Kochen, for one choice of the', 'blue direction. %d of them are left without a 1.']))):
        S = Space(f, 235 + 460 * c, 225, 100, look=(1, .55, .3)); S.back()
        if c == 0:
            for h in (-.36, -.18, 0, .18, .36):  # the wall of the tube, where the two sides at right angles to the axis allow it
                rr = C8 * math.sqrt(1 + h * h); f.poly([S.xy((rr * math.cos(t), rr * math.sin(t), h)) for t in [2 * pi * i / 72 for i in range(73)]], stroke='#8a8a8a', sw=1.3)
            for i in range(14):
                t0 = 2 * pi * i / 14; a = rad(22); d = (math.sin(a) * math.cos(t0), math.sin(a) * math.sin(t0), math.cos(a)); W = loop(d); assert straight(W) and len(W) <= 3
                big = max(W, key=lambda w: math.dist(w[0][0], w[0][-1]))[0]
                for x, y, h in big: assert abs(math.hypot(x, y) - math.tan(a / 2) * math.sqrt(1 + h * h)) < 1e-6
                S.curve(W, AQUA, 2.2)
        else:
            n = bad = 0
            while n < 9000:
                q = unit4([R.gauss(0, 1) for _ in range(4)]); n += 1
                if max(abs(rot(q, e)[2]) for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1))) < c45: bad += 1; f.dot(S.xy(rep(q)[0]), 1.7, '#f2a3a3', 'none', 0)
            assert abs(bad / n - (3 * c45 - 2)) < .012, bad / n
            X = [unit(v) for v in system('ck31')]; p = unit((.3, .62, .75)); a = unit(cross(p, z)); tilt = turn(a, math.acos(p[2])); assert math.dist(rot(tilt, p), z) < 1e-9
            T = {}
            for i in range(31):
                for j in range(i):
                    if abs(dot(X[i], X[j])) < 1e-9:
                        for k in range(j):
                            if abs(dot(X[i], X[k])) < 1e-9 and abs(dot(X[j], X[k])) < 1e-9: T[i, j, k] = max(abs(dot(X[m], p)) for m in (i, j, k))
            assert len(T) == 17; out = 0
            for (i, j, k), m in T.items():
                q = S.xy(rep(mul(tilt, from_frame(frame(X[i], X[j]))))[0]); out += m < c45; f.dot(q, 6.5, RED if m < c45 else AQUA)
            assert out > 0; u[2] = u[2] % out
        S.curve(loop(z), BLUE, 4); S.front(); f.text(235 + 460 * c, 72, t, 14.5, INK, 'middle', bold=True); f.lines(50 + 460 * c, 385, u, size=13, dy=20)
    f.save()

def stopped_too_early():
    """for-math-model 9: more_sweep.cpp, line 375, tests a bound halfway that only holds at the end."""
    q, p = 5, 0; n, t = 16 - p + 2 * q, 10; W = [(n, t)]
    for dn, dt in ((2, 1), (2, 1), (0, 1), (0, 1)): n += dn; t += dt; W.append((n, t))
    V = [t + 30 - n for n, t in W]; assert V == [14, 13, 12, 13, 14] and W[-1] == (30, 14)
    f = Fig('stopped-too-early', 900, 340, 'A test that is only right at the end was made halfway')
    f.text(24, 34, 'One arrangement that the program never tried: the test is right at the end, not halfway', 16, bold=True)
    X = lambda k: 130 + 165 * k; Y = lambda v: 250 - 70 * (v - 12)
    f.line((90, Y(14)), (830, Y(14)), RED, 2, dash='7 5'); f.text(838, Y(14) + 5, 'needed', 14, RED, bold=True)
    for v in (12, 13, 14): f.text(66, Y(v) + 5, str(v), 14.5, INK, 'end')
    for k in range(4): f.line((X(k), Y(V[k])), (X(k + 1), Y(V[k + 1])), BLUE, 2.5)
    for k, v in enumerate(V): f.dot((X(k), Y(v)), 9, ORANGE if v < 14 else BLUE)
    for k, l in enumerate((['start'], ['side with two', 'new directions'], ['side with two', 'new directions'], ['side with two', 'known ones'], ['side with two', 'known ones'])): f.lines(X(k), 284, l, size=13.5, dy=18, anchor='middle')
    f.text(X(1) + 14, Y(13) - 14, 'the program stops here', 14, ORANGE, bold=True); f.text(X(4) - 10, Y(14) - 18, '30 directions, 14 bases', 14, BLUE, 'middle', bold=True)
    f.text(24, 330, 'Height: bases that are still possible at 30 directions.', 13.5); f.save()


def by_a_maximum():
    """for-math-model 10: the two steps that replace the curves: turning at a maximum, and sin below its tangent"""
    f = Fig('by-a-maximum', 940, 370, 'Two steps of the shorter proof: a maximum over all frames, and the sine below its tangent')
    f.text(235, 34, '1. Take the best frame', 16, INK, 'middle', bold=True); f.text(705, 34, '2. The sine lies below its tangent', 16, INK, 'middle', bold=True)
    o = (225, 215); X, A, B = (225, 85), (365, 235), (130, 290)
    for q, n, c, d in ((X, 'x', BLUE, (0, -12)), (A, 'a', INK, (16, 5)), (B, 'b', INK, (-14, 12))):
        f.line(o, q, c, 3.5); f.text(q[0] + d[0], q[1] + d[1], n, 17, c, 'middle', bold=True)
    mix = lambda P, t: (o[0] + .62 * (math.cos(t) * (X[0] - o[0]) + math.sin(t) * (P[0] - o[0])), o[1] + .62 * (math.cos(t) * (X[1] - o[1]) + math.sin(t) * (P[1] - o[1])))
    for P in (A, B): f.poly([mix(P, rad(12 + 66 * i / 30)) for i in range(31)], stroke=ORANGE, sw=2.5)
    f.lines(40, 326, ['At the maximum both small turns (orange) change nothing', 'to first order. That makes x special.'], size=13, dy=20)
    x0, y0, w, h = 520, 275, 360, 165; ph = 1.0; S = lambda y, v: (x0 + w * y / pi, y0 - h * v)
    f.line((x0, y0), (x0 + w, y0), '#8a8a8a', 1); f.poly([S(pi * i / 90, math.sin(pi * i / 90)) for i in range(91)], stroke=BLUE, sw=3.5)
    T = lambda y: math.sin(ph) + math.cos(ph) * (y - ph); lo, hi = .02, 1.85
    assert all(T(pi * i / 900) >= math.sin(pi * i / 900) - 1e-12 for i in range(901))
    f.line(S(lo, T(lo)), S(hi, T(hi)), ORANGE, 2.5); f.dot(S(ph, math.sin(ph)), 6, INK); f.text(S(ph, 0)[0], y0 + 18, 'φ', 15, INK, 'middle'); f.text(x0 + w, y0 + 18, 'π', 15, INK, 'middle')
    f.lines(520, 326, ['With the inequality of the two means, this shows that two', 'selected rays of the star are never at a right angle.'], size=13, dy=20)
    f.save()


def two_reductions():
    """for-math-model 11: a limit keeps every ray; working modulo 2 loses those with two odd coordinates"""
    f = Fig('two-reductions', 940, 420, 'Reducing coordinates: in a limit every ray has an image, modulo 2 some have none')
    f.text(235, 34, 'A letter t goes to 0', 16, INK, 'middle', bold=True); f.text(705, 34, 'Whole numbers modulo 2', 16, INK, 'middle', bold=True)
    o, R = (235, 330), 215; P = lambda a, r=R: (o[0] + r * math.cos(rad(a)), o[1] - r * math.sin(rad(a)))
    for a, c in ((25, ORANGE), (115, BLUE)):
        l = a - 25; f.line(o, P(l, R + 5), c, 2, dash='6 5'); f.line(o, P(a), c, 4)
        f.arrow(P(a - 3, 150), P(l + 3, 150), c, 2); f.dot(P(l, R + 5), 7, c)
    f.text(P(25)[0] - 4, P(25)[1] - 10, '(1, t, 0)', 14, ORANGE, 'middle', bold=True); f.text(P(115)[0] - 6, P(115)[1] - 10, '(−t, 1, 0)', 14, BLUE, 'middle', bold=True)
    f.text(P(0)[0] - 4, 352, '(1, 0, 0)', 14, ORANGE, 'middle', bold=True); f.text(247, 108, '(0, 1, 0)', 14, BLUE, bold=True)
    f.lines(30, 388, ['Every ray has a limit, and right angles stay right angles.', 'So a colouring of the limits colours the original.'], size=13, dy=20)
    C, g = (705, 330), 62; Q = lambda x, y: (C[0] + g * x, C[1] - g * y); seen = [0, 0]
    for x in range(-3, 4):
        for y in range(0, 5):
            if math.gcd(x, y) != 1: continue
            bad = x % 2 and y % 2; assert ((x * x + y * y) % 2 == 0) == bool(bad); seen[bool(bad)] += 1
            f.cross(Q(x, y), 5, RED, 2.5) if bad else f.dot(Q(x, y), 6, ORANGE if x % 2 else BLUE)
    assert min(seen) > 3
    for v, c in (((2, 1), BLUE), ((-1, 2), ORANGE), ((1, 1), RED), ((-1, 1), RED)): f.line(C, Q(*v), c, 2.5)
    f.dot(C, 4, INK)
    f.lines(500, 368, ['Orange becomes (1, 0, 0), blue becomes (0, 1, 0). The red crosses', 'have two odd coordinates: their length squared is even, so as unit', 'vectors they have a denominator at 2 and no image.'], size=13, dy=20)
    f.save()


def small_only():
    """for-math-model 12: three properties of the recorded graphs that stop holding, and the sealed base behind one of them"""
    f = Fig('small-only', 940, 400, 'Three properties that hold for the smallest recorded systems and fail later, and a sealed base')
    f.text(235, 34, 'A sealed base', 16, INK, 'middle', bold=True); f.text(690, 34, 'True for small systems only', 16, INK, 'middle', bold=True)
    C = (235, 190); T = [(C[0] + 48 * math.cos(rad(a)), C[1] - 48 * math.sin(rad(a))) for a in (90, 210, 330)]; O = [(C[0] + 125 * math.cos(rad(a)), C[1] - 125 * math.sin(rad(a))) for a in (90, 210, 330)]
    for t, o in zip(T, O): f.line(t, o, '#8a8a8a', 2.5)
    f.poly(T, close=True, fill=BLUE2, stroke=BLUE, sw=2.5)
    for t in T: f.dot(t, 8, INK)
    for o in O: f.dot(o, 11, ORANGE); f.text(o[0] + 18, o[1] + 5, '1', 16, ORANGE, bold=True)
    f.lines(40, 322, ['Each ray of the base has one neighbour outside. Leave out', 'one of the three: then all three neighbours are 1, and no', 'selected rays, however many, generate the base.'], size=13, dy=20)
    x0, k = 540, 24; X = lambda n: x0 + k * (n - 31)
    for i, (t, n) in enumerate((('three generators after every deletion', 33), ('one deletion gives three proper labels', 37), ('every ray is 1 after deleting some neighbour', 41))):
        y = 78 + 74 * i; f.text(x0, y, t, 13.5, INK)
        f.rect(x0, y + 10, k * (n - 31), 20, AQUA); f.rect(X(n), y + 10, k * (47 - n), 20, '#e4e4e4'); f.cross((X(n) + k / 2, y + 20), 6, RED, 3)
    for n in range(31, 47, 3): f.text(X(n) + k / 2, 292, str(n), 13, INK, 'middle')
    f.lines(540, 322, ['Number of rays. The cross is the first recorded graph', 'for which it fails; other graphs of that order can pass.', 'All 21,153 graphs have numerical coordinates.'], size=13, dy=20)
    f.save()


def loose_contacts():
    """for-math-model 13: the 703 ways the two loose bases of line 41 meet the seven ordinary rays, by number of contacts"""
    N = [1, 3, 16, 41, 113, 176, 214, 108, 31]; assert sum(N) == 703
    f = Fig('loose-contacts', 760, 330, 'The 703 ways in which the two loose bases on line 41 can meet the ordinary rays, by number of right angles')
    f.text(40, 32, 'Right angles between two loose bases and the seven shared rays', 16, INK, bold=True)
    for k, n in enumerate(N):
        x = 60 + 72 * k; h = 180 * n / 214
        f.rect(x, 250 - h, 50, h, ORANGE if k in (0, 8) else BLUE, r=2); f.text(x + 25, 243 - h, str(n), 13, INK, 'middle'); f.text(x + 25, 269, str(k), 13, INK, 'middle')
    f.line((50, 250), (700, 250), '#999', 1)
    f.text(40, 293, 'Number of right angles; above each bar the number of ways. At 0 and at 8 an uncolourable', 13, INK)
    f.text(40, 311, 'ray-critical graph was found, so neither end can be excluded by the graph alone.', 13, INK)
    f.save()


ALL = [one_and_two, saddle, cap, whole, rings, stopped_too_early, by_a_maximum, two_reductions, small_only, loose_contacts]
