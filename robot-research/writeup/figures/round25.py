"""Figures for notebook/25: rules from few bases, turning the frame, pentagons, systems with every ray in at most two bases"""
from fig import *
from bases import AX, LOOK
import random
FB = os.path.join(HERE, '../../experiments/few-bases/')

def leaf_rule():
    f = Fig('leaf-rule', 900, 420, 'Two neighbours outside the base'); f.text(24, 34, 'With 11 bases, a ray in one base needs a neighbour on each side', 16, bold=True)
    look = (1.0, .62, .55); r = 145
    for k, cx in enumerate((190, 560)):
        s = Sphere(f, cx, 225, r, look); s.base()
        gap = lambda p: .5 - max(x * x for x in p)
        s.region(lambda p: min(gap(p), 6 * p[1] * p[2]), fill=BLUE2); s.region(lambda p: min(gap(p), -6 * p[1] * p[2]), fill='#fbd3bf' if k == 0 else BLUE2)
        s.circle((1, 0, 0), pi / 2, stroke=AXIS, sw=1.3)
        for v, t, dx, dy in zip(AX, 'abc', (-14, 16, 14), (18, 4, -4)):
            if s.z(v) < 0: v = tuple(-x for x in v)
            p = s.xy(v); f.dot(p, 6, INK); f.text(p[0] + dx, p[1] + dy, t, 15, INK, 'middle', bold=True)
        N = [((0, 1, 1), 'w', BLUE)] + ([((0, -1, 1), "w'", ORANGE)] if k else [])
        for v, t, c in N:
            v = unit(v); s.arc((1, 0, 0), v, stroke=c, sw=2.4); p = s.xy(v); f.dot(p, 6, c); f.text(p[0] + (14 if v[1] > 0 else -14), p[1] - 6, t, 15, c, 'middle', bold=True)
    f.text(190, 396, 'one neighbour w of a: the orange half stays open', 13, INK, 'middle'); f.text(560, 396, 'a neighbour on each side: both halves can be blocked', 13, INK, 'middle')
    f.lines(728, 150, ['Coloured: the gap of', 'the base a, b, c, where', 'none of its rays lies', 'within 45° of the', 'direction.', '', 'A neighbour of a can', 'only block the half on', 'its own side.'], size=13, fill=SOFT, dy=19)
    f.save()

def few_bases_rules():
    f = Fig('few-bases-rules', 860, 300, 'What the new rules gain on slow structures'); f.text(24, 34, 'What the rules of round 25 gain on the slow structures of order 28', 16, bold=True)
    f.text(24, 54, 'Factor in time against the program of the run; 1 is no gain.', 12.5, SOFT)
    L = [('11 bases', 'two neighbours outside the base', 7.9, ORANGE, 'not proved; 40 cases'), ('', 'greedy table, base by base', 1 / .448, BLUE, 'proved by hand and computer; 16 short cases'),
         ('12 bases', 'one such ray per base at most', 1 / .942, ORANGE, 'not proved; 16 short cases'), ('', 'greedy table, base by base', 1 / 1.05, BLUE, '20 cases, 17 cut off')]
    X = lambda v: 330 + 36 * v
    for i, (b, t, v, c, n) in enumerate(L):
        y = 86 + 44 * i + (14 if i > 1 else 0); f.text(24, y + 17, b, 13.5, bold=True); f.text(318, y + 17, t, 13, INK, 'end'); f.rect(X(0), y, X(v) - X(0), 25, c, 3)
        f.text(X(v) + 10, y + 17, '%.1f×' % v if v > 1.2 else 'none', 13.5, bold=True); f.text(X(v) + 56, y + 17, n, 12, SOFT)
    f.line((X(0), 76), (X(0), 280), stroke=AXIS); f.line((X(1), 76), (X(1), 280), stroke=SOFT, sw=1.4, dash='4 3'); f.save()

def turning():
    K = [unit(v) for v in system('ck31')]; n = len(K); T = triangles(n, graph(K, 1e-7)); rnd = random.Random(4)
    z = unit([rnd.gauss(0, 1) for _ in range(3)]); x = unit(cross(z, (.3, .5, .81))); y = cross(z, x)
    P = [tuple(dot(v, a) * (1 if dot(v, z) > 0 else -1) for a in (x, y, z)) for v in K]; az = [math.degrees(math.atan2(p[1], p[0])) % 360 for p in P]; col = [int(a // 90) for a in az]
    E = graph(K, 1e-7); assert all(col[i] != col[j] and 90 < abs(az[i] - az[j]) < 270 for i, j in E)
    C = [BLUE, ORANGE, AQUA, '#8f6bd8']; f = Fig('turning', 900, 440, 'Four colours that change when the frame turns'); f.text(24, 34, 'Conway-Kochen from above: four quarters, four colours', 16, bold=True)
    cx, cy, r = 210, 235, 150; f.dot((cx, cy), r, '#fafafa', AXIS, 1.2); q = lambda a, h=1: (cx + r * h * math.cos(math.radians(a)), cy - r * h * math.sin(math.radians(a)))
    for a in (0, 90, 180, 270): f.line((cx, cy), q(a, 1.08), stroke=SOFT, sw=1.5)
    b = max(T, key=lambda t: min(math.hypot(*P[v][:2]) for v in t)); f.poly([q(az[v], math.hypot(*P[v][:2])) for v in b], True, fill='none', stroke=INK, sw=2)
    for v in range(n): f.dot(q(az[v], math.hypot(*P[v][:2])), 6.5, C[col[v]])
    A = [(cx + (r + 20) * math.cos(math.radians(a)), cy - (r + 20) * math.sin(math.radians(a))) for a in range(20, 66, 3)]; f.poly(A[:-1], False, fill='none', stroke=INK, sw=2); f.arrow(A[-2], A[-1], stroke=INK, sw=2, head=9)
    f.text(cx, 424, 'each dot is a ray, the triangle is a base', 13, SOFT, 'middle')
    B = [[t for t in T if {col[v] for v in t} == set(range(4)) - {c}] for c in range(4)]; assert sum(map(len, B)) == len(T) == 17 and all(B)
    f.text(470, 84, 'Every base sits in the box of the colour it misses', 14, bold=True)
    for c in range(4):
        x0 = 470 + 102 * c; f.rect(x0, 104, 92, 180, '#fff', 8, C[c], 2.4)
        for i in range(len(B[c])): f.poly([(x0 + 24 + 44 * (i % 2) + 13 * math.cos(math.radians(a)), 262 - 34 * (i // 2) - 13 * math.sin(math.radians(a))) for a in (90, 210, 330)], True, fill=PALE, stroke=INK, sw=1.6)
        f.text(x0 + 46, 306, '%d bases' % len(B[c]) if len(B[c]) != 1 else '1 base', 13, INK, 'middle')
    f.lines(470, 340, ['Turn the frame: one ray at a time takes the next colour, and', 'its bases move to another box. An empty box would be a good', 'colouring, so in a Kochen-Specker system no box is ever empty.'], size=13, fill=SOFT, dy=19); f.save()

def pentagon_cone():
    a, b = math.radians(52), math.radians(47); c, s, c2, s2 = math.cos(a), math.sin(a), math.cos(b), math.sin(b)
    V = [(1, 0, 0), (0, 1, 0), (c, 0, s), None, (0, c2, s2)]; V[3] = cross(V[2], V[4]); g = {0: 1}
    for u, v in ((0, 2), (2, 4), (4, 1), (1, 3)): g[v] = g[u] * (1 if dot(V[u], V[v]) > 0 else -1)
    V = [unit(tuple(g[i] * x for x in V[i])) for i in range(5)]; assert all(abs(dot(V[i], V[(i + 1) % 5])) < 1e-9 and dot(V[i], V[(i + 2) % 5]) > 0 for i in range(5))
    f = Fig('pentagon-cone', 860, 400, 'The section of a ring of five'); f.text(24, 34, 'Five rays in a ring, each perpendicular to the next, span a section without a right angle', 16, bold=True)
    m = unit(tuple(sum(v[k] for v in V) for k in range(3))); S = Sphere(f, 200, 225, 150, m, up=(.1, .2, 1)); S.base(); S.region(lambda p: min(dot(p, v) for v in V), fill=BLUE2)
    for i in range(5): S.arc(V[i], V[(i + 2) % 5], stroke=BLUE, sw=2.4)
    for i in range(5): S.arc(V[i], V[(i + 1) % 5], stroke=ORANGE, sw=1.8, dash='5 4')
    for i, v in enumerate(V):
        p = S.xy(v); f.dot(p, 7, INK); d = math.hypot(p[0] - 200, p[1] - 225); f.text(200 + (p[0] - 200) * (1 + 20 / d), 230 + (p[1] - 225) * (1 + 20 / d), i + 1, 15, INK, 'middle', bold=True)
    f.key(420, 110, [('box', BLUE2, 'the section K'), ('dash', ORANGE, 'right angles: 1-2, 2-3, 3-4, 4-5, 5-1'), ('line', BLUE, 'sides of K; side 1-3 is perpendicular to ray 2')], gap=28, size=13.5)
    f.lines(420, 210, ['Apart from the five corners, no two rays in K are perpendicular.', 'So the rays in K can all get colour 1,', 'and in a Kochen-Specker system some base has no ray there.'], size=13.5, dy=22); f.save()

ALL = [leaf_rule, few_bases_rules, turning, pentagon_cone]
