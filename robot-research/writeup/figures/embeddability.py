"""Figures for embeddability.md"""
from fig import *
from setting import gadget_xy, GT, GX
def building():
    f = Fig('building-coordinates', 860, 390, 'How coordinates are assigned')
    f.text(24, 34, 'From graph to equations: placing rays one by one', 16, bold=True)
    st = [({'p1', 'p2', 'p3'}, set(), '1. one base is the axes'), ({'q1', 'q2', 'q3'}, {'q1', 'q2'}, '2. q₁ ⟂ p₁ and q₂ ⟂ q₁: one parameter each'), ({'u', 'v'}, set(), '3. the rest are cross products')]
    lab = dict(p1='100', p2='010', p3='001', q1='0 1 s', q2='t', q3='q₁×q₂', u='p₂×q₂', v='p₃×q₃'); seen = set()
    for i, (new, par, cap) in enumerate(st):
        P = gadget_xy(150 + 280 * i, 195, .95); seen |= new
        for t in GT:
            on = set(t) <= seen; f.poly([P[x] for x in t], close=True, fill=BLUE2 if on else '#fafafa', stroke=BLUE if on else GRID, sw=2)
        for a, b in GX: f.line(P[a], P[b], stroke=AQUA if {a, b} <= seen else GRID, sw=2.2)
        for a, p in P.items():
            f.dot(p, 8 if a in seen else 5, (ORANGE if a in par else BLUE if a in new else INK) if a in seen else '#d0d4d8')
            if a in seen:
                dx, an = {'p': (-13, 'end'), 'q': (13, 'start')}.get(a[0], (14, 'start'))
                if a in ('p1', 'q1'): f.text(p[0], p[1] + (26 if a == 'p1' else -16), lab[a], 12, INK, 'middle')
                else: f.text(p[0] + dx, p[1] + 4, lab[a], 12, INK, an)
        f.text(150 + 280 * i, 344, cap, 12.5, SOFT, 'middle')
    f.key(24, 374, [('dot', ORANGE, 'a free parameter'), ('dot', BLUE, 'determined')], horizontal=True)
    f.text(300, 374, 'An edge that is not used in the construction becomes an equation.  Here there is none.', 12.5, SOFT); f.save()

def cosines():
    f = Fig('squared-cosines', 860, 330, 'The linear program in squared cosines')
    f.text(24, 34, 'The linear program: squared cosines add up to 1 over a base', 16, bold=True)
    s = Sphere(f, 165, 185, 115, (1, .7, .55)); s.base()
    A = [(1., 0, 0), (0, 1., 0), (0, 0, 1.)]; w = unit((-.45, .72, .53)); names = 'abc'
    for i, a in enumerate(A):
        f.line((s.cx, s.cy), s.xy(a), stroke=BLUE, sw=2.5); q = s.xy(a); f.dot(q, 6, INK); f.text(q[0] + (-14 if i == 0 else 12), q[1] + 4, names[i], 15, italic=True)
    f.line((s.cx, s.cy), s.xy(w), stroke=ORANGE, sw=3); q = s.xy(w); f.dot(q, 7, ORANGE); f.text(q[0] + 10, q[1] - 8, 'w', 15, italic=True, bold=True)
    x = 330
    for i, a in enumerate(A):
        v = w[i] ** 2; f.rect(x + 1, 96, 460 * v - 2, 28, (BLUE, '#519ced', BLUE3)[i], 4); f.text(x + 10, 115, '⟨w,%s⟩² = %.2f' % (names[i], v), 12.5, '#fff' if i < 2 else INK); x += 460 * v
    f.text(790, 142, 'total 1', 12.5, SOFT, 'end')
    f.lines(330, 172, ['For a base:  y_wa + y_wb + y_wc = 1.     For an orthogonal pair:  y_wa + y_wb ≤ 1.', '', 'One such line for every ray w and every base or pair, and only the', 'numbers y as unknowns: a linear program.  If it has no solution, the',
                       'graph has no drawing, and the dual solution is a short proof.', '', 'It refuted all candidates of orders 25 and 26.  It cannot help when the', 'bases are pairwise disjoint: then it always has a solution.'], size=12.5, dy=18); f.save()

def signs():
    f = Fig('sign-rule', 860, 330, 'The sign rule')
    f.text(24, 34, 'The sign rule: two corners fix the sign between p and q', 16, bold=True)
    P = dict(p=(120, 170), q=(330, 170), a=(80, 90), b=(80, 250), c=(370, 90), d=(370, 250))
    for x, y in (('p', 'a'), ('p', 'b'), ('q', 'c'), ('q', 'd')): f.line(P[x], P[y], stroke=AQUA, sw=3)
    for x, y in (('a', 'c'), ('b', 'd')): f.line(P[x], P[y], stroke=BLUE, sw=1.6, dash='6 4')
    for x, y in (('a', 'd'), ('b', 'c')): f.line(P[x], P[y], stroke=RED, sw=1.6, dash='6 4')
    f.line(P['p'], P['q'], stroke=ORANGE, sw=3)
    for k, p in P.items(): f.dot(p, 8, INK); f.text(p[0] + (-18 if k in 'pab' else 18), p[1] + 5, k, 15, INK, 'middle', italic=True)
    f.key(60, 300, [('line', AQUA, 'orthogonal'), ('dash', BLUE, 'same sign'), ('dash', RED, 'opposite sign')], horizontal=True)
    f.lines(450, 82, ['p is orthogonal to a and b, so p is parallel to a × b.', 'q is orthogonal to c and d, so q is parallel to c × d.'], size=13)
    f.text(450, 138, '⟨a×b, c×d⟩ = ⟨a,c⟩⟨b,d⟩ − ⟨a,d⟩⟨b,c⟩', 15, bold=True)
    f.lines(450, 172, ['If the blue product is positive and the red one is not,', 'the sign of the orange pair is known, up to the', 'orientation of (a, b, p) and (c, d, q).', '', 'Only signs are used, no lengths or angles.  A SAT solver', 'looks for consistent signs in the whole graph; when there', 'are none, the graph has no drawing.'], size=13, dy=19); f.save()

def power():
    f = Fig('sign-test-power', 860, 370, 'What the sign test refutes')
    f.text(24, 34, 'What the sign test refutes, at about 0.1 s per graph', 16, bold=True)
    L = [('library of Li and Ganesh', 986, 1038), ('candidates of order 25', 31, 31), ('candidates of order 26', 1067, 1067), ('candidates of order 27', 523, 524), ('symmetric, order 29', 575, 575),
         ('open symmetric, order 28', 4186, 4193), ('open symmetric, order 30', 2769, 2798), ('decided only by Singular', 63, 64)]
    for i, (t, a, b) in enumerate(L):
        y = 66 + 32 * i; f.text(240, y + 14, t, 12.5, INK, 'end'); f.rect(252, y, 420, 18, GRID, 4); hbar(f, 252, y, 420 * a / b, 18); f.text(684, y + 14, '%s of %s' % (format(a, ','), format(b, ',')), 12.5)
    f.text(240, 66 + 32 * 8 + 14, 'embeddable controls', 12.5, INK, 'end'); f.rect(252, 66 + 32 * 8, 420, 18, GRID, 4); f.text(684, 66 + 32 * 8 + 14, '0 of 1,259, as it should', 12.5); f.save()

def library():
    f = Fig('real-or-complex', 860, 210, 'Why the library graphs are unembeddable')
    f.text(24, 34, 'Most graphs of the library fail only over the real numbers', 16, bold=True)
    w = 812 / 1037; a = 978 * w; f.rect(24, 76, a - 2, 28, BLUE, 4); f.rect(24 + a, 76, 59 * w, 28, ORANGE, 4)
    f.text(36, 95, '978 have complex solutions but no real ones', 12.5, '#fff', bold=True); f.text(836, 122, '59 have none at all', 12.5, SOFT, 'end')
    f.lines(24, 150, ['Typical end of the algebra: x² + 2 = 0.  No real x, but x = i√2 is fine over the complex numbers.', 'So the ordering of the real numbers has to be used, which is what the sign test does.  (1038 graphs in all; one is in neither group.)'], size=12.5, fill=SOFT, dy=19); f.save()

def cut():
    f = Fig('cosine-cut', 860, 380, 'The cut of the linear program as a tangent')
    f.text(24, 34, 'The first cut: a curve replaced by its tangents', 16, bold=True)
    a = Axes(f, 60, 86, 420, 230, (0, 1), (.8, 2.2)); a.ygrid([1, 1.5, 2]); a.xticks([0, .25, .5, .75, 1]); a.bottom(); a.titles('y_ab, squared cosine between a and b', 'y_wa + y_wb')
    import random
    R = random.Random(1); ray = lambda: unit([R.gauss(0, 1) for _ in range(3)]); N = 0
    for _ in range(20000):
        u, v, w = ray(), ray(), ray(); y = dot(u, v) ** 2; z = dot(w, u) ** 2 + dot(w, v) ** 2; assert z <= 1 + math.sqrt(y) + 1e-12
        if z > .8 and N < 500: f.dot(a.p(y, z), 1.8, '#9aa2aa', 'none', 0); N += 1
    C = [(t * t, 1 + t) for t in (i / 100 for i in range(101))]
    for s in (.2, .5, 1):
        g = lambda y: 1 + s / 2 + y / (2 * s); assert all(g(y) >= z - 1e-12 for y, z in C) and abs(g(s * s) - 1 - s) < 1e-12
        a.plot([(0, g(0)), (min(1, (2.2 - 1 - s / 2) * 2 * s), min(2.2, g(1)))], ORANGE, 1.8); f.dot(a.p(s * s, 1 + s), 4.5, ORANGE)
        x, y = {.2: (.29, 2.07), .5: (.80, 2.12), 1: (.10, 1.60)}[s]; f.text(a.X(x), a.Y(y), 's = %g' % s, 12.5, INK, 'middle')
    a.plot(C, BLUE, 3)
    f.key(520, 104, [('line', BLUE, 'the true maximum, 1 + |cos(a, b)|'), ('line', ORANGE, 'cuts, one for every s'), ('dot', '#9aa2aa', '500 random triples a, b, w')], size=12.5, gap=24)
    f.lines(520, 196, ['How near can w be to both a and b?  At most', 'y_wa + y_wb = 1 + √y_ab, reached half way', 'between them.  The square root is not linear,', 'but its tangents are, and they lie above it.', '',
                       'At y_ab = 0 (a ⟂ b) the maximum is 1, the', 'condition for an edge; at y_ab = 1 it is 2.'], size=12.5); f.save()

BOWTIES = '0-1 0-2 1-2 0-3 0-4 3-4 1-5 2-6 5-7 6-7 4-8 5-8 7-8 3-9 6-9 7-9'     # lines 1 and 2 of
COPLANAR = '0-1 0-2 0-3 2-3 3-4 5-4 2-6 5-6 5-7 6-7 1-8 7-8 1-9 4-9 8-9'        # experiments/sign-patterns/top10.txt
def pattern(k, text):
    L = open(os.path.join(HERE, '../../experiments/sign-patterns/top10.txt')).read().split('\n')
    assert L[k].split()[2:] == text.split(); return split(10, sorted(tuple(sorted(map(int, e.split('-')))) for e in text.split()))
def bowties():
    T, X = pattern(0, BOWTIES); assert len(T) == 4 and len(X) == 4
    f = Fig('joined-bow-ties', 860, 400, 'Two pairs of bases that cannot be fully joined')
    f.text(24, 34, 'Two bases at v and two at w cannot all be joined', 16, bold=True)
    # columns are chosen so that the four further pairs run along the top and the bottom
    y = 180; P = {0: (110, y), 7: (260, y), 2: (150, 100), 1: (62, 84), 6: (220, 100), 5: (308, 84), 3: (150, 260), 4: (62, 276), 9: (220, 260), 8: (308, 276)}
    for a, b in X:
        if a in (2, 3): f.line(P[a], P[b], stroke=AQUA, sw=2.6)
    for a, b, h in ((1, 5, 62), (4, 8, 298)): assert (a, b) in X; f.path('M%.1f %.1fQ185 %d %.1f %.1f' % (P[a] + (2 * h - P[a][1],) + P[b]), stroke=AQUA, sw=2.6)
    for t in T: f.poly([P[v] for v in t], close=True, fill=BLUE2, stroke=BLUE, sw=2)
    for v, p in P.items(): f.dot(p, 8 if v in (0, 7) else 6.5, ORANGE if v == 7 else INK)
    f.text(94, y + 5, 'v', 15, INK, 'end', bold=True, italic=True); f.text(277, y + 5, 'w', 15, bold=True, italic=True)
    for v, t, dx, dy in ((1, 'a', -14, 2), (2, "a'", 2, 26), (4, 'b', -14, 8), (3, "b'", 2, -14)): f.text(P[v][0] + dx, P[v][1] + dy, t, 14, INK, 'middle', italic=True)
    f.text(185, 346, '10 rays, 16 pairs: the commonest sign pattern', 12.5, SOFT, 'middle')
    # the plane orthogonal to v: a, a', b, b' and the projection of w
    c = (475, 190); r = 78; al = math.radians(35); ph = math.radians(62); q = lambda t, l=1: (c[0] + r * l * math.cos(t), c[1] - r * l * math.sin(t))
    import random
    R = random.Random(1)
    for _ in range(200):                             # the identity behind the proof, for any w and angle
        A, F, h = R.uniform(0, pi), R.uniform(0, 2 * pi), R.uniform(0, 1.5)
        w = (h * math.cos(F), h * math.sin(F)); e = lambda t: (math.cos(t), math.sin(t)); D = lambda s, t: s[0] * t[0] + s[1] * t[1]
        a, a2, b2, b = e(0), e(pi / 2), e(A), e(A + pi / 2)
        assert abs(D(a, b) + math.sin(A)) < 1e-12 and abs(D(a2, b2) - math.sin(A)) < 1e-12
        assert abs(D(w, a2) * D(w, b2) - D(w, a) * D(w, b) - h * h * math.sin(A)) < 1e-12
    f.dot(c, r, '#fafafa', AXIS, 1.4); f.dot(c, r * math.sqrt(2), 'none', RED, 1.8)
    for t, l, col in ((0, 'a', BLUE), (pi / 2, "a'", BLUE), (al + pi / 2, 'b', BLUE3), (al, "b'", BLUE3)):
        f.line(c, q(t), stroke=col, sw=2.4); p = q(t); f.dot(p, 5.5, INK); p = q(t, 1.2); f.text(p[0], p[1] + 5, l, 14, INK, 'middle', italic=True)
    f.dot(c, 7, INK); f.text(c[0] - 12, c[1] + 16, 'v', 14, bold=True, italic=True)
    p = q(ph, math.sqrt(2)); f.dot(p, 7, ORANGE); f.text(p[0] + 11, p[1] - 5, 'w', 15, bold=True, italic=True)
    f.text(475, 346, 'seen along v; the disc is the unit sphere', 12.5, SOFT, 'middle')
    f.lines(625, 98, ['The four rays at w are the', "cross products of w with a, a',", "b, b'.  Two of them must be", 'orthogonal, and so must the', 'other two:', '', '⟨a, b⟩ = ⟨w, a⟩⟨w, b⟩', "⟨a', b'⟩ = ⟨w, a'⟩⟨w, b'⟩", '', 'Subtract: seen along v, w', 'has squared length 2.', 'A unit vector cannot.'], size=12.5, dy=18); f.save()

def coplanar():
    T, X = pattern(1, COPLANAR); assert len(T) == 3 and [e for e in X if 4 in e] == [(3, 4), (4, 5), (4, 9)]
    f = Fig('three-joined-bases', 860, 400, 'Three pairwise joined bases: the rays left over are not coplanar')
    f.text(24, 34, 'Three pairwise joined bases: the three rays left over have no common normal', 16, bold=True)
    c = (170, 205); at = lambda t, r: (c[0] + r * math.sin(math.radians(t)), c[1] - r * math.cos(math.radians(t)))
    P = {4: c}
    for k, (t, (l, m, n)) in enumerate(zip((0, 120, 240), ((3, 2, 0), (5, 7, 6), (9, 1, 8)))): P[l] = at(t, 52); P[m] = at(t + 22, 122); P[n] = at(t - 22, 122)
    for a, b in X: f.line(P[a], P[b], stroke=ORANGE if 4 in (a, b) else AQUA, sw=2.6)
    assert sum(4 not in e for e in X) == 3
    for t in T: f.poly([P[v] for v in t], close=True, fill=BLUE2, stroke=BLUE, sw=2)
    for v, p in P.items(): f.dot(p, 8 if v == 4 else 6.5, ORANGE if v == 4 else INK)
    f.text(c[0] + 14, c[1] + 4, 'n', 15, bold=True, italic=True)
    for v, t, dx, dy in ((3, 'a', 15, 4), (5, 'b', 4, 21), (9, 'c', -4, 21)): f.text(P[v][0] + dx, P[v][1] + dy, t, 14, INK, 'middle', italic=True)
    f.text(170, 362, '10 rays, 15 pairs: the second pattern', 12.5, SOFT, 'middle')
    import random
    R = random.Random(2)
    for _ in range(200):                             # the three relations between the turning angles
        z = lambda t: (math.cos(t), math.sin(t), 0); p = lambda t: (-math.sin(t), math.cos(t), 0); N = (0, 0, 1)
        s, t = R.uniform(0, 2 * pi), R.uniform(0, 2 * pi); x, y = R.uniform(0, 2 * pi), R.uniform(0, 2 * pi)
        fst = lambda t, x: tuple(math.cos(x) * i + math.sin(x) * j for i, j in zip(N, p(t))); snd = lambda t, x: tuple(-math.sin(x) * i + math.cos(x) * j for i, j in zip(N, p(t)))
        C = math.cos(s - t); assert abs(dot(z(t), fst(t, x))) + abs(dot(z(t), snd(t, x))) + abs(dot(fst(t, x), snd(t, x))) < 1e-12
        assert abs(dot(snd(s, x), fst(t, y)) - (math.cos(x) * math.sin(y) * C - math.sin(x) * math.cos(y))) < 1e-12
        assert abs(dot(fst(s, x), fst(t, y)) - (math.cos(x) * math.cos(y) + math.sin(x) * math.sin(y) * C)) < 1e-12
        assert abs(dot(snd(s, x), snd(t, y)) - (math.sin(x) * math.sin(y) + math.cos(x) * math.cos(y) * C)) < 1e-12
    s = Sphere(f, 460, 205, 118, (1, .25, .5)); s.base(); s.circle((0, 0, 1), pi / 2, stroke=AXIS, sw=1.4); s.circle((0, 0, 1), pi / 2, back=True, stroke=AXIS, sw=1, dash='3 4')
    for t, x, l in ((-38, 50, 'a'), (18, 28, 'b'), (62, 65, 'c')):
        t, x = math.radians(t), math.radians(x); a = (math.cos(t), math.sin(t), 0); b = (-math.sin(t), math.cos(t), 0)
        for k in range(4):
            g = x + k * pi / 2; v = tuple(math.cos(g) * i + math.sin(g) * j for i, j in zip((0, 0, 1), b)); e = unit(tuple(p + .42 * q for p, q in zip(a, v)))
            s.arc(a, e, stroke=BLUE if k % 2 else BLUE3, sw=2.6)
        q = s.xy(a); f.dot(q, 6.5, INK); f.text(q[0] + 13, q[1] + 19, l, 15, INK, 'middle', italic=True)
    q = s.xy((0, 0, 1)); f.dot(q, 7.5, ORANGE); f.text(q[0] + 13, q[1] - 5, 'n', 15, bold=True, italic=True)
    f.text(460, 362, 'each base can only turn about its ray', 12.5, SOFT, 'middle')
    f.lines(612, 94, ['With α, β, γ the turning angles,', 'the three joins say', '', 'tan α = tan β cos(a, b)', 'tan α tan γ cos(a, c) = −1', 'tan β tan γ = −cos(b, c)', '', 'and together', '', 'cos(a, b) cos(b, c) cos(a, c) = 1.', '', 'Then a, b and c are one ray.'], size=12.5, dy=18); f.save()
def pentagram():
    f = Fig('pentagram', 860, 440, "Gauss's pentagramma mirificum")
    f.text(24, 34, "Gauss's pentagram: five rays, each orthogonal to the next", 16, bold=True)
    th = math.atan(math.sqrt(-1 / math.cos(math.radians(144)))); X = [(math.sin(th) * math.cos(math.radians(90 + 144 * i)), math.sin(th) * math.sin(math.radians(90 + 144 * i)), math.cos(th)) for i in range(5)]
    assert all(abs(dot(X[i], X[(i + 1) % 5])) < 1e-12 for i in range(5))
    S = Sphere(f, 230, 246, 168, (.12, -.2, 1), (0, 1, 0)); S.base()
    up = lambda v: v if v[2] > 0 else tuple(-x for x in v); tip = [up(unit(cross(X[i], X[(i + 1) % 5]))) for i in range(5)]     # tip i: where the circles of X[i] and X[i+1] cross
    for i in range(5): S.circle(X[i], pi / 2, stroke=GRID, sw=1.2)
    side = lambda a, b, w: [S.xy(tuple((math.sin((1 - t / 30) * w) * x + math.sin(t / 30 * w) * y) / math.sin(w) for x, y in zip(a, b))) for t in range(30)]
    f.poly([q for i in range(5) for q in side(X[2 * i % 5], X[(2 * i + 2) % 5], math.acos(dot(X[0], X[2])))], close=True, fill=BLUE2, stroke='none')
    for i in range(5): assert abs(dot(tip[i - 1], X[i])) < 1e-12 and abs(dot(tip[i], X[i])) < 1e-12; S.arc(tip[i - 1], tip[i], stroke=BLUE, sw=3)
    for i in range(5):                                             # right angles at the tips
        t = tip[i]; a, b = [unit(tuple(p - dot(o, t) * q for p, q in zip(o, t))) for o in (tip[i - 1], tip[(i + 1) % 5])]; assert abs(dot(a, b)) < 1e-9
        g = lambda u, v: S.xy(unit(tuple(p + .11 * (u * q + v * r) for p, q, r in zip(t, a, b)))); f.poly([g(1, 0), g(1, 1), g(0, 1)], stroke=INK, sw=1.5)
    S.arc(X[0], X[1], stroke=ORANGE, sw=2.4, dash='6 4')
    for i in range(5):
        x, y = S.xy(X[i]); cx, cy = S.xy((0, 0, 1)); f.dot((x, y), 8, ORANGE if i < 2 else INK); k = 27 / math.hypot(x - cx, y - cy); f.text(x + k * (x - cx), y + k * (y - cy) + 5, 'abcde'[i], 16, INK, 'middle', bold=True, italic=True)
    f.lines(450, 92, ['The corners of the shaded pentagon are the rays.', 'a is orthogonal to b, b to c, c to d, d to e, e to a', '(dashed: a and b are 90 degrees apart).'], size=13, dy=20)
    f.lines(450, 176, ['Extend its sides, and a star appears.  All five', 'tips are right angles: each side lies on the circle', 'of directions orthogonal to one of the rays.'], size=13, dy=20)
    f.lines(450, 260, ['For four rays in a row, such as a, b, c, d:'], size=13); f.text(450, 296, 'cos²(a, d) = sin²(a, c) × sin²(b, d)', 18, bold=True)
    f.lines(450, 330, ['Going round the star this holds five times.', 'Only products, and only numbers between 0 and 1.'], size=13, dy=20)
    for i in range(5):
        a, b, c, d = (X[(i + j) % 5] for j in range(4)); assert abs(dot(a, d) ** 2 - (1 - dot(a, c) ** 2) * (1 - dot(b, d) ** 2)) < 1e-12
    f.save()

def fourchain():
    f = Fig('four-in-a-row', 860, 400, 'Why the relation holds for four rays in a row')
    f.text(24, 34, 'Four rays in a row: p, q, r, t', 16, bold=True)
    A, B = math.radians(38), math.radians(47); q, r, z = (1, 0, 0), (0, 1, 0), (0, 0, 1); p = (0, math.cos(A), math.sin(A)); t = (math.cos(B), 0, math.sin(B))
    assert abs(dot(p, q)) + abs(dot(r, t)) + abs(dot(q, r)) < 1e-12 and abs(dot(p, t) - math.sin(A) * math.sin(B)) < 1e-12
    S = Sphere(f, 215, 222, 158, (1, .9, .62)); S.base()
    for v in (q, r, z): S.circle(v, pi / 2, stroke=GRID, sw=1.4)
    for a, b in ((p, q), (q, r), (r, t)): S.arc(a, b, stroke=BLUE, sw=3)
    S.arc(p, r, stroke=AQUA, sw=3, dash='2 5'); S.arc(q, t, stroke=AQUA, sw=3, dash='2 5'); S.arc(p, t, stroke=ORANGE, sw=3, dash='7 4')
    for v, n, dx, dy in ((p, 'p', 16, -6), (q, 'q', -14, 20), (r, 'r', 16, 16), (t, 't', -15, -6)): x, y = S.xy(v); f.dot((x, y), 7.5, INK); f.text(x + dx, y + dy, n, 17, INK, 'middle', bold=True, italic=True)
    f.key(420, 78, [('line', BLUE, 'orthogonal, 90 degrees'), ('line', AQUA, 'the angles A (p to r) and B (q to t)'), ('line', ORANGE, 'the angle we want, p to t')])
    f.lines(420, 170, ['Let q and r point along the first two axes.', 'p is orthogonal to q:   p = (0, cos A, sin A)', 'r is orthogonal to t:   t = (cos B, 0, sin B)'], size=13.5, dy=24)
    f.text(420, 256, 'Their inner product has one term:', 13.5); f.text(420, 290, 'cos(p, t) = sin A × sin B', 19, bold=True)
    f.lines(420, 326, ['Every path of three edges in the graph gives', 'such an equation, without choosing coordinates.'], size=13.5, dy=22, fill=SOFT); f.save()

def sineproof():
    T = [(0, 3, 6), (4, 1, 8), (2, 5, 9)]; X = [(7, 0), (7, 4), (7, 2), (6, 1), (8, 5), (9, 3)]; E = [e for t in T for e in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2]))] + X; N = {v: {a + b - v for a, b in E if v in (a, b)} for v in range(10)}
    f = Fig('sine-proof', 860, 470, 'A proof by multiplying sines')
    f.text(24, 34, 'A graph that does not fit in space, proved by one multiplication', 16, bold=True)
    c = (212, 238); at = lambda t, r: (c[0] + r * math.sin(math.radians(t)), c[1] - r * math.cos(math.radians(t))); P = {7: c}
    for k, (l, m, n) in enumerate(T): P[l] = at(120 * k, 66); P[m] = at(120 * k - 27, 150); P[n] = at(120 * k + 27, 150)
    D = [((0, 1), (3, 7)), ((4, 5), (1, 7)), ((2, 3), (5, 7))]                                                                    # y(u7) = s(l,u) y(w7)
    draw_graph(f, [P[v] for v in range(10)], T, X, r=8, sw=2.4)
    C = (ORANGE, '#7a4fd0', RED)
    for ((a, b), _), col in zip(D, C): f.line(P[a], P[b], stroke=col, sw=3, dash='3 5')
    for v, p in P.items(): f.dot(p, 12, INK); f.text(p[0], p[1] + 5, v, 13, '#fff', 'middle', bold=True)
    L = lambda a, b: 'cos²(%d,%d)' % (a, b); M = lambda a, b: 'sin²(%d,%d)' % (a, b)
    f.lines(440, 84, ['Two paths to 7 share an angle, so it cancels:'], size=13.5)
    for i, (((l, u), (w, _)), col) in enumerate(zip(D, C)):
        mid = [m for m in N[u] & N[w]]; assert len(mid) == 1 and mid[0] in N[l] and 7 in N[l]                                      # u - mid - l - 7 and w - mid - l - 7, w in the base of l
        assert w in N[l]; y = 122 + 34 * i
        f.text(440, y, L(u, 7), 16, bold=True); f.text(532, y, '=', 16); f.text(552, y, M(l, u), 16, col, bold=True); f.text(642, y, '×', 16); f.text(662, y, L(w, 7), 16, bold=True)
    f.lines(440, 246, ['Multiply the three lines.  Left and right have the same', 'three cosines, and what remains is'], size=13.5, dy=20)
    x = 440
    for (((l, u), _), col) in zip(D, C): f.text(x, 304, M(l, u), 18, col, bold=True); x += 98; f.text(x - 8, 304, '×' if col != C[-1] else '= 1', 18, bold=True); x += 12
    f.lines(440, 340, ['But each of them is less than 1, so this is impossible.', 'The graph has no realisation in space.'], size=13.5, dy=20)
    f.text(24, 448, 'Blue triangles: bases.  Green lines: other orthogonal pairs.  Dotted: the three angles that remain.', 12.5, SOFT); f.save()

ALL = [building, cosines, signs, power, library, cut, bowties, coplanar, pentagram, fourchain, sineproof]
