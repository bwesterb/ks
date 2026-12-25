"""Figures for bases.md"""
from fig import *
def q(t):
    c = math.sqrt(t)
    return 1 - 4*c/pi*math.acos(min(1, c/math.sqrt(1-c*c))) - 2/pi*math.atan(c*c/math.sqrt(max(1e-15, 1-2*c*c)))
def z(t): return 3 * math.sqrt(t) - 2 + 3 * q(t)
AX = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
LOOK = (1, .8, .72)

def zones():
    t = .44; r = math.acos(math.sqrt(t))
    f = Fig('threshold-rule', 860, 400, 'The threshold rule on the sphere')
    f.text(24, 34, 'The threshold rule: colour 1 what is close to a random direction u', 16, bold=True)
    s = Sphere(f, 180, 215, 140, LOOK); s.base()
    u = unit((.85, .28, .5))
    s.region(lambda p: dot(p, u) ** 2 - t, fill=ORANGE2); s.circle(u, r, stroke=ORANGE, sw=2)
    V = system('ck31')
    for v in V:
        if s.z(v) < 0: v = tuple(-x for x in v)
        v = unit(v); f.dot(s.xy(v), 5.5, ORANGE if dot(v, u) ** 2 > t else '#fff', INK, 1.2)
    p = s.xy(u); f.cross(p, 5, INK, 2); f.text(p[0] + 9, p[1] - 6, 'u', 15, bold=True, italic=True)
    f.text(180, 384, 'rays inside the cap around u can get 1', 12.5, SOFT, 'middle')
    s = Sphere(f, 520, 215, 140, LOOK); s.base()
    x = lambda p, i: p[i] ** 2
    for i in range(3): s.region(lambda p: x(p, i) - t, fill=BLUE2)
    s.region(lambda p: t - max(x(p, i) for i in range(3)), fill=RED2)
    for i in range(3): s.region(lambda p: min(x(p, i), x(p, (i + 1) % 3)) - t, fill=ORANGE)
    for a in AX:
        for v in (a, tuple(-y for y in a)): s.circle(v, r, stroke=BLUE, sw=1.4)
        f.dot(s.xy(a), 6, INK)
    f.text(520, 384, 'the same seen from one base: where can u be?', 12.5, SOFT, 'middle')
    f.key(684, 130, [('box', BLUE2, 'one ray exceeds t: good')], size=12)
    f.key(684, 160, [('box', RED2, 'no ray does: z(t)')], size=12); f.key(684, 190, [('box', ORANGE, 'two rays do: q(t)')], size=12)
    f.lines(684, 230, ['Drawn for t = 0.44, where', 'z = %.3f and q = %.3f.' % (z(t), q(t)), 'The proof uses t = 0.4856,', 'with z = 0.097, q = 0.002.'], size=12, fill=SOFT)
    f.save()

def clip(P, g):
    """part of the polygon P (points in barycentric coordinates) with g >= 0, g affine"""
    out = []
    for a, b in zip(P, P[1:] + P[:1]):
        u, v = g(a), g(b)
        if u >= 0: out.append(a)
        if (u >= 0) != (v >= 0): t = u / (u - v); out.append(tuple(x + t * (y - x) for x, y in zip(a, b)))
    return out
FULL = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
def bary(x, y, w): return lambda p: (x + w * (p[1] + p[2] / 2), y - w * .866 * p[2])
def tri_labels(f, to):
    for p, t, dx, dy, a in ((FULL[0], 'x₁ = 1', -4, 20, 'middle'), (FULL[1], 'x₂ = 1', 4, 20, 'middle'), (FULL[2], 'x₃ = 1', 0, -10, 'middle')):
        c = to(p); f.text(c[0] + dx, c[1] + dy, t, 12.5, SOFT, a)

def simplex():
    f = Fig('base-simplex', 860, 400, 'What the threshold does to one base')
    f.text(24, 34, 'One base as a triangle: x₁ + x₂ + x₃ = 1', 16, bold=True)
    f.text(24, 54, 'The squared cosines between u and the rays of a base always add up to 1 (Pythagoras).', 12.5, SOFT)
    for j, t in enumerate((.42, .4856)):
        to = bary(60 + 300 * j, 340, 240)
        dr = lambda P, **k: f.poly([to(p) for p in P], close=True, **k)
        dr(FULL, fill='#fff')
        for i in range(3): dr(clip(FULL, lambda p: p[i] - t), fill=BLUE2)
        P = FULL
        for i in range(3): P = clip(P, lambda p, i=i: t - p[i])
        dr(P, fill=RED2, stroke=RED, sw=1.2)
        for i in range(3):
            k = (i + 1) % 3; dr(clip(clip(FULL, lambda p: p[i] - t), lambda p: p[k] - t), fill=ORANGE)
        dr(FULL, stroke=BLUE, sw=2); tri_labels(f, to)
        f.text(60 + 300 * j + 120, 384, 't = %g' % t, 13, INK, 'middle', bold=True)
    f.key(640, 130, [('box', BLUE2, 'exactly one xᵢ > t: a 1')], size=12)
    f.key(640, 158, [('box', RED2, 'all xᵢ ≤ t: no 1, prob. z(t)')], size=12); f.key(640, 186, [('box', ORANGE, 'two xᵢ > t, prob. q(t) each')], size=12)
    f.lines(640, 226, ['A larger t shrinks the orange', 'corners and grows the red', 'middle.  The proof balances', 'the two.', '', 'Areas here are not', 'probabilities: u is uniform', 'on the sphere, not here.'], size=12, fill=SOFT); f.save()

def failures():
    f = Fig('rule-failures', 860, 340, 'The three ways the threshold rule fails')
    f.text(24, 34, 'The three ways the threshold rule fails', 16, bold=True)
    def node(p, r, big, lab=None, dx=0, dy=0):
        f.dot(p, r, ORANGE if big else '#fff', INK, 1.4)
        if lab: f.text(p[0] + dx, p[1] + dy, lab, 13, INK, 'middle', italic=True)
    x = 145
    P = [(x, 100), (x - 55, 195), (x + 55, 195)]; f.poly(P, close=True, fill=BLUE2, stroke=BLUE, sw=2)
    for p in P: node(p, 9, False)
    f.text(x, 170, 'all ≤ t', 12.5, SOFT, 'middle')
    x = 430
    w = (x, 150); A = [w, (x - 95, 105), (x - 95, 195)]; B = [w, (x + 95, 105), (x + 95, 195)]
    for T in (A, B): f.poly(T, close=True, fill=BLUE2, stroke=BLUE, sw=2)
    node(w, 11, True, 'w', 0, -18); node(A[1], 7, False); node(A[2], 7, False); node(B[2], 7, False); node(B[1], 14, True, "w'", 0, -20)
    x = 715
    a, c = (x - 50, 150), (x + 50, 150); f.line(a, c, stroke=AQUA, sw=3); node(a, 12, True, 'a', 0, -20); node(c, 12, True, 'c', 0, -20)
    for (x, h, L, ct) in ((145, '(a) nothing is near u', ['probability z', 'one term per base'], 'T · z'),
                      (430, '(a) beaten in another base', ["w leads the left base, but w' has", 'more in the right one: probability q/2'], 'S₂ · q'),
                      (715, '(b) an orthogonal pair both 1', ['probability q', 'one term per pair in no base'], "E' · q")):
        f.text(x, 240, h, 13, INK, 'middle', bold=True); f.lines(x, 260, L, size=12.5, fill=SOFT, anchor='middle')
        f.text(x, 312, ct, 16, BLUE, 'middle', bold=True)
    f.text(287, 312, '+', 16, INK, 'middle'); f.text(572, 312, '+', 16, INK, 'middle'); f.text(800, 312, '≥ 1', 16, INK, 'middle', bold=True); f.save()

def pairs():
    f = Fig('pairs-of-bases', 860, 300, 'How two bases can be related')
    f.text(24, 34, 'Two bases share a ray, or are joined by one pair, or are unrelated', 16, bold=True)
    def tri(P): f.poly(P, close=True, fill=BLUE2, stroke=BLUE, sw=2)
    def dots(P):
        for p in P: f.dot(p, 6, INK)
    y = 90
    A = [(30, y), (30, y + 90), (100, y + 45)]; B = [(100, y + 45), (170, y), (170, y + 90)]
    tri(A); tri(B); dots(A + B)
    def two(x, js, col):
        A = [(x, y), (x, y + 90), (x + 50, y + 45)]; B = [(x + 145, y), (x + 145, y + 90), (x + 95, y + 45)]; tri(A); tri(B)
        for a, b in js: f.line(A[a], B[b], stroke=col, sw=2.8)
        dots(A + B)
    two(235, [(2, 2)], AQUA); two(445, [], AQUA); two(665, [(0, 0), (1, 1)], RED)
    for x, h, L in ((100, 'share a ray', ['at most one ray:', 'two rays fix the third']), (307, 'joined', ['disjoint, and one', 'orthogonal pair between them']),
                    (517, 'unrelated', ['disjoint, no', 'orthogonal pair']), (737, 'impossible', ['two pairs between them', 'would make two rays equal'])):
        f.text(x, 222, h, 13, INK, 'middle', bold=True); f.lines(x, 242, L, size=12.5, fill=SOFT, anchor='middle')
    f.cross((737, 135), 9); f.line((620, 74), (620, 262), stroke=GRID)
    f.text(24, 288, "So E' is at most the number of pairs of bases that do not meet.", 12.5); f.save()

def nine():
    f = Fig('nine-bases', 860, 400, 'Nine bases are too few')
    f.text(24, 34, 'Nine bases are too few: the failures cannot fill the sphere', 16, bold=True)
    f.text(24, 54, "Upper bound for the total probability of failure, with the largest possible E' + S₂.", 12.5, SOFT)
    a = Axes(f, 70, 92, 560, 248, (.44, .5), (.6, 1.6)); a.ygrid([.6, .8, 1, 1.2, 1.4, 1.6]); a.xticks([.44, .45, .46, .47, .48, .49, .5]); a.bottom(); a.titles('threshold t', '')
    a.ref(1, ''); f.text(78, a.Y(.87), 'a system needs ≥ 1', 12, SOFT)
    for T, col in ((10, AQUA), (9, BLUE), (8, BLUE3)):
        K = T * (T - 1) // 2 + 3 * T // 2; g = lambda t: T * z(t) + K * q(t)
        P = [(t / 1e5, g(t / 1e5)) for t in range(44000, 49999, 40)] + [(.499999, g(.499999))]; a.plot([p for p in P if p[1] <= 1.6], col, 2.2)
        e = a.p(.5, g(.499999)); m = (.4856, g(.4856))
        f.text(e[0] + 10, e[1] + 4, 'T = %d,  E\' + S₂ ≤ %d' % (T, K), 12.5); f.dot(a.p(*m), 4.5, col)
        if T == 9: f.text(a.X(m[0]) + 8, a.Y(m[1]) + 22, '%.3f' % m[1], 12.5, INK, 'middle', bold=True); assert abs(m[1] - .97354) < 1e-4
    f.text(500, 392, 'dots: the threshold used in the proof, t = 0.4856', 12.5, SOFT); f.save()

def demand():
    f = Fig('pairs-needed', 860, 390, "How large E' + S2 has to be")
    f.text(24, 34, "Fewer bases need more relations between them", 16, bold=True)
    f.text(24, 54, "E' + S₂ for T bases: at least what the inequality asks, at most what fits.", 12.5, SOFT)
    need = {10: 39, 11: 31, 12: 27, 13: 24, 14: 22, 15: 21, 16: 20, 17: 19}
    a = Axes(f, 60, 86, 520, 246, (9.4, 17.6), (0, 80)); a.ygrid([0, 20, 40, 60, 80]); a.xticks(range(10, 18)); a.bottom(); a.titles('number of bases T', "")
    for T, k in need.items():
        x = a.X(T); top = T * (T - 1) // 2 + 3 * T // 2
        f.rect(x - 11, a.Y(min(80, top)), 22, a.Y(k) - a.Y(min(80, top)), BLUE2, 0)
        f.line((x - 14, a.Y(k)), (x + 14, a.Y(k)), stroke=BLUE, sw=3); f.text(x, a.Y(k) + 17, k, 12, INK, 'middle')
        if top <= 80: f.text(x, a.Y(top) - 6, top, 12, SOFT, 'middle')
    for name, lab in (('peres33', 'Peres'), ('ck31', 'Conway-Kochen')):
        V = system(name); E = graph(V); T, X = split(len(V), E); kv = [sum(v in t for t in T) for v in range(len(V))]
        s = len(X) + sum(k for k in kv if k > 1); print(lab, len(T), "E'", len(X), 'S2', s - len(X))
        f.dot(a.p(len(T), s), 6, ORANGE); f.text(a.X(len(T)) - 12, a.Y(s) + 4, '%d' % s, 12, INK, 'end')
    f.key(620, 130, [('line', BLUE, 'at least (the inequality)'), ('box', BLUE2, 'room up to C(T,2) + 3T/2'), ('dot', ORANGE, 'Peres (16), Conway-Kochen (17)')], gap=28, size=12)
    f.lines(620, 240, ['Ten bases have room for 60', 'and need 39: the search adds', 'this as a constraint.  From 12', 'bases on it hardly binds.', '', 'Bars are cut off at 80.'], size=12, fill=SOFT); f.save()

def sharper():
    f = Fig('sharper-rule', 860, 390, 'The sharper rule')
    f.text(24, 34, 'The sharper rule: also accept a winner when the smallest value is tiny', 16, bold=True)
    t1, t3 = .483, .128
    for j in range(2):
        to = bary(70 + 310 * j, 330, 240); dr = lambda P, **k: f.poly([to(p) for p in P], close=True, **k)
        dr(FULL, fill=BLUE2)
        P = FULL
        for i in range(3): P = clip(P, lambda p, i=i: (t1 if j else .4856) - p[i])
        if j:
            for i in range(3): P = clip(P, lambda p, i=i: p[i] - t3)
        dr(P, fill=RED2, stroke=RED, sw=1.2)
        if not j:
            for i in range(3): k = (i + 1) % 3; dr(clip(clip(FULL, lambda p: p[i] - .4856), lambda p: p[k] - .4856), fill=ORANGE)
        else:
            for a in range(3): 
                m = [0.0] * 3; m[a] = m[(a + 1) % 3] = .5; f.line(to((1/3, 1/3, 1/3)), to(m), stroke=BLUE, sw=1, dash='3 4')
        dr(FULL, stroke=BLUE, sw=2); tri_labels(f, to)
        f.text(190 + 310 * j, 374, ('one threshold: x₁ > 0.4856', 'offer the largest if > 0.483 or smallest < 0.128')[j], 12.5, INK, 'middle')
    f.key(652, 130, [('box', BLUE2, 'a ray is offered')], size=12); f.key(652, 158, [('box', RED2, 'nothing is offered')], size=12); f.key(652, 186, [('box', ORANGE, 'two rays exceed t')], size=12)
    f.lines(652, 226, ['The new rule cuts the three', 'tips off the red region, from', '0.097 to 0.078, and a base', 'never offers two rays.', 'That is enough to exclude', 'ten bases, with a search', 'for the last cases.'], size=12, fill=SOFT); f.save()

def clique():
    f = Fig('ten-bases', 860, 400, 'The last case of ten bases')
    f.text(24, 34, 'The last case: ten disjoint bases on 30 rays', 16, bold=True)
    def ring(cx, miss, keep=None):
        P = [(cx + 125 * math.sin(2*pi*i/10), 205 - 125 * math.cos(2*pi*i/10)) for i in range(10)]
        for j in range(10):
            for i in range(j):
                if (i, j) in miss: f.line(P[i], P[j], stroke=RED, sw=1.6, dash='5 4')
                else:
                    on = keep and i in keep and j in keep
                    f.line(P[i], P[j], stroke=(ORANGE if on else ('#d9ede8' if keep else AQUA)), sw=1.8 if on else 1)
        for i, (x, y) in enumerate(P):
            on = not keep or i in keep
            f.poly([(x, y - 13), (x - 12, y + 8), (x + 12, y + 8)], close=True, fill=BLUE if on else BLUE2, stroke='#fff', sw=1.5)
    M = {(0, 4), (2, 7)}; ring(180, M); ring(490, M, {1, 3, 5, 6, 8, 9, 4})
    f.text(180, 374, "at least 43 of the 45 pairs of bases are joined", 12.5, SOFT, 'middle')
    f.text(490, 374, 'so some seven are pairwise joined', 12.5, SOFT, 'middle'); f.arrow((318, 205), (352, 205))
    f.lines(650, 130, ['Each triangle stands for a base,', 'each line for an orthogonal', 'pair between two bases.', '', 'With no eleventh base around,', 'seven pairwise joined bases can', 'be laid out in 45,818 ways.', 'None exists on the sphere, so', 'eleven bases are needed.'], size=12.5); f.save()

def peres13():
    """13 of the 16 bases of Peres that cover at threshold 1/2"""
    from itertools import combinations
    V = [unit(v) for v in system('peres33')]; B = [[V[i] for i in t] for t in triangles(33, graph(V))]
    N = 6000; M = []
    for i in range(N):
        zz = (i + .5) / N; r = math.sqrt(1 - zz * zz); a = i * pi * (3 - math.sqrt(5)); u = (r * math.cos(a), r * math.sin(a), zz)
        M.append(sum(1 << k for k, b in enumerate(B) if max(dot(u, v) ** 2 for v in b) <= .5 + 1e-4))
    M = set(M)
    for d in combinations(range(16), 3):
        keep = 0xffff & ~sum(1 << k for k in d)
        if all(m & keep for m in M): return [b for k, b in enumerate(B) if k not in d]
def covers():
    f = Fig('covering', 860, 420, 'Covering the sphere with failure regions')
    f.text(24, 34, 'At t = 1/2 the failure regions of the bases must cover the whole sphere', 16, bold=True)
    s = Sphere(f, 110, 180, 78, LOOK); s.base(); s.region(lambda p: .5 - max(x * x for x in p), step=1.2, fill=BLUE3, stroke=BLUE, sw=1.2)
    for a in AX: f.dot(s.xy(a), 4.5, INK)
    f.text(110, 286, 'one base fails here', 12.5, INK, 'middle', bold=True); f.text(110, 304, '12% of all directions', 12.5, SOFT, 'middle')
    C = [(T, DATA['covers'][str(T)], l) for T, l in ((10, '8.0% left'), (11, '3.7% left'), (12, '2.8% left'))] + [(13, peres13(), 'nothing left')]
    for i, (T, B, l) in enumerate(C):
        s = Sphere(f, 290 + 155 * i, 180, 70, (.3, .25, 1), up=(0, 1, 0)); s.base()
        for b in B: s.region(lambda p: .5 - max(dot(p, v) ** 2 for v in b), step=1.4, fill=BLUE3, op=.55)
        s.region(lambda p: min(max(dot(p, v) ** 2 for v in b) for b in B) - .5, step=1.0, fill=ORANGE)
        f.dot((s.cx, s.cy), 70, 'none', AXIS, 1.2)
        f.text(s.cx, 286, '%d bases' % T, 12.5, INK, 'middle', bold=True); f.text(s.cx, 304, l, 12.5, SOFT, 'middle')
    f.key(24, 340, [('box', BLUE3, 'some base fails'), ('box', ORANGE, 'no base fails: the rule gives a valid colouring')], horizontal=True)
    f.lines(24, 370, ['10 to 12: the best covers an optimiser found.  13: bases of Peres.  Opposite directions behave the same, so a half sphere shows all.',
                      'A proof that 12 can never cover would give at least 13 bases; there is none yet.'], size=12.5, fill=SOFT, dy=19); f.save()

def greedy():
    f = Fig('greedy-failure', 860, 300, 'The only way the greedy rule fails')
    f.text(24, 34, 'The greedy rule: hand out 1s from the ray nearest to u outwards', 16, bold=True)
    c = (250, 165); P = [(250, 118), (212, 190), (288, 190)]; Q = [(250, 66), (140, 222), (360, 222)]
    f.poly(P, close=True, fill=RED2, stroke=RED, sw=2)
    for p, r, d in zip(P, Q, ((16, 4), (0, 0), (0, 0))): f.line(p, r, stroke=AQUA, sw=2.8)
    for p, t in zip(P, ('e₁', 'e₂', 'e₃')): f.dot(p, 9, '#fff', INK, 1.4)
    for p, t in zip(Q, ('w₁', 'w₂', 'w₃')): f.dot(p, 12, ORANGE, INK, 1.4); f.text(p[0] + 18, p[1] + 5, t, 14, italic=True)
    for p, t, d in zip(P, ('e₁', 'e₂', 'e₃'), ((14, 5), (-4, 24), (4, 24))): f.text(p[0] + d[0], p[1] + d[1], t, 14, italic=True)
    f.lines(450, 92, ['A ray gets 1 unless an orthogonal ray already has it.', '', 'It fails only for a base without a 1, and then each of its',
                      'three rays is blocked by a ray outside the base that is', 'nearer to u.  Three coincidences at once are rare: about', '10% for a base whose rays have three such neighbours each.', '',
                      'For ten disjoint bases these chances add up to at most', "0.998 when E' ≤ 44, so some direction gives a colouring."], size=12.5, dy=19); f.save()
ALL = [zones, simplex, failures, pairs, nine, demand, sharper, clique, greedy, covers]
