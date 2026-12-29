"""Figures for notebook/29: linked gaps, the switch, and proof by counting"""
from fig import *

def _chain():
    """Conway-Kochen: a colouring wrong at one right angle only, and a direction whose chain has several steps"""
    import random
    V = [unit(v) for v in system('ck31')]; n = len(V); E = graph(V); A = [set() for _ in V]
    for a, b in E: A[a].add(b); A[b].add(a)
    T, X = split(n, E); rnd = random.Random(4); best = None
    def one(B, o):
        z = set().union(*(B[v] for v in o)); L = [t for t in T if not o & set(t)]
        if not L: return o
        t = min(L, key=lambda t: sum(v not in z for v in t))
        for v in t:
            if v not in z:
                r = one(B, o | {v})
                if r: return r
    for e in X:
        B = [set(a) for a in A]; B[e[0]].discard(e[1]); B[e[1]].discard(e[0]); c = one(B, frozenset(e))
        if not c: continue
        for _ in range(300):
            p = unit([rnd.gauss(0, 1) for _ in range(3)]); cap = {v for v in range(n) if dot(p, V[v]) ** 2 > .5}; D = set(c) ^ cap; prev = {v: None for v in e if v in D}; Q = list(prev)
            goal = lambda v: next((t for t in T if v in t and v in c and not set(t) & cap), None); hit = None
            for v in Q:
                if goal(v): hit = v; break
                for w in sorted(A[v] & D):
                    if w not in prev: prev[w] = v; Q.append(w)
            assert hit is not None                      # the theorem
            P = [hit]
            while prev[P[-1]] is not None: P.append(prev[P[-1]])
            m = min(abs(dot(p, V[v]) ** 2 - .5) for v in P)
            if 5 <= len(P) <= 7 and m > .04 and (best is None or m > best[0]): best = (m, V, e, p, cap, set(c), P[::-1], goal(hit))
    return best

def linked_gap():
    m, V, e, p, cap, c, P, t = _chain(); f = Fig('linked-gap', 900, 400, 'A chain from the one mistake to a gap'); f.text(24, 34, 'From the one wrong right angle to a base that has p in its gap', 16, bold=True)
    up = lambda v: v if dot(v, p) >= 0 else tuple(-x for x in v); s = Sphere(f, 220, 220, 160, p, (0, 0, 1) if abs(p[2]) < .9 else (1, 0, 0)); s.base()
    s.f.dot((s.cx, s.cy), s.r * math.sin(pi / 4), BLUE2, BLUE, 1.5)
    f.poly([s.xy(up(V[v])) for v in t], close=True, fill=GRID, stroke=SOFT, sw=1.2)
    for a, b in zip(P, P[1:]): f.line(s.xy(up(V[a])), s.xy(up(V[b])), ORANGE, 3)
    a, b = e; f.line(s.xy(up(V[a])), s.xy(up(V[b])), RED, 3, dash='6 5')
    for v in range(len(V)):
        q = s.xy(up(V[v])); big = v in P or v in e or v in t
        f.dot(q, 7 if big else 3.5, (ORANGE if v in c else INK) if big else AXIS)
    f.text(s.cx + 6, s.cy - 6, 'p', 15, bold=True); f.dot((s.cx, s.cy), 3, INK)
    f.key(430, 92, [('box', BLUE2, 'less than 45° from p'), ('dash', RED, 'the one right angle that goes wrong'), ('dot', ORANGE, 'coloured 1'), ('dot', INK, 'coloured 0'), ('line', ORANGE, 'the chain: right angles, 1 and 0 in turn'), ('box', GRID, 'the base where it ends: p is in its gap')])
    f.lines(430, 250, ['The 1s of the chain lie outside the circle,', 'the 0s inside it.  There is such a chain', 'for every direction p.'], size=13.5)
    f.text(430, 330, 'Conway-Kochen; seen from p.', 12.5, SOFT); f.save()

def switch():
    f = Fig('switch', 900, 330, 'A ray in four bases as a switch'); f.text(24, 34, 'A ray v in four bases (triangles): all four pairs do the same', 16, bold=True)
    S = [('v is 1', 'every pair 0 and 0', 1, (0, 0, 0, 0)), ('v is 0', 'every pair has one 1', 0, (1, 1, 1, 1)), ('without v', 'always mixed: no value for v fits', None, (1, 0, 0, 1))]
    for i, (h, sub, v, P) in enumerate(S):
        cx, cy = 150 + 295 * i, 185; f.text(cx, 72, h, 14, INK, 'middle', bold=True); f.text(cx, 312, sub, 13, RED if v is None else INK, 'middle')
        for k, on in enumerate(P):
            q = [(cx + 92 * math.cos(pi / 2 * k + pi / 4 + d), cy - 92 * math.sin(pi / 2 * k + pi / 4 + d)) for d in (-.36, .36)]
            f.poly([(cx, cy)] + q, close=True, fill=BLUE2 if v is not None else PALE, stroke=BLUE3 if v is not None else AXIS, sw=1.5)
            for j, w in enumerate(q): f.dot(w, 9, ORANGE if on and j == k % 2 else INK)
        f.dot((cx, cy), 12, ORANGE if v == 1 else INK if v == 0 else '#fff', INK if v is None else '#fff', 2)
        if v is None: f.text(cx, cy + 5, '?', 14, RED, 'middle', bold=True)
    f.save()

def counting():
    f = Fig('counting', 900, 330, 'Two blocks with an odd number of bases'); f.text(24, 34, 'Not colourable, by counting', 16, bold=True)
    for s in (-1, 1):
        cx = 450 + s * 235; f.rect(cx - 150, 70, 300, 150, PALE, 14); f.text(cx, 100, '45 bases', 15, INK, 'middle', bold=True)
        f.lines(cx, 128, ['67 rays, each in two of these bases', '1 end ray, in one of them'], size=13, anchor='middle')
        f.text(cx, 180, '45 is odd, so the end is 1', 13.5, ORANGE, 'middle', bold=True); f.line((cx - s * 150, 145), (450 + s * 45, 145), INK, 2); f.dot((450 + s * 45, 145), 10, ORANGE)
    f.line((415, 145), (485, 145), RED, 3, dash='6 5'); f.text(450, 120, '90°', 13, RED, 'middle', bold=True)
    f.lines(24, 258, ['Every base needs exactly one 1.  A ray in two bases serves two of them, so without the end ray', 'the number of bases served is even.  Both ends must be 1, but they are perpendicular.', '136 rays; every one is needed, and none has more than four right angles.'], size=13.5); f.save()

ALL = [linked_gap, switch, counting]
