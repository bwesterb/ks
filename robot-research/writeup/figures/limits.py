"""Figures for limits.md"""
from fig import *
B = 'S???C@_SCOC_A_EAAa@E?gF?EGpPDAQ__'
def ceilings():
    f = Fig('ceilings', 860, 350, 'What each kind of argument can reach')
    f.text(24, 34, 'How far arguments without enumeration can get', 16, bold=True)
    a = Axes(f, 250, 76, 480, 210, (0, 33), (0, 1)); a.xgrid([0, 10, 20, 30])
    L = [('random rotation and a rule', 16, 16, 'about 16 (10 bases)'), ('the graph only', 17, 20, '17 to 20'), ('algebra over every field', 20, 20, '20'), ('residues mod 32, rational only', 25, 26, '25 or 26'), ('exhaustive search', 28, 28, '28')]
    for i, (t, lo, hi, n) in enumerate(L):
        y = 90 + 40 * i; f.text(238, y + 14, t, 12.5, INK, 'end'); 
        if hi > lo: hbar(f, 250, y, a.X(hi) - 250, 20, BLUE2)
        hbar(f, 250, y, a.X(lo) - 250, 20, ORANGE if i == 4 else BLUE); f.text(a.X(hi) + 8, y + 14, n, 12.5) if i != 4 else f.text(a.X(lo) - 8, y + 14, n, 12.5, '#fff', 'end', bold=True)
    f.line((a.X(31), 76), (a.X(31), 286), stroke=SOFT, dash='6 4'); f.text(a.X(31) + 6, 278, 'smallest known: 31', 12, SOFT)
    f.text(250, 330, 'rays', 12.5, SOFT); f.save()

def automorphism(n, E, k):
    adj = [set() for _ in range(n)]
    for a, b in E: adj[a].add(b); adj[b].add(a)
    def ext(m):
        if len(m) == n:
            p = dict(m); q = p; o = 1
            while any(q[v] != v for v in q): q = {v: p[q[v]] for v in q}; o += 1
            if o == k: yield p
            return
        v = max((v for v in range(n) if v not in m), key=lambda v: len(adj[v] & set(m)))
        for w in set(range(n)) - set(m.values()):
            if len(adj[w]) == len(adj[v]) and all((m[u] in adj[w]) == (u in adj[v]) for u in m): yield from ext({**m, v: w})
    return next(ext({}))
def graphb():
    n, E = g6(B); T, X = split(n, E); p = automorphism(n, E, 5); orb, left = [], set(range(n))
    while left:
        v = min(left); o = [v]
        while p[o[-1]] != v: o.append(p[o[-1]])
        orb.append(o); left -= set(o)
    assert [len(o) for o in orb] == [5] * 4 and len(E) == 40 and len(T) == 10
    import random; from itertools import permutations; from setting import crossing
    R = random.Random(3); best = None
    for rad in permutations((60, 88, 122, 155)):
        for _ in range(100):
            P = [0] * n
            for o, r in zip(orb, rad):
                t = R.choice(range(20)) * pi / 10
                for i, v in enumerate(o): P[v] = (r * math.sin(t + s * 2*pi*i/5), -r * math.cos(t + s * 2*pi*i/5)) if (s := 1) else 0
            c = (sum(crossing(P, a, b) for a in E for b in E if a < b), sum(math.dist(P[a], P[b]) for a, b in E))
            near = min(math.dist(P[a], P[b]) for a in range(n) for b in range(a))
            thru = sum(abs((P[b][0]-P[a][0])*(P[v][1]-P[a][1])-(P[b][1]-P[a][1])*(P[v][0]-P[a][0])) < 5 * math.dist(P[a], P[b]) and min(P[a][0],P[b][0])-2 < P[v][0] < max(P[a][0],P[b][0])+2 and min(P[a][1],P[b][1])-2 < P[v][1] < max(P[a][1],P[b][1])+2 for a, b in E for v in range(n) if v not in (a, b))
            thin = sum(abs((P[b][0]-P[a][0])*(P[c_][1]-P[a][1])-(P[b][1]-P[a][1])*(P[c_][0]-P[a][0])) < 1600 for a, b, c_ in T)
            if near > 25 and (best is None or (thru, thin, c) < best[0]): best = ((thru, thin, c), P)
    f = Fig('graph-b', 860, 420, 'The graph B')
    f.text(24, 34, 'The graph B: 20 rays that exist over the complex numbers', 16, bold=True)
    P = [(225 + x, 235 + y) for x, y in best[1]]; draw_graph(f, P, T, X, r=6.5, sw=2)
    f.lines(460, 110, ['20 vertices, 40 edges, 10 bases, no 010-colouring.', '', 'Drawn with its fivefold symmetry (it has 20 in all).', '', 'It has coordinates in C³ if orthogonal means', 'x₁y₁ + x₂y₂ + x₃y₃ = 0, without complex conjugation.', '',
                       'It has none over the real numbers, and none in C³', 'with the Hermitian product of quantum mechanics.', '', 'So an argument that only does algebra, valid over', 'every field, cannot show that more than 20 rays', 'are needed.'], size=13, dy=19); f.save()

def finite():
    f = Fig('finite-fields', 860, 350, 'Smallest uncolourable sets over finite fields')
    f.text(24, 34, 'Over finite fields smaller systems exist', 16, bold=True)
    a = Axes(f, 60, 76, 520, 214, (.4, 7.6), (0, 34)); a.ygrid([0, 10, 20, 30])
    for i, (q, lo, hi) in enumerate(((5, 20, 20), (7, 22, 22), (9, 21, 21), (11, 20, 20), (13, 23, 23), (17, 24, 31), (19, 23, 23))):
        if hi > lo: a.col(i + 1, hi, 24, BLUE2)
        a.col(i + 1, lo, 24, BLUE, label=None if hi > lo else lo)
        if hi > lo: f.text(a.X(i + 1), a.Y(hi) - 6, '24 to 31', 12, INK, 'middle')
    a.ref(28, 'bound over the real numbers: 28', anchor='start'); a.xticks(range(1, 8), ['5', '7', '9', '11', '13', '17', '19']); a.bottom(); a.titles('size q of the field', 'rays')
    f.lines(620, 120, ['Smallest uncolourable set in', 'the plane over the field with', 'q elements.', '', 'None of these has a real', 'counterpart.  A proof for the', 'real numbers must use', 'something that fails here:', 'the ordering.'], size=12.5); f.save()

def mod3():
    d = DATA['mod3']; n, E = g6(d['g6']); T = [tuple(t) for t in d['triangles']]; X = split(n, E)[1]; y = d['weights']
    from lowerbound import nice
    f = Fig('parity-mod-3', 860, 420, 'A parity proof modulo 3')
    f.text(24, 34, 'A proof by counting modulo 3, on a graph that is not real', 16, bold=True)
    P = nice(n, E, T, X, (50, 70, 380, 310), seeds=range(1, 40), it=600)
    for t, w in zip(T, y):
        f.poly([P[v] for v in t], close=True, fill=BLUE2 if w == 1 else BLUE3, stroke=BLUE, sw=1.6)
    for a, b in X: f.line(P[a], P[b], stroke=AQUA, sw=1.6)
    for p in P: f.dot(p, 5.5, INK)
    for t, w in zip(T, y): f.text(sum(P[v][0] for v in t) / 3, sum(P[v][1] for v in t) / 3 + 5, w, 14, INK, 'middle', bold=True)
    f.lines(480, 110, ['19 vertices, 13 bases with weights 1 or 2.', '', 'At every vertex the weights of the bases that contain', 'it add up to a multiple of 3.', '',
                       'Suppose there is a colouring and add the weights of', 'all bases, each counted at its ray of colour 1.', 'Per vertex: a multiple of 3.  In total: 20.', 'That is a contradiction.', '', 'No known real system has such a proof, and this', 'graph cannot be drawn on the sphere.'], size=13, dy=19); f.save()

def collapse():
    f = Fig('collapse', 860, 300, 'The collapse lemma')
    f.text(24, 34, 'The collapse lemma: merging rays keeps a graph uncolourable', 16, bold=True)
    P = [(70, 100), (70, 200), (150, 150), (250, 95), (250, 205), (330, 150)]; q = {3: (620, 150), 4: (620, 150)}
    E = [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 5), (4, 5)]; Q = [(p[0] + 440 if i not in q else q[i][0], q[i][1] if i in q else p[1]) for i, p in enumerate(P)]; Q = [(x - 20, y) for x, y in Q]; Q[5] = (700, 150); Q[3] = Q[4] = (650, 150); Q[2] = (570, 150)
    for S in (P, Q):
        f.poly(S[:3], close=True, fill=BLUE2, stroke=BLUE, sw=2)
        for a, b in E[3:]: f.line(S[a], S[b], stroke=AQUA, sw=2.4)
        for i, p in enumerate(S): f.dot(p, 10 if S is Q and i in (3, 4) else 7, ORANGE if i in (3, 4) else INK)
    f.arrow((380, 150), (450, 150)); f.text(415, 136, 'p', 14, INK, 'middle', italic=True)
    f.text(200, 244, 'part of a graph G; two vertices land on one ray', 12.5, SOFT, 'middle'); f.text(610, 244, 'the image: fewer rays', 12.5, SOFT, 'middle')
    f.text(24, 278, 'A colouring of the image would colour G through p.  So if G has none, neither has the image: it is a system with fewer rays.', 12.5); f.save()
ALL = [ceilings, mod3, finite, graphb, collapse]
