"""Figures for constructive.md"""
from fig import *
from itertools import combinations
def prim(v):
    g = math.gcd(*v)
    if not g: return None
    v = tuple(x // g for x in v); return v if next(x for x in v if x) > 0 else tuple(-x for x in v)

def petersen():
    f = Fig('petersen', 860, 400, 'The Petersen graph is the theorem on altitudes')
    f.text(24, 34, 'A theorem as a graph: the three altitudes meet', 16, bold=True)
    s = Sphere(f, 190, 215, 140, (1, .75, .7)); s.base()
    a, b, c = unit((.3, .3, 1)), unit((1, .12, .1)), unit((.2, 1, .25))
    up = lambda v: v if s.z(v) > 0 else tuple(-x for x in v)
    N = dict(a=a, b=b, c=c); pole = {'bc': cross(b, c), 'ca': cross(c, a), 'ab': cross(a, b)}
    alt = {'a': cross(a, pole['bc']), 'b': cross(b, pole['ca']), 'c': cross(c, pole['ab'])}
    h = up(unit(cross(alt['a'], alt['b']))); assert abs(dot(h, alt['c'])) < 1e-12
    for p, q in ((a, b), (b, c), (c, a)): s.arc(p, q, stroke=BLUE, sw=2.2)
    for k, side in (('a', 'bc'), ('b', 'ca'), ('c', 'ab')):
        foot = up(unit(cross(alt[k], pole[side]))); s.arc(N[k], foot, stroke=AQUA, sw=2)
    for k, v in N.items(): q = s.xy(v); f.dot(q, 6.5, INK); f.text(q[0] + (-16 if k != 'c' else 12), q[1] + 4, k, 15, italic=True)
    q = s.xy(h); f.dot(q, 7.5, ORANGE); f.text(q[0] + 11, q[1] - 7, 'h', 15, bold=True, italic=True)
    f.text(190, 384, 'a spherical triangle and its altitudes', 12.5, SOFT, 'middle')
    C = (520, 205); R = lambda r, i: (C[0] + r * math.sin(2*pi*i/6), C[1] - r * math.cos(2*pi*i/6))
    out = ['a', 'ab', 'b', 'bc', 'c', 'ca']; P = {k: R(128, i) for i, k in enumerate(out)}
    for k, i in (('a', 0), ('b', 2), ('c', 4)): P['A' + k] = R(62, i)
    P['h'] = C; pr = {'a': pole['bc'], 'b': pole['ca'], 'c': pole['ab']}; vec = dict(N, h=h, **pole, **{'A' + k: v for k, v in alt.items()})
    E = [(x, y) for x, y in combinations(P, 2) if abs(dot(unit(vec[x]), unit(vec[y]))) < 1e-9]; assert len(E) == 15 and len(P) == 10
    assert all(sum(k in e for e in E) == 3 for k in P)
    for x, y in E: f.line(P[x], P[y], stroke=AQUA, sw=2.2)
    for k, p in P.items(): f.dot(p, 9 if k == 'h' else 7, ORANGE if k == 'h' else INK if len(k) == 1 else BLUE)
    for k, dx, dy, an in (('a', 0, -14, 'middle'), ('b', 14, 5, 'start'), ('c', -14, 5, 'end'), ('ab', 12, -6, 'start'), ('ca', -12, -6, 'end'), ('bc', 0, 26, 'middle')):
        f.text(P[k][0] + dx, P[k][1] + dy, k if len(k) == 1 else '%s × %s' % tuple(k), 13.5, INK, an, italic=True)
    f.text(P['h'][0] + 13, P['h'][1] + 16, 'h', 14, bold=True, italic=True)
    f.text(520, 384, 'the same as orthogonalities: Petersen', 12.5, SOFT, 'middle')
    f.key(690, 120, [('dot', INK, 'three free rays'), ('dot', BLUE, 'cross products'), ('dot', ORANGE, 'on all altitudes')], size=12)
    f.lines(690, 210, ['h is built from two', 'altitudes; the third edge', 'at h comes for free. Gifts', 'like this make a small', 'system possible: 39', 'copies sit in', 'Conway-Kochen.'], size=12.5); f.save()

def closure():
    f = Fig('closure', 860, 330, 'Three rays and cross products give Conway-Kochen')
    CK = {prim(tuple(map(int, v))) for v in system('ck31')}
    f.text(24, 34, 'Conway-Kochen from three rays: add all cross products, repeat', 16, bold=True)
    S = {(0, 1, -1), (1, -1, 0), (1, -1, 1)}; assert S <= CK
    for r in range(5):
        c = Cube(f, 92 + 169 * r, 170, 88); c.draw(grid=())
        for v in S:
            if v not in CK: f.dot(c.at(v), 1.6 if r == 4 else 3, BLUE3, 'none', 0)
        for v in S & CK: f.dot(c.at(v), 5, INK, '#fff', 1)
        f.text(92 + 169 * r, 286, '%d rays' % len(S), 13.5, INK, 'middle', bold=True)
        f.text(92 + 169 * r, 305, '%d of the 31' % len(S & CK) if r < 4 else 'all 31', 12.5, SOFT, 'middle')
        if r < 4: S |= {prim(cross(a, b)) for a, b in combinations(sorted(S), 2)} - {None}
    assert CK <= S
    f.text(24, 60, 'Black: rays of Conway-Kochen.  Pale: other rays.  The search did this from 247,664 seeds and looked for small uncolourable parts.', 12.5, SOFT); f.save()

def near():
    f = Fig('near-known', 860, 270, 'How far a smaller system must be from Conway-Kochen')
    f.text(24, 34, 'A system with 30 rays cannot be a small repair of Conway-Kochen', 16, bold=True)
    x, w = 40, 25.5
    for i in range(30):
        cx = x + 13 + w * i; f.dot((cx, 110), 9.5, INK if i < 23 else ORANGE if i >= 26 else ORANGE2, INK if i >= 23 else '#fff', 1.4)
    f.line((x, 134), (x + 23 * w - 3, 134), stroke=INK); f.line((x + 23 * w + 1, 134), (x + 30 * w - 3, 134), stroke=ORANGE, sw=2.5)
    f.text(x + 11.5 * w, 156, 'at most 23 rays in common with Conway-Kochen', 13, INK, 'middle'); f.text(x + 26.5 * w, 156, 'at least 7 new', 13, INK, 'middle')
    f.lines(40, 196, ['Of the new rays at least 4 are orthogonal to at most one ray of Conway-Kochen (dark orange): they do not come from', 'cross products of its rays.  This holds for every rotation of the one system against the other.',
                      '', 'Computed by SAT with exact geometry; it says nothing about systems that have little in common with Conway-Kochen.'], size=12.5, fill=SOFT); f.save()

def nearmiss():
    d = DATA['nearmiss']; V = [unit(v) for v in d['rays']]; E = [tuple(e) for e in d['edges']]
    dev = [math.degrees(math.asin(abs(dot(V[a], V[b])))) for a, b in E]; assert len(V) == 30 and len(E) == 66 and .41 < min(dev) and max(dev) < .425
    f = Fig('near-miss', 860, 400, 'A near miss on 30 rays')
    f.text(24, 34, 'So close: 30 rays, 66 pairs, every right angle off by 0.42°', 16, bold=True)
    s = Sphere(f, 155, 215, 126, (.3, .4, 1), up=(0, 1, 0)); s.base()
    W = [v if s.z(v) >= 0 else tuple(-x for x in v) for v in V]
    T, X = split(30, sorted((min(e), max(e)) for e in E))
    assert not X and len(T) == 22
    for a, b in E: s.arc(W[a], W[b], stroke=BLUE, sw=1.1)
    for v in W: f.dot(s.xy(v), 5.5, INK, '#fff', 1.4)
    f.text(155, 384, 'arcs: the 66 pairs, which form 22 bases', 12.5, SOFT, 'middle')
    a = Axes(f, 420, 110, 400, 210, (0, 12), (0, 5)); a.xgrid([0, 2, 4, 6, 8, 10, 12], ['0°', '2°', '4°', '6°', '8°', '10°', '12°'])
    import random; R = random.Random(1); e = DATA['eps']
    for i, (k, t) in enumerate((('25', 'order 25'), ('26', 'order 26'), ('27', 'order 27'), ('sym28', 'symmetric, 28'), ('sym30', 'symmetric, 30'))):
        y = 131 + 42 * i; f.text(412, y + 4, t, 12, INK, 'end')
        for v in e[k][k == 'sym30':]: f.dot((a.X(math.degrees(math.asin(v))), y + R.uniform(-11, 11)), 2.2, BLUE, 'none', 0, op=.4)
    p = (a.X(math.degrees(math.asin(d['eps']))), 131 + 42 * 4); f.dot(p, 6, ORANGE); 
    f.text(420, 82, 'Best possible error of the candidates, one dot each', 13, bold=True); f.text(620, 366, 'largest deviation from a right angle', 12.5, SOFT, 'middle')
    f.text(420, 388, 'Orange: the graph on the left.  Exact algebra rules out 0.', 12.5, SOFT); f.save()

CATALOGUE = {'A': 'IsP@OkWHG', 'B': 'Mo?OQ_cQ@CO?CrBL?'}   # two of the twelve theorems: Petersen, and one on 14 rays
def copies(g, n, E):
    """copies of the graph g in (n, E), as sets of edges"""
    m, F = g6(g); adj = [{a + b - v for a, b in E if v in (a, b)} for v in range(n)]; pa = [{a + b - v for a, b in F if v in (a, b)} for v in range(m)]
    order = [0]; seen = set(); phi = {}
    while len(order) < m: order.append(max((v for v in range(m) if v not in order), key=lambda v: len(pa[v] & set(order))))
    def rec(i):
        if i == m: seen.add(frozenset(tuple(sorted((phi[a], phi[b]))) for a, b in F)); return
        v = order[i]; prev = [adj[phi[u]] for u in pa[v] if u in phi]
        for c in (set.intersection(*prev) if prev else set(range(n))) - set(phi.values()):
            if len(adj[c]) >= len(pa[v]): phi[v] = c; rec(i + 1); del phi[v]
    rec(0); return sorted(seen, key=sorted)
def glued():
    V = system('ck31'); E = graph(V); P = copies(CATALOGUE['A'], 31, E); Q = copies(CATALOGUE['B'], 31, E); assert len(P) == 1 and len(Q) == 2
    vs = lambda c: {v for e in c for v in e}
    a, b = next((x, y) for x, y in combinations(Q, 2) if len(vs(P[0]) | vs(x) | vs(y)) == 31)
    f = Fig('glued-theorems', 860, 408, 'Three theorems whose rays make up Conway-Kochen')
    f.text(24, 34, 'Conway-Kochen as three theorems glued together', 16, bold=True)
    f.text(24, 54, 'The 31 rays on a cube.  A line is an orthogonal pair that belongs to the theorem.', 12.5, SOFT)
    done = set()
    for i, (c, t) in enumerate(((P[0], 'altitudes (Petersen): 10 rays, 15 pairs'), (a, 'a theorem on 14 rays, 23 pairs'), (b, 'another copy of the second'))):
        q = Cube(f, 145 + 285 * i, 200, 128); q.draw(grid=()); X = [q.at(v) for v in V]; assert len(c) == (15, 23, 23)[i]
        for x, y in sorted(c): f.line(X[x], X[y], stroke=AQUA, sw=1.5)
        for v in range(31): on = v in vs(c); f.dot(X[v], 6 if on else 3, (ORANGE if v not in done else INK) if on else '#aab1b8', '#fff', 1.2)
        new = len(vs(c) - done); done |= vs(c); f.text(145 + 285 * i, 350, t, 12.5, INK, 'middle', bold=True); f.text(145 + 285 * i, 368, '%d new rays, %d in all' % (new, len(done)), 12.5, SOFT, 'middle')
    assert len(done) == 31 and len(P[0] | a | b) == 57 and len(E) == 71; f.key(24, 392, [('dot', ORANGE, 'new'), ('dot', INK, 'already in an earlier theorem'), ('dot', '#aab1b8', 'not in this theorem')], horizontal=True); f.save()
ALL = [petersen, closure, near, nearmiss, glued]
