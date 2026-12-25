"""Figures for lower-bound.md"""
from fig import *
ROOT = os.path.join(HERE, '../../')
STRUCT = {17: 310, 18: 650, 19: 1905, 20: 5423, 21: 19620, 22: 76192, 23: 347189, 24: 1748733, 25: 9897405, 26: 61790826, 27: 425593323}
def cands(o): return [g6(l) for l in open(ROOT + 'data/order%d/candidates.g6' % o)]
def nice(n, E, T, X, box, seeds=range(1, 6), it=700):
    from setting import crossing
    A = [min(e) for e in E]
    return min((fit(layout(n, E, T, seed=s, it=it), *box) for s in seeds),
               key=lambda P: sum(crossing(P, a, b) for a in E for b in E if a < b))

def pipeline():
    f = Fig('pipeline', 860, 330, 'How an order is searched, with the numbers of order 27')
    f.text(24, 34, 'How one order is searched (numbers of order 27)', 16, bold=True)
    W = 178; X = [24, 236, 448, 660]
    head = ['1. basis structures', '2. candidates', '3. sign test', '4. exact algebra']
    num = ['425,593,323', '524', '1', '0']
    what = [['all ways to put triangles', 'on 27 vertices, up to', 'isomorphism'],
            ['completions without any', '010-colouring or known', 'unembeddable part'],
            ['candidates not refuted by', 'the signs of inner products', 'and determinants'],
            ['systems left: z3 and', 'Singular refute the last', 'one']]
    tool = ['nauty', 'SAT (CaDiCaL)', 'CaDiCaL', 'z3, Singular']
    for i, x in enumerate(X):
        f.rect(x, 64, W, 190, PALE, 8)
        f.text(x + 14, 90, head[i], 13, bold=True); f.text(x + 14, 134, num[i], 27 if i else 21, BLUE if i < 3 else INK, bold=True)
        f.lines(x + 14, 164, what[i], size=12, fill=SOFT); f.text(x + 14, 238, tool[i], 12, INK, italic=True)
        if i < 3: f.arrow((x + W + 6, 159), (x + W + 28, 159))
    f.text(24, 290, 'If a system with 27 rays existed, its graph would survive all four boxes.  None does, so a system has at least 28 rays.', 13)
    f.text(24, 311, 'The library of unembeddable graphs in step 2 comes from Li and Ganesh, extended by graphs found here.', 12.5, SOFT)
    f.save()

def completion():
    n, E = cands(25)[0]; T, X = split(n, E)
    f = Fig('structure-to-candidate', 860, 420, 'A basis structure and its completion')
    f.text(24, 34, 'From a basis structure to a candidate', 16, bold=True)
    f.text(24, 54, 'One of the 31 candidates of order 25: %d bases and %d further pairs.' % (len(T), len(X)), 12.5, SOFT)
    # the caption claims that the bare structure is colourable
    def col(ones, k):
        if k == len(T): return True
        have = [v for v in T[k] if v in ones]
        if have: return len(have) == 1 and col(ones, k + 1)
        bad = {v for t in T for o in ones if o in t for v in t}
        return any(v not in bad and col(ones | {v}, k + 1) for v in T[k])
    assert col(frozenset(), 0)
    P = nice(n, E, T, X, (40, 84, 350, 290))
    draw_graph(f, P, T, [], r=5.5); Q = [(x + 430, y) for x, y in P]; draw_graph(f, Q, T, X, r=5.5, sw=1.8)
    f.text(215, 402, 'step 1: triangles only (a colouring exists)', 12.5, SOFT, 'middle')
    f.text(645, 402, 'step 2: added pairs (aqua) rule out every colouring', 12.5, SOFT, 'middle')
    f.arrow((405, 230), (447, 230)); f.save()

def structures():
    f = Fig('structures-per-order', 860, 370, 'Number of basis structures per order')
    f.text(24, 34, 'Basis structures per order (logarithmic scale)', 16, bold=True)
    a = Axes(f, 80, 80, 740, 230, (16.4, 27.6), (100, 1e9), ylog=True)
    a.ygrid([100, 1e4, 1e6, 1e8], ['100', '10K', '1M', '100M']); a.bottom()
    for o, k in STRUCT.items(): a.col(o, k, 26 if 0 else 24, BLUE3 if o < 25 else BLUE)
    a.xticks(list(STRUCT)); a.titles('order (number of rays)', 'structures')
    for o in (17, 24, 25, 26, 27): f.text(a.X(o), a.Y(STRUCT[o]) - 7, format(STRUCT[o], ','), 11.5, INK, 'middle')
    f.key(100, 100, [('box', BLUE3, 'counted by Li and Ganesh as well'), ('box', BLUE, 'new here')]); f.save()

def candbases():
    from collections import Counter
    f = Fig('candidates-by-bases', 860, 330, 'Candidates by number of bases')
    f.text(24, 34, 'How many bases do the candidates have?', 16, bold=True)
    f.text(24, 54, 'Nearly all have 16 to 18, like the known systems (Peres 16, Conway-Kochen 17).', 12.5, SOFT)
    for i, o in enumerate((25, 26, 27)):
        C = Counter(len(triangles(n, E)) for n, E in cands(o)); k = sum(C.values())
        a = Axes(f, 60 + 275 * i, 108, 220, 160, (10.3, 18.7), (0, 100))
        a.ygrid([0, 50, 100], ['0%', '50%', '100%'])
        for t in range(11, 19):
            if C[t]: a.col(t, 100 * C[t] / k, 20, BLUE, label=C[t])
        a.xticks(range(11, 19)); a.bottom(); a.titles('bases'); f.text(a.x, 92, 'order %d: %d candidates' % (o, k), 13, bold=True)
    f.save()

def gallery():
    f = Fig('gallery-order-25', 860, 580, 'The 31 candidates of order 25')
    f.text(24, 34, 'All 31 candidates of order 25', 16, bold=True)
    f.text(24, 54, 'None can be drawn on the sphere with right angles.', 12.5, SOFT)
    for i, (n, E) in enumerate(cands(25)):
        T, X = split(n, E); x, y = 24 + 103 * (i % 8), 74 + 124 * (i // 8)
        P = nice(n, E, T, X, (x + 6, y + 6, 84, 100), seeds=(1,), it=350)
        for t in T: f.poly([P[v] for v in t], close=True, fill=BLUE3, op=.75)
        f.path(''.join('M%.1f %.1fL%.1f %.1f' % (P[a] + P[b]) for a, b in X), stroke=AQUA, sw=1.1)
        for p in P: f.dot(p, 1.7, INK, 'none', 0)
    f.save()
ALL = [pipeline, completion, structures, candbases, gallery]
