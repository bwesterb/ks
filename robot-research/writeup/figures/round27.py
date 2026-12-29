"""Figures for notebook/27: loose bases, Conway-Kochen as 13 + 18 rays, case trees, the angle rule"""
from fig import *
import gzip
from itertools import combinations
AR = os.path.join(HERE, '../../experiments/angle-rule/'); LB = os.path.join(HERE, '../../experiments/loose-bases/')

def loose_sizes():
    N = [31, 33, 34, 36, 37, 39, 43, 42]; assert sum(1 for l in open(LB + 'seven-loose-42.txt') if l.strip() and l[0] != '#') == 42 and sum(1 for l in open(LB + 'core24-39.txt') if l.strip()) == 39 and sum(1 for l in open(LB + 'all-loose-207.txt') if l.strip()) == 207
    f = Fig('loose-sizes', 860, 360, 'Smallest known systems by number of loose bases'); f.text(24, 34, 'More loose bases, mostly more rays', 16, bold=True)
    a = Axes(f, 70, 66, 420, 226, (-.6, 7.6), (0, 46)); a.ygrid([0, 10, 20, 30, 40]); a.bottom(); a.xticks(range(8)); a.titles('loose bases', 'rays')
    for k, n in enumerate(N): a.col(k, n, 34, BLUE3, label=str(n))
    for k in range(8): f.line(a.p(k - .36, 31 + (3 * k + 1) // 2), a.p(k + .36, 31 + (3 * k + 1) // 2), stroke=ORANGE, sw=3)
    f.key(530, 96, [('box', BLUE3, 'rays of the smallest system known'), ('line', ORANGE, '31 + 1.5 per loose base, rounded up')])
    f.lines(530, 164, ['A loose base shares no ray with another base.', '', 'With enough of them nothing else is needed:', '207 rays, 69 bases, every base loose.', '', 'The orange line is a pattern, not a theorem.'], size=13)
    f.save()

def ck_skeleton():
    V = [unit(v) for v in system('ck31')]; n = len(V); E = graph(V, 1e-7); T = triangles(n, E); c = [sum(v in t for t in T) for v in range(n)]; S = [v for v in range(n) if c[v] > 1]
    outer = [t for t in T if any(c[v] == 1 for v in t)]; assert (n, len(T), len(S), len(outer)) == (31, 17, 13, 13)
    f = Fig('ck-skeleton', 880, 410, 'Conway-Kochen: 13 shared rays and 13 outer bases'); f.text(24, 34, 'Conway-Kochen: a skeleton of 13 rays, and 13 bases that hang on it', 16, bold=True)
    k = unit((.8, .47, .55)); up = lambda v: v if dot(v, k) >= 0 else tuple(-x for x in v); s = Sphere(f, 210, 226, 158, k); s.base()
    for t in outer + [t for t in T if t not in outer]:
        for a, b in combinations(t, 2): s.arc(up(V[a]), up(V[b]), stroke=BLUE3 if t in outer else ORANGE, sw=1.3 if t in outer else 2.6)
    for v in range(n): f.dot(s.xy(up(V[v])), 8 if v in S else 5, ORANGE if v in S else BLUE)
    f.key(430, 92, [('dot', ORANGE, '13 rays in two or more bases'), ('line', ORANGE, 'the 4 bases among them'), ('dot', BLUE, '18 rays in one base'), ('line', BLUE3, '13 outer bases')], gap=25, size=13.5)
    f.lines(430, 216, ['The 13 are the axes, face diagonals and space', 'diagonals of a cube: the set of Yu and Oh.', '', 'On their own they have 24 good colourings.', 'The outer bases stop all 24, each with three', 'outer bases together and never with fewer.'], size=13.5)
    f.save()

def case_tree():
    V = [unit(v) for v in system('ck31')]; n = len(V); E = graph(V, 1e-7); T = triangles(n, E); A = [{b if a == v else a for a, b in E if v in (a, b)} for v in range(n)]
    ix = lambda w: next(v for v in range(n) if abs(abs(dot(V[v], unit(w))) - 1) < 1e-9)
    def stuck(ones):                                                # propagation only
        one, zero = set(ones), set()
        while True:
            z = set().union(*(A[v] for v in one)); new = {next(iter(set(t) - z)) for t in T if len(set(t) - z) == 1} - one
            if one & z or any(set(t) <= z for t in T): return True
            if not new and z == zero: return False
            one |= new; zero = z
    X = [((0, 0, 1), ((0, 1, -1), (0, 1, 1))), ((0, 1, 0), ((0, 1, -1), (0, 1, 1))), ((1, 0, 0), ((1, 0, -1), (1, 0, 1)))]
    for v, q in X:
        assert not stuck([ix(v)])
        for w in q: assert stuck([ix(v), ix(w)])
    s = lambda v: '(' + ', '.join(str(x).replace('-', '−') for x in v) + ')'
    f = Fig('case-tree', 880, 360, 'A case tree for Conway-Kochen'); f.text(24, 34, 'Six cases, and in each one the rest follows until it goes wrong', 16, bold=True)
    f.rect(330, 58, 220, 40, PALE, 8, AXIS); f.text(440, 83, 'which axis has the 1?', 13.5, INK, 'middle', bold=True)
    for i, (v, q) in enumerate(X):
        x = 150 + 290 * i; f.arrow((440, 100), (x, 146)); f.rect(x - 62, 150, 124, 36, ORANGE2, 8, ORANGE); f.text(x, 173, s(v), 14, INK, 'middle', bold=True)
        for j, w in enumerate(q):
            y = x - 68 + 136 * j; f.arrow((x, 188), (y, 230)); f.rect(y - 60, 234, 120, 36, ORANGE2, 8, ORANGE); f.text(y, 257, s(w), 14, INK, 'middle', bold=True); f.cross((y, 292), 7)
    f.text(24, 332, 'Red: a leaf. Without another choice a base gets three 0s, or two perpendicular rays get a 1.  No system has fewer than six.', 12.5, SOFT); f.save()

def leaf_angles():
    TH = [(2, 70.53), (3, 63.43), (4, 56.09), (5, 49.87), (6, 44.78), (7, 40.20)]; assert abs(math.degrees(math.acos(1 / 3)) - TH[0][1]) < .01 and abs(math.degrees(math.atan(2)) - TH[1][1]) < .01
    f = Fig('leaf-angles', 880, 380, 'Few derived 1s force a large angle'); f.text(24, 34, 'Two 1s that lead to a contradiction in few steps are far apart', 16, bold=True)
    a = Axes(f, 70, 66, 400, 246, (1.4, 7.6), (0, 90)); a.ygrid([0, 30, 60, 90], ['0°', '30°', '60°', '90°']); a.bottom(); a.xticks(range(2, 8)); a.titles('forced new 1s before the contradiction', 'smallest possible angle')
    for k, t in TH: a.col(k, t, 40, BLUE if k < 4 else BLUE3, label=('%.1f°' % t))
    f.key(520, 84, [('box', BLUE, 'proved by hand'), ('box', BLUE3, 'computed')])
    o = (650, 262); f.text(520, 150, 'One ray against a base', 13.5, bold=True); f.lines(520, 170, ['The squared cosines of its three angles add', 'up to exactly 1.'], size=13)
    f.lines(520, 226, ['Three angles of at least 70.5°:', 'at most 1/9 + 1/9 + 1/9 = 1/3.', '', 'So a graph that forces this', 'does not exist in space.'], size=13.5); f.save()

def angle_counts():
    n = sum(1 for l in gzip.open(AR + 'cert27.jsonl.gz')); assert n == 524
    L = [('Pythagoras over bases', 296, BLUE3), ('and 1/9 for two steps', 461, BLUE3), ('and one edge against a ray', 521, BLUE), ('and four rays in a row', 524, BLUE)]
    f = Fig('angle-counts', 860, 268, 'Candidates of order 27 excluded'); f.text(24, 34, 'The 524 candidates with 27 rays: excluded by sums of squared cosines', 16, bold=True)
    for i, (t, v, c) in enumerate(L):
        y = 64 + 40 * i; f.text(250, y + 18, t, 13.5, INK, 'end'); f.rect(264, y, 480, 26, PALE, 3); f.rect(264, y, 480 * v / n, 26, c, 3); f.text(756, y + 18, '%d' % v, 13.5, bold=True)
    f.text(24, 250, 'Every ingredient is proved by hand; the sums are whole numbers and fractions. No known system is excluded.', 12.5, SOFT); f.save()

ALL = [loose_sizes, ck_skeleton, case_tree, leaf_angles, angle_counts]
