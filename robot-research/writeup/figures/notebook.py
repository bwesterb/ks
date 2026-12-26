"""Figures for the notebook (../../notebook/), one function or two per round"""
from fig import *
from cells import R2, rot

def census():                                                      # round 1
    f = Fig('census', 860, 380, 'Census of the search')
    f.text(24, 34, 'Where the time goes: few structures, much work', 16, bold=True)
    f.text(24, 62, 'The most expensive structure of order 24', 13, bold=True)
    for i in range(8):
        x, y = 62 + 82 * (i % 4), 120 + 88 * (i // 4); P = [(x, y - 24), (x - 24, y + 18), (x + 24, y + 18)]
        f.poly(P, close=True, fill=BLUE2, stroke=BLUE, sw=1.8)
        for p in P: f.dot(p, 5.5, INK)
    f.text(24, 276, 'Eight disjoint triangles: 1 of 1,748,733 structures', 12.5, SOFT)
    f.rect(24, 292, 330, 20, BLUE2, 4); f.rect(24, 292, 330 * .12, 20, ORANGE, 4)
    f.text(24, 332, '12% of the CPU time of the whole order', 12.5)
    a = Axes(f, 450, 100, 380, 210, (21.4, 24.6), (0, 80)); a.ygrid([0, 20, 40, 60, 80], ['0%', '20%', '40%', '60%', '80%'])
    a.xticks([22, 23, 24]); a.bottom(); a.titles('order')
    f.text(450 - 34, 62, 'Structures with a solution the library has to refute', 13, bold=True)
    for n, s, t in ((22, 7.5, 10), (23, 22, 43), (24, 44, 66)):
        a.col(n - .17, s, 34, BLUE3, label='%g%%' % s); a.col(n + .17, t, 34, ORANGE, label='%g%%' % t)
    f.key(466, 112, [('box', BLUE3, 'share of the structures'), ('box', ORANGE, 'share of the time')]); f.save()

def edges():                                                       # round 2
    from collections import Counter
    from lowerbound import cands
    f = Fig('edge-sandwich', 860, 410, 'Edge counts do not separate drawable from uncolourable graphs')
    f.text(24, 34, 'Counting orthogonal pairs does not settle it', 16, bold=True)
    f.text(24, 54, 'A system needs enough pairs to be uncolourable and few enough to be drawable.', 12.5, SOFT)
    a = Axes(f, 60, 90, 530, 250, (9, 34), (10, 80)); a.ygrid([20, 40, 60, 80]); a.xticks([10, 15, 20, 25, 30]); a.bottom(); a.titles('rays n', 'orthogonal pairs')
    a.plot([(9, 15), (34, 65)], SOFT, 1.5, dash='6 4'); f.text(a.X(29) + 4, a.Y(55) + 20, '2n − 3', 12.5, SOFT)
    a.plot(list(zip(range(10, 16), (16, 18, 21, 24, 26, 28))), BLUE, 2, 4.5)
    N = [(17, 35), (19, 39), (20, 40), (21, 43), (22, 44), (23, 45), (24, 48)]; a.plot(N, RED, 2, 4.5)
    for o in (25, 26, 27):
        C = Counter(len(E) for n, E in cands(o)); f.line(a.p(o, min(C)), a.p(o, max(C)), stroke=RED, sw=7, op=.45)
    for s, t, d in (('ck31', 'Conway-Kochen', -14), ('peres33', 'Peres', -14)):
        V = system(s); p = a.p(len(V), len(graph(V))); f.dot(p, 6.5, ORANGE)
        if s == 'ck31': f.text(p[0] - 12, p[1] + 4, t, 12, INK, 'end')
        else: f.text(p[0], p[1] - 12, t, 12, INK, 'middle')
    f.key(620, 110, [('dot', BLUE, 'most pairs that can be drawn'), ('dot', RED, 'fewest that are uncolourable'), ('box', '#eda1a1', 'candidates, orders 25 to 27'), ('dot', ORANGE, 'the known systems')], gap=24, size=12)
    f.lines(620, 224, ['Dashed: the number at which', 'an ordinary drawing becomes', 'rigid.', '', 'Real systems lie far above it:', 'their pairs are not', 'independent.  So counting pairs', 'alone does not exclude them.'], size=12.5); f.save()

def separators():                                                  # round 3
    f = Fig('separators', 860, 340, 'Why a small system cannot be cut at one or two rays')
    f.text(24, 34, 'Why a minimal system does not fall apart at one or two rays', 16, bold=True)
    def blob(x, w, col, ts):
        f.rect(x, 96, w, 120, col, 40)
        for i, t in enumerate(ts): f.text(x + w / 2, 140 + 20 * i, t, 12.5 if i else 14, INK, 'middle', bold=not i)
    f.text(24, 66, 'Cut at one ray v', 13.5, bold=True)
    blob(24, 170, BLUE2, ['15 rays or more', 'force v = 0']); blob(194, 190, ORANGE2, ['23 rays or more', 'force v = 1'])
    f.dot((194, 156), 12, '#fff', INK, 1.6); f.text(194, 160.5, 'v', 13, INK, 'middle', italic=True)
    f.text(204, 250, '15 + 23 − 1 = 37 rays', 15, INK, 'middle', bold=True)
    f.text(460, 66, 'Cut at two rays u, v', 13.5, bold=True)
    blob(460, 170, BLUE2, ['8 rays or more', 'not both 1']); blob(630, 200, ORANGE2, ['25 rays or more', 'force u = v = 1'])
    for y, t in ((124, 'u'), (188, 'v')): f.dot((630, y), 12, '#fff', INK, 1.6); f.text(630, y + 4.5, t, 13, INK, 'middle', italic=True)
    f.text(645, 250, '8 + 25 − 2 = 31 rays', 15, INK, 'middle', bold=True)
    f.lines(24, 290, ['Each side alone has colourings; only together do they contradict each other.  A system with at most 30 rays is too small for either', 'cut.  Right: the last case to be closed; it needed the bound 25, computed in the fifth round.'], size=12.5, fill=SOFT); f.save()

def rounds4():                                                     # round 4
    f = Fig('pairs-needed-later', 860, 380, 'The bound on relations between bases, sharpened')
    f.text(24, 34, 'Relations that T bases need: what sharper rules add', 16, bold=True)
    a = Axes(f, 60, 80, 520, 230, (9.5, 14.5), (15, 50)); a.ygrid([20, 30, 40, 50]); a.xticks(range(10, 15)); a.bottom(); a.titles('number of bases T', "E' + S₂ at least")
    A = {10: 39, 11: 31, 12: 27, 13: 24, 14: 22}; B = {10: 40, 11: 33, 12: 33, 13: 33, 14: 33}
    for T in A:
        x = a.X(T); f.line((x, a.Y(A[T])), (x, a.Y(B[T])), stroke=ORANGE2, sw=6)
        f.dot((x, a.Y(A[T])), 6, BLUE); f.dot((x, a.Y(B[T])), 6, ORANGE)
        f.text(x + 12, a.Y(A[T]) + 9, A[T], 12.5); f.text(x + 12, a.Y(B[T]) - 4, B[T], 12.5)
    f.key(610, 104, [('dot', BLUE, 'one threshold (round 3)'), ('dot', ORANGE, 'a threshold per ray (numerical)')], gap=24, size=12)
    f.lines(610, 180, ['Ten bases have at most 45 pairs', 'to relate, so 40 does not', 'exclude them yet.', '', 'The rule that looks at a whole', 'base gets to 43 of 45 for ten', 'disjoint bases; the last step', 'came in round 6.'], size=12.5); f.save()

def patterns():                                                    # round 5
    f = Fig('pattern-gain', 860, 360, 'Sign patterns: less search, nearly the same time')
    f.text(24, 34, 'Sign patterns in the search: much less backtracking, a little less time', 16, bold=True)
    a = Axes(f, 60, 84, 520, 214, (22.4, 26.6), (0, 3.5)); a.ygrid([0, 1, 2, 3], ['0', '1×', '2×', '3×']); a.xticks(range(23, 27)); a.bottom(); a.titles('order', 'factor saved')
    for n, b, t in zip(range(23, 27), (1.66, 2.25, 2.84, 3.19), (1.1, 1.25, 1.5, 1.5)):
        a.col(n - .17, b, 38, BLUE3, label='%.2f' % b); a.col(n + .17, t, 38, ORANGE, label=('%.2f' % t).rstrip('0'))
    f.line((a.x, a.Y(1)), (a.x + a.w, a.Y(1)), stroke=SOFT, sw=1.5, dash='6 4')
    f.key(610, 110, [('box', BLUE3, 'fewer backtracks'), ('box', ORANGE, 'less solving time')], gap=24)
    f.lines(610, 180, ['Dashed: no gain.', '', 'The patterns are small graphs', 'whose signs contradict each', 'other.  Checking for them on', 'every partial solution costs', 'most of what they save.', 'Structures with many bases only.'], size=12.5); f.save()

def tendisjoint():                                                 # round 6
    f = Fig('greedy-ten', 860, 310, 'The greedy inequality for ten disjoint bases')
    f.text(24, 34, 'Ten disjoint bases: nearly excluded by the greedy rule alone', 16, bold=True)
    f.text(24, 54, 'The chance that some base fails, at most.  An uncolourable system needs 1 or more.', 12.5, SOFT)
    L = [('at most 42', .9935), ('43', .9930), ('44', .9979), ('45 (all)', 1.0030)]
    X = lambda v: 190 + (v - .990) / .015 * 420
    for v in (.990, .995, 1.0, 1.005): f.line((X(v), 84), (X(v), 236), stroke=GRID); f.text(X(v), 254, '%.3f' % v, 12, SOFT, 'middle')
    f.rect(X(1), 84, X(1.005) - X(1), 152, ORANGE2, 0); f.line((X(1), 84), (X(1), 236), stroke=INK, sw=1.8)
    for i, (t, v) in enumerate(L):
        y = 104 + 38 * i; f.text(178, y + 4, t, 12.5, INK, 'end'); f.line((X(.990), y), (X(v), y), stroke=BLUE3, sw=2)
        f.dot((X(v), y), 7, ORANGE if v >= 1 else BLUE); f.text(X(v) + (12 if v >= 1 else -12), y - 8, '%.4f' % v, 12, INK, 'start' if v >= 1 else 'end')
    f.text(24, 84, 'pairs of bases joined', 12.5, SOFT)
    f.lines(650, 104, ['Only 45 of 45 survives: ten', 'bases that are all joined', 'pairwise.  Those contain', 'seven such bases, which was', 'shown to be impossible.', '', 'So at least 11 bases.'], size=12.5)
    f.text(24, 288, 'Constants certified with explicit margins, not in Lean.', 12.5, SOFT); f.save()

def degree3():                                                     # round 7
    f = Fig('degree-three', 860, 330, 'A base with two rays of degree 3')
    f.text(24, 34, 'Why no base has two rays of degree 3 (up to 26 rays)', 16, bold=True)
    def draw(cx, faded, cols):
        P = dict(v=(cx - 45, 170), a=(cx + 45, 170), b=(cx, 104), w=(cx - 45, 245), y=(cx + 45, 245))
        f.rect(cx - 125, 222, 250, 62, PALE, 28); T = [P[k] for k in 'vab']
        if faded: f.poly(T, close=True, stroke=AXIS, sw=1.6, dash='5 4')
        else: f.poly(T, close=True, fill=BLUE2, stroke=BLUE, sw=2)
        for s, t in ('vw', 'ay'): f.line(P[s], P[t], stroke=AXIS if faded else AQUA, sw=1.6 if faded else 2.5, dash='5 4' if faded else None)
        for i in (-1, 1): f.line(P['b'], (cx + 62 * i, 84), stroke=AQUA, sw=2)
        for k, p in P.items():
            gone = faded and k in 'va'; f.dot(p, 12, '#fff' if not cols.get(k) else ORANGE, AXIS if gone else INK, 1.4)
            f.text(p[0], p[1] + 4.5, cols.get(k, k), 13, AXIS if gone else INK, 'middle', italic=k not in cols, bold=k in cols)
            if k in cols: f.text(p[0] + (-24 if k == 'w' else 24), p[1] + 5, k, 13.5, INK, 'middle', italic=True)
        f.text(cx, 274, 'the other rays', 12, SOFT, 'middle')
    draw(150, False, {}); draw(440, True, dict(w=1, y=1, b=0)); f.arrow((284, 180), (308, 180))
    f.text(150, 308, 'v and a have one neighbour outside', 12.5, SOFT, 'middle'); f.text(440, 308, 'without v and a: every colouring is like this', 12.5, SOFT, 'middle')
    f.lines(600, 100, ['In a smallest system the rest can be', 'coloured once v and a are removed.', '', 'If w or y were 0, or b were 1, the', 'colouring would extend to v and a.', 'So w and y are always 1.', '', 'Forcing two rays to be 1 takes at', 'least 25 rays; with v and a that is 27.'], size=12.5, dy=18); f.save()

GAD = [('GwCyS_', '8 rays'), ('J?`D@bGT@Y?', '11 rays'), ('J?`@eQcT@S?', '11 rays')]
def gadgets():                                                     # round 9
    from itertools import combinations
    from lowerbound import nice
    f = Fig('small-gadgets', 860, 350, 'The smallest gadgets')
    f.text(24, 34, 'The three smallest gadgets: the orange rays are never both 1', 16, bold=True)
    for i, (s, t) in enumerate(GAD):
        n, E = g6(s); T, X = split(n, E); S = set(E)
        ok = lambda c: not any(p in S for p in combinations(c, 2)) and all(set(q) & set(c) for q in T)
        C = [set(c) for k in range(n + 1) for c in combinations(range(n), k) if ok(c)]
        bad = [p for p in combinations(range(n), 2) if p not in S and not any(set(p) <= c for c in C)]; assert len(bad) == 1 and C
        P = nice(n, E, T, X, (50 + 280 * i, 74, 200, 200), seeds=range(1, 60), it=350)
        draw_graph(f, P, T, X, r=7, sw=2, vcol={v: ORANGE for v in bad[0]})
        f.text(150 + 280 * i, 306, '%s, %d bases, %d further pairs' % (t, len(T), len(X)), 12.5, SOFT, 'middle')
    f.text(24, 336, 'Complete up to 11 rays.  The first one or the second one occurs in every candidate of the searches.', 12.5, SOFT); f.save()

def wild():                                                        # round 9
    f = Fig('wild-rays', 860, 330, 'Wild rays')
    f.text(24, 34, 'What a "wild" ray is', 16, bold=True)
    look = (1, .4, .55); a, c = unit((1, -.35, .15)), unit((.6, .75, -.1)); m = unit(cross(a, c)); m = m if dot(m, look) > 0 else tuple(-x for x in m); g = rot(m, a, -.75)
    for i in (0, 1):
        s = Sphere(f, 150 + 270 * i, 175, 105, look); s.base()
        for v in (a, c)[:2 - i]:
            s.circle(v, pi / 2, stroke=BLUE, sw=2); s.circle(v, pi / 2, back=True, stroke=BLUE3, sw=1, dash='4 4')
        for v, t in ((a, 'a'), (c, 'b')): q = s.xy(v); f.dot(q, 6.5, INK); f.text(q[0] + 10, q[1] + 14, t, 15, italic=True)
        w = m if not i else g; q = s.xy(w); f.dot(q, 8, ORANGE2 if not i else ORANGE, INK, 1.4); f.text(q[0] + 13, q[1] - 7, 'x', 15, bold=True, italic=True)
        f.text(150 + 270 * i, 308, ('orthogonal to two old rays: not wild', 'orthogonal to at most one: wild')[i], 12.5, SOFT, 'middle')
    f.lines(570, 100, ['Black: rays of Conway-Kochen.', 'Blue: the rays orthogonal to one of them.', '', 'A new ray x that is orthogonal to a and b', 'is their cross product, so there are only', 'finitely many to try (116).', '', 'A wild ray can be anywhere on a circle, or', 'anywhere at all.  A system with at most 30', 'rays has at least four of them.'], size=12.5, dy=18); f.save()

def descent():                                                     # round 10
    f = Fig('descent', 860, 330, 'What the local search reached')
    f.text(24, 34, 'Following the error downhill: how close the local search came', 16, bold=True)
    f.text(24, 54, 'Total error of the best sets (root of the sum of squared inner products).  Zero is a Kochen-Specker system.', 12.5, SOFT)
    X = lambda v: 130 + v / .055 * 500
    for v in (0, .01, .02, .03, .04, .05): f.line((X(v), 84), (X(v), 236), stroke=GRID if v else INK, sw=1 if v else 1.8); f.text(X(v), 254, '%g' % v, 12, SOFT, 'middle')
    f.text(112, 126, '31 rays', 13, INK, 'end', bold=True); f.text(112, 204, '30 rays', 13, INK, 'end', bold=True)
    f.dot((X(0), 122), 8, ORANGE); f.text(X(0) + 14, 118, 'Conway-Kochen: found again after', 12); f.text(X(0) + 14, 134, 'removing 4 or 10 of its rays', 12)
    f.dot((X(.034), 122), 7, BLUE); f.text(X(.034), 104, 'from unrelated graphs', 12, INK, 'middle')
    f.rect(X(.044), 192, X(.050) - X(.044), 16, BLUE3, 8); f.dot((X(.0387), 200), 7, BLUE)
    f.text(X(.0387), 182, '26', 12, INK, 'middle')
    f.text(X(.047), 182, '13 to 17', 12, INK, 'middle')
    f.key(24, 290, [('dot', BLUE, 'best set found'), ('box', BLUE3, 'many other sets; the numbers 26 and 13 to 17: rays shared with Conway-Kochen')], horizontal=True)
    f.lines(660, 104, ['Started from unrelated', 'graphs the search does not', 'find the system that exists', 'at 31.  So not finding one at', '30 says little.'], size=12.5); f.save()

def oldnew():                                                      # round 11
    f = Fig('last-structures', 860, 330, 'The last five structures of order 27')
    f.text(24, 34, 'The last five structures of order 27: hours for each program', 16, bold=True)
    L = [('0.18571', 1.5, 28), ('0.18574', 3.4, 28.5), ('0.18563', 4.6, 30.5), ('0.18582', 1.0, 30), ('0.18580', 5.6, 32)]
    k = 13.5
    for h in (0, 10, 20, 30): f.line((110 + k * h, 60), (110 + k * h, 276), stroke=GRID); f.text(110 + k * h, 294, '%d h' % h, 12, SOFT, 'middle')
    for i, (t, a, b) in enumerate(L):
        y = 68 + 42 * i; f.text(98, y + 20, t, 12.5, INK, 'end'); hbar(f, 110, y, k * a, 14, ORANGE); hbar(f, 110, y + 16, k * b, 14, BLUE3)
        f.text(118 + k * a, y + 12, '%g' % a, 12); f.text(118 + k * b, y + 28, '%g' % b, 12)
    f.key(610, 96, [('box', ORANGE, 'new solver'), ('box', BLUE3, 'old program')], gap=24)
    f.lines(610, 166, ['Both programs finished all five.', 'Only 0.18563 and 0.18571 gave', 'candidates (at most three each),', 'all refuted.', '', 'The numbers on the left are', 'the names of the structures in', 'the logs.'], size=12.5); f.save()

def timing28():                                                    # round 12
    f = Fig('order-28-times', 860, 380, 'Times of the sampled structures of order 28')
    f.text(24, 34, 'Order 28: one dot per structure that was timed', 16, bold=True)
    f.text(24, 54, 'All 46 structures with 11 bases, and 80 chosen at random with 12 and with 13 bases.  New solver.', 12.5, SOFT)
    D = DATA['order28']; a = Axes(f, 90, 84, 740, 216, (.05, 6000), (0, 3), xlog=True)
    a.xgrid([.1, 1, 10, 60, 600, 3600], ['0.1 s', '1 s', '10 s', '1 min', '10 min', '1 h']); f.text(a.x + a.w / 2, 340, 'CPU time (logarithmic scale)', 12.5, SOFT, 'middle')
    import random; R = random.Random(2)
    for i, T in enumerate(('11', '12', '13')):
        y = 120 + 72 * i; f.text(78, y + 4, '%s bases' % T, 13, INK, 'end', bold=True); done = [t for t, r in D[T] if r]; cut = [t for t, r in D[T] if not r]
        for t in done: f.dot((a.X(max(t, .05)), y + R.uniform(-22, 22)), 3.6, BLUE, '#fff', .8, op=.8)
        for t in cut: f.dot((a.X(t) + R.uniform(-9, 9), y + R.uniform(-22, 22)), 3.6, RED, '#fff', .8, op=.8)
        assert (len(done), len(cut)) == {'11': (17, 29), '12': (58, 22), '13': (77, 3)}[T]
    f.key(90, 366, [('dot', BLUE, 'finished'), ('dot', RED, 'stopped at the limit: 1 hour with 11 bases, half an hour with 12 and 13')], horizontal=True); f.save()

UNITS = [('antipodal pair', ((1, 1, 1), (-1, -1, -1))), ('bow-tie', ((1, 1, 1), (1, 1, -1))),
         ('ring', ((1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1))), ('tetra', ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)))]
def units():                                                       # round 13
    f = Fig('units', 860, 320, 'Four ways to take pieces of a base together')
    f.text(24, 34, 'The four units: which of the eight pieces of a base stay together', 16, bold=True)
    for i, (t, S) in enumerate(UNITS):
        look = (1, .62, .42)
        s = Sphere(f, 120 + 207 * i, 158, 88, look); s.base()
        b = Sphere(f, s.cx, s.cy, s.r, look); b.k = tuple(-x for x in s.k)          # the far side, seen through the sphere
        whole = lambda p: R2 - max(abs(x) for x in p)
        part = lambda p: min(whole(p), max(min(x * y for x, y in zip(p, o)) for o in S))
        b.region(part, step=.6, fill='#fdeee6', stroke='#f8b592', sw=1, dash='3 3')
        s.region(whole, step=.6, fill='#f1f1f1', stroke=AXIS, sw=1); s.region(part, step=.6, fill=ORANGE3, stroke=ORANGE, sw=1.6)
        f.text(s.cx, 274, t, 13.5, INK, 'middle', bold=True); f.text(s.cx, 293, ('two opposite pieces', 'two pieces that share a cusp', 'four pieces round one cap', 'four pieces, no shared cusp')[i], 12, SOFT, 'middle')
    f.save()
ORANGE3 = '#fbbd9b'

def unitscover():                                                  # round 13
    f = Fig('units-cover', 860, 390, 'What the units leave uncovered')
    f.text(24, 34, 'Bow-ties cover much better than whole bases', 16, bold=True)
    a = Axes(f, 66, 80, 540, 246, (78, 106), (0, 9)); a.ygrid([0, 2, 4, 6, 8], ['0%', '2%', '4%', '6%', '8%']); a.xticks([80, 88, 96, 104]); a.bottom(); a.titles('number of pieces', 'uncovered part of the sphere')
    a.plot([(80, 8.0), (88, 3.7), (96, 1.8), (104, 0)], BLUE, 2.2, 5)
    a.plot([(80, 7.4), (88, 3.9), (96, 1.0), (100, .07), (104, .02)], ORANGE3, 2.2, 5)
    a.plot([(80, 3.34), (88, .88), (92, .43), (94, .06), (96, .006)], ORANGE, 2.2, 5)
    a.plot([(80, 1.9), (88, .01), (96, 0), (104, 0)], AQUA, 2.2, 5); a.plot([(80, 2.0), (88, .03), (92, 0)], SOFT, 1.8, 4, dash='5 4')
    f.key(640, 104, [('line', BLUE, 'whole bases'), ('line', ORANGE, 'bow-ties, round 14'), ('line', ORANGE3, 'bow-ties, round 13'), ('line', AQUA, 'antipodal pairs'), ('dash', SOFT, 'single pieces')], gap=24)
    f.lines(640, 246, ['Keeping opposite pieces', 'together costs nothing.', 'Rings and tetras are left out:', 'the optimiser did not do them', 'justice.', '', 'Numerical, best covers found.'], size=12.5); f.save()
def hubs():                                                        # round 14
    f = Fig('hubs', 860, 400, 'Real systems have a hub base, candidates have none')
    f.text(24, 34, 'Real systems have a hub, candidates do not', 16, bold=True)
    f.text(24, 54, 'A hub base: its three rays lie in at least 4, 3 and 2 bases.  Area of a dot: number of graphs (logarithmic).', 12.5, SOFT)
    a = Axes(f, 66, 84, 560, 246, (24, 47), (1.4, 6.8)); a.ygrid([2, 3, 4, 5, 6]); a.xticks([25, 30, 35, 40, 45]); a.bottom(); a.titles('rays', 'most bases through one ray')
    H = DATA['hubs']; r = lambda c: 2.4 + 1.1 * math.log(c)
    for n, k, h, c in H['cand']: f.dot(a.p(n, k), r(c), ORANGE, '#fff', 1)
    for n, k, h, c in sorted(H['real'], key=lambda q: -q[2]): f.dot((a.X(n) - (5 if h else -5), a.Y(k)), r(c), BLUE if h else RED, '#fff', 1, op=.85)
    f.key(652, 104, [('dot', BLUE, 'real, with a hub base'), ('dot', RED, 'real, without'), ('dot', ORANGE, 'candidates, all without')], gap=24)
    f.lines(652, 200, ['Real: 21,153 critical sets', 'cut at random from about', '2050 larger ones, many', 'related to each other.', '', 'Up to 35 rays all 60 have', 'a hub base.'], size=12.5); f.save()

def bowcover():                                                    # round 14
    f = Fig('bow-tie-cover', 860, 380, 'What 44 bow-ties leave uncovered: separate and joined in bases')
    f.text(24, 34, '44 bow-ties: joined in 11 bases, and each on its own', 16, bold=True)
    B = [[float(x) for x in l.split()] for l in open(os.path.join(ROOT14, 'bow44.txt'))]; W = [[float(x) for x in l.split()] for l in open(os.path.join(ROOT14, 'bases11.txt'))]
    assert len(B) == 44 and len(W) == 11
    def bow(m, p): q = [m[3 * i] * p[0] + m[3 * i + 1] * p[1] + m[3 * i + 2] * p[2] for i in range(3)]; return min(q[0], q[1], R2 - q[0], R2 - q[1], R2 - abs(q[2]))
    def base(m, p): return R2 - max(abs(m[3 * i] * p[0] + m[3 * i + 1] * p[1] + m[3 * i + 2] * p[2]) for i in range(3))
    for i, (L, g, t) in enumerate(((W, base, 'whole bases: 3.9% uncovered'), (B, bow, 'free bow-ties: 0.88% uncovered'))):
        s = Sphere(f, 180 + 330 * i, 200, 138, (1, .62, .42)); s.base()
        s.region(lambda p: max(g(m, p) for m in L), step=1, fill=BLUE2, stroke='none', sw=0); s.region(lambda p: -max(g(m, p) for m in L), step=1, fill=ORANGE, stroke='none', sw=0)
        f.text(s.cx, 362, t, 12.5, INK, 'middle', bold=True)
    f.lines(690, 150, ['Orange: directions that', 'nothing covers.', '', 'Numerical, best covers', 'found.  One side of the', 'sphere; the percentages', 'are for all of it.'], size=12.5); f.save()
def flat():                                                        # round 15
    f = Fig('flat-greedy', 860, 400, 'Average number of failing bases under the greedy rule, for the worst sets found')
    f.text(24, 34, 'Flat sets on 30 rays reach one failing base when their angles are tuned', 16, bold=True)
    f.text(24, 54, 'Average number of bases that the greedy rule leaves without a 1, for the worst real sets found.', 12.5, SOFT)
    a = Axes(f, 66, 90, 540, 240, (22, 76), (0, 2)); a.ygrid([0, .5, 1.5, 2]); a.xticks([24, 30, 40, 50, 60, 72]); a.bottom(); a.titles('rays', 'failing bases on average')
    a.ref(1, 'below 1: the set has a colouring'); H = DATA['flat']
    for K, c in (('9', SOFT), ('3', ORANGE), ('2', BLUE)): a.plot(H[K], c, 2.2, 5)
    for n, y, t in ((31, 1.27, None), (33, 1.34, None), (72, 1.84, None)): f.dot(a.p(n, y), 6, RED)
    for n, T, y in H['tuned']: f.dot(a.p(n, y), 4, AQUA)
    f.key(640, 110, [('line', BLUE, 'at most 2 bases per ray'), ('dot', AQUA, 'the same, angles tuned'), ('line', ORANGE, 'at most 3'), ('line', SOFT, 'no limit'), ('dot', RED, 'real systems')], gap=24)
    f.lines(640, 250, ['Red: Conway-Kochen (31),', 'Peres (33) and the smallest', 'flat system found (72).', 'Worse sets may exist.'], size=12.5); f.save()
def tworules():                                                    # round 15
    f = Fig('two-rules', 860, 420, 'Average failures of the greedy rule and of the matching rule on flat sets')
    f.text(24, 34, 'No flat set found is bad for both rules', 16, bold=True)
    f.text(24, 54, 'One dot per flat set on at most 30 rays, the worst found.  A Kochen-Specker system must lie in the red corner.', 12.5, SOFT)
    a = Axes(f, 66, 90, 480, 262, (0, 3.2), (0, 4)); f.rect(a.X(1), a.Y(4), a.X(3.2) - a.X(1), a.Y(1) - a.Y(4), '#fde8e8'); a.ygrid([0, 1, 2, 3, 4]); a.xticks([0, 1, 2, 3]); a.bottom()
    a.titles('greedy rule: bases without a 1, on average', 'matching rule: orthogonal pairs with two 1s, on average')
    H = DATA['tworules']
    for k, c in (('special', BLUE), ('tuned', AQUA)):
        for q in H[k]: f.dot(a.p(*q), 4.5, c, '#fff', 1, op=.85)
    for q in ((1.85, 2.61), (2.89, 3.69)): f.dot(a.p(*q), 7, RED)
    f.key(580, 112, [('dot', BLUE, 'special coordinates'), ('dot', AQUA, 'angles tuned to be bad'), ('dot', RED, 'flat systems, 72 and 96 rays')], gap=24)
    f.lines(580, 214, ['Below 1 on either axis,', 'the set has a colouring.'], size=12.5); f.save()
def rotate():                                                      # round 16
    f = Fig('rotate', 860, 400, 'Turning one part of a system until two rays coincide')
    f.text(24, 34, 'Loosely connected parts can be turned until two rays coincide', 16, bold=True)
    f.text(24, 54, 'Parts A (blue) and B (orange) share only x.  Lines are orthogonal pairs.  Turning B about x keeps them all.', 12.5, SOFT)
    x = (0, 0, 1); A = [(math.cos(t), math.sin(t), 0) for t in (-.35,)]; al = A[0]; a2 = unit(cross(al, (.0, .5, 1)))
    def turn(v, t): return (math.cos(t) * v[0] - math.sin(t) * v[1], math.sin(t) * v[0] + math.cos(t) * v[1], v[2])
    be = turn(al, 1.35); b2 = turn(unit(cross(al, (0, -1.4, 1))), 1.35)
    for cx, w in ((210, 0), (630, -1.35)):
        S = Sphere(f, cx, 210, 125); S.base(); S.circle(x, pi / 2, stroke=AXIS, dash='4 4')
        B, C = turn(be, w), turn(b2, w); sg = lambda v: v if S.z(v) >= 0 else tuple(-t for t in v); p2, q2 = sg(a2), sg(C)
        for p, q, c in ((x, al, BLUE), (al, p2, BLUE), (x, B, ORANGE), (B, q2, ORANGE)): S.arc(p, q, stroke=c, sw=2.4)
        f.dot(S.xy(p2), 7, BLUE); f.dot(S.xy(q2), 7, ORANGE); f.dot(S.xy(x), 8, INK); X, Y = S.xy(x); f.text(X, Y - 14, 'x', 14, INK, 'middle', italic=True)
        X, Y = S.xy(al)
        if w: f.dot((X, Y), 10, ORANGE); f.dot((X, Y), 5, BLUE, sw=0); f.text(X - 14, Y + 30, 'a = b', 14, INK, 'end', italic=True)
        else: f.dot((X, Y), 7, BLUE); f.text(X, Y + 24, 'a', 14, INK, 'middle', italic=True); X, Y = S.xy(B); f.dot((X, Y), 7, ORANGE); f.text(X, Y + 24, 'b', 14, INK, 'middle', italic=True)
    f.arrow((372, 210), (468, 210)); f.text(420, 198, 'turn B about x', 12.5, SOFT, 'middle')
    f.text(24, 380, 'What remains is still uncolourable but has one ray fewer.  So a smallest system has no such cut.', 12.5); f.save()
def rule23():                                                      # round 17
    f = Fig('rule23', 860, 440, 'Pairs minus bases minus rays, for real systems and for candidates')
    f.text(24, 34, 'Orthogonal pairs - bases - rays: at least 23 in every real system we have', 16, bold=True)
    a = Axes(f, 70, 74, 500, 280, (24, 47), (6, 56)); a.ygrid([10, 20, 30, 40, 50]); a.xticks([25, 28, 31, 35, 40, 45]); a.bottom(); a.titles('rays')
    f.line((a.X(24), a.Y(23)), (a.X(47), a.Y(23)), stroke=INK, sw=1.4, dash='5 4'); f.text(a.X(24.3), a.Y(23) - 7, '23', 12.5, bold=True)
    D = DATA['rule23']; assert min(v for n, v, c in D['real']) == 23 and max(v for n, v, c in D['cand']) == 22
    for k, col in (('real', BLUE), ('cand', ORANGE)):
        for n, v, c in D[k]: f.dot(a.p(n, v), 2 + .75 * math.log10(c + 1), col, sw=0)
    f.text(600, 100, 'Exactly 23:', 13, bold=True)
    f.lines(600, 122, ['Conway-Kochen  71 - 17 - 31', 'Peres  72 - 16 - 33', 'Sch\u00fctte  76 - 20 - 33'], size=12.5, dy=20)
    f.text(600, 206, 'Adding the third ray of a pair', 13, bold=True)
    f.lines(600, 228, ['adds 1 ray, 2 pairs and 1 base,', 'so the number stays the same.', 'With all third rays it is', '2 bases - rays.'], size=12.5, dy=20)
    f.key(70, 432, [('dot', BLUE, '21,153 real critical sets'), ('dot', ORANGE, '1781 candidates, none embeddable')], horizontal=True); f.save()

def ladder():                                                      # round 19
    f = Fig('rule23-ladder', 860, 400, 'Least values of pairs minus bases minus rays')
    f.text(24, 34, 'How small can pairs - bases - rays be?', 16, bold=True); f.text(24, 54, 'Dark: proved or computed that it cannot be lower.  Ring: the lowest example known.', 12.5, SOFT)
    X = lambda q: 330 + 17.5 * q; L = [('uncolourable graphs', 7, 7), ('real systems, connected', 8, 23), ('critical, bases share no ray', 21, None), ('complex systems', 7, 18), ('graphs that pass the sign test', 7, 13), ('graphs that pass products of sines', 7, 10)]
    L = [l for l in L if l[1] is not None]
    for q in range(0, 26, 5): f.line((X(q), 74), (X(q), 330), stroke=GRID); f.text(X(q), 350, q, 12.5, SOFT, 'middle')
    f.line((X(23), 74), (X(23), 330), stroke=INK, sw=1.4, dash='5 4'); f.text(X(23) + 6, 86, '23', 12.5, bold=True)
    for i, (t, lo, ex) in enumerate(L):
        y = 96 + 40 * i; f.text(310, y + 15, t, 13, INK, 'end'); f.rect(X(0), y, X(lo) - X(0), 20, BLUE, 3); f.text(X(lo) - 8, y + 15, lo, 12.5, '#fff', 'end', bold=True)
        if ex: f.dot((X(ex), y + 10), 7, '#fff', ORANGE, 3)
        else: f.text(X(lo) + 8, y + 15, '?', 13, SOFT)
    f.text(24, 384, 'Last two rows: the lowest among the graphs we have.  Conjecture: no real system is below 23.', 12, SOFT); f.save()

def seedsearch():                                                  # round 20
    f = Fig('seed-searches', 860, 330, 'Searches from a fixed seed'); f.text(24, 34, 'Searching from a seed: done, and the cost of the rest in CPU-hours', 16, bold=True)
    R = [('the 13 of Yu and Oh', 29, {30: '400-900'}), ('the one on 15 rays', 24, {28: '14', 29: '77', 30: '480'}), ('24 on 16 rays', 24, {28: '160', 29: '850', 30: '5200'}), ('127 on 17 rays', 0, {}), ('18 rays and more', 0, {})]
    X = lambda n: 230 + 66 * (n - 22)
    for n in range(22, 31): f.text(X(n) + 31, 72, '%d' % n, 13, INK, 'middle', bold=True)
    f.text(210, 72, 'rays in the system', 12.5, SOFT, 'end')
    for i, (t, done, c) in enumerate(R):
        y = 84 + 40 * i; f.text(210, y + 22, t, 13, INK, 'end')
        for n in range(22, 31):
            on = n <= done; f.rect(X(n), y, 62, 34, BLUE if on else BLUE2 if c.get(n) == 'running' else PALE, 4)
            f.text(X(n) + 31, y + 22, 'none' if on else c.get(n, '' if done else '?'), 12.5, '#fff' if on else INK if n in c else SOFT, 'middle')
    f.text(24, 312, 'Critical systems only.  Question mark: no list of seeds, or no estimate.  With every step checked the cost doubles.', 12.5, SOFT); f.save()

def proposals():                                                   # round 18: read from the tables of the page
    import re
    S = ['14 counting identity', 'plant graphs', 'public spot check', 'signs alone', "others' program at 27", 'hide known systems', 'geometry or size', 'odd at equality', 'loops, any size', 'cost per type',
         'law per colourings', 'disjoint, flat bases', 'dimension 4', 'parity blocks', 'rule of 23 as filter', 'seeds', 'learn more per failure', 'solve families', 'no high degree', "Pavi\u010di\u0107's count",
         "Gauss's pentagram", 'limit of averaging', 'grow from one ray', 'without the 13 rays', 'complex, 28 to 30', 'fewest bases', 'slanted systems', 'question game', 'exactly one colouring', 'three rays never 1',
         'fewest cases', 'fields of odd degree', 'rigidity', 'complexity', 'irrational needed']; S[0] = 'count order 27 again'
    t = open(os.path.join(HERE, '../../notebook/18-proposals.md')).read()
    sec = re.findall(r'\n([^\n]+)\n-{5,}\n\n\| # .*?\n\|-.*?\n(.*?)\n(?=\n)', t, re.S); R = [(h, [[c.strip() for c in l.strip('|').split('|')] for l in b.split('\n')]) for h, b in sec]
    assert [int(r[0]) for h, b in R for r in b] == list(range(1, 36))
    f = Fig('proposals', 860, 640, 'The 35 ideas, who proposed them and which were started')
    f.text(24, 34, '51 proposals, 35 ideas', 16, bold=True); f.text(24, 54, 'One dot for each agent that proposed it.  Shaded: being worked out now.', 12.5, SOFT)
    cols = [R[:2] + R[3:4], R[2:3] + R[4:]]
    for j, C in enumerate(cols):
        x, y = 24 + 424 * j, 86
        for h, b in C:
            f.text(x, y, h, 13, bold=True); y += 10
            for r in b:
                on = r[5].startswith('chosen')
                if on: f.rect(x, y, 400, 21, BLUE2, 4)
                f.text(x + 26, y + 15, r[0], 12, SOFT, 'end'); f.text(x + 36, y + 15, S[int(r[0]) - 1], 12.5)
                for k, a in enumerate(r[2].split()): f.dot((x + 206 + 17 * k, y + 10.5), 5, ORANGE if a[0] == 'F' else BLUE, sw=1)
                if r[5].startswith('no'): f.text(x + 396, y + 15, 'not wanted', 11.5, SOFT, 'end')
                y += 23
            y += 22
    f.key(24, 618, [('dot', ORANGE, 'Fable'), ('dot', BLUE, 'Opus')], horizontal=True); f.save()

ROOT14 = os.path.join(HERE, '../../experiments/free-pieces')
def threeholes():
    D = DATA['cover28']; R = D['rays']; core = [[R[k] for k in b] for b in D['bases']]; free = [R[k] for k in D['free']]
    f = Fig('three-holes', 860, 400, 'A cover by 17 bases on 28 rays: three holes and the base that closes them')
    f.text(24, 34, '28 rays that defeat every arrow', 16, bold=True)
    best = None
    for i in range(4000):                      # the view that shows the three holes best; opposite points count as one
        zz = (i + .5) / 4000; r = math.sqrt(1 - zz * zz); a = i * pi * (3 - math.sqrt(5)); u = (r * math.cos(a), r * math.sin(a), zz)
        m = min(abs(dot(u, h)) for h in D['holes'])
        if best is None or m > best[0]: best = m, u
    look = best[1]; ok = lambda B: lambda p: min(max(dot(p, v) ** 2 for v in b) for b in B) - .5
    T = [('16 bases on 25 rays', 'leave three holes: 2.9% of the sphere'), ('one more base', 'fails on the blue triangles'), ('all 17 bases', 'at every arrow some base fails')]
    for i, (t, l) in enumerate(T):
        s = Sphere(f, 150 + 280 * i, 185, 118, look, up=(0, 1, 0)); s.base('#fafafa' if i == 1 else BLUE2)
        if i == 1: s.region(lambda p: .5 - max(dot(p, v) ** 2 for v in free), step=1.2, fill=BLUE3, stroke=BLUE, sw=1.4)
        if i == 2: s.region(lambda p: .5 - max(dot(p, v) ** 2 for v in free), step=1.2, fill=BLUE3)
        s.region(ok(core), step=.8, fill=ORANGE if i == 0 else 'none', stroke=ORANGE, sw=1.6)
        f.dot((s.cx, s.cy), 118, 'none', AXIS, 1.2)
        f.text(s.cx, 328, t, 13, INK, 'middle', bold=True); f.text(s.cx, 346, l, 12.5, SOFT, 'middle')
    f.text(24, 382, 'An arrow in a hole would colour the first 16 bases correctly.  Opposite directions behave the same, so half a sphere shows all.', 12.5, SOFT); f.save()

def coverfrontier():
    N = list(range(28, 34)); T = list(range(11, 19))
    G = {28: (2.38, 2.15, 1.67, 1.38, None, .70, 0, 0), 29: (2.24, 1.87, .74, .74, .74, .35, 0, 0), 30: (2.16, 1.71, .68, .68, None, .007, 0, 0),
         31: (None, None, .59, .59, None, 0, 0, 0), 32: (None, None, .56, .29, .19, 0, 0, 0), 33: (None, None, 0, 0, 0, 0, 0, 0)}
    f = Fig('cover-frontier', 860, 372, 'How close sets of few bases and few rays come to a cover')
    f.text(24, 34, 'How far the best set found is from covering the sphere, in degrees', 16, bold=True)
    x0, y0, w, h = 110, 84, 74, 36
    for j, t in enumerate(T): f.text(x0 + w * j + w / 2, y0 - 10, t, 13, INK, 'middle')
    f.text(24, y0 - 10, 'bases:', 12.5, SOFT)
    for i, n in enumerate(N):
        y = y0 + h * i; f.text(x0 - 12, y + 23, '%d rays' % n, 13, INK, 'end')
        for j, t in enumerate(T):
            g = G[n][j]; x = x0 + w * j
            f.rect(x + 1, y + 1, w - 2, h - 2, ORANGE2 if g == 0 else '#fff' if g is None else BLUE3 if g < .1 else BLUE2 if g < .8 else PALE, 4, GRID if g is None else 'none')
            f.text(x + w / 2, y + 23, 'cover' if g == 0 else '' if g is None else '%.3f' % g if g < .1 else '%.2f' % g, 12.5, INK if g is not None else SOFT, 'middle', bold=g == 0)
    f.path('M%g %gh%gv%gh%gz' % (x0, y0, 3 * w, 2 * h, -3 * w), stroke=INK, sw=2.2)
    f.key(724, 100, [('box', ORANGE2, 'cover'), ('box', BLUE3, 'below 0.1'), ('box', BLUE2, 'below 0.8'), ('box', PALE, 'more')])
    f.lines(24, 324, ['Framed: the partial statement says that no cover exists there.  White: not tried.  Every number is the best of random searches,', 'so the true distance may be smaller; all known covers with 13 to 15 bases have 33 rays or more.'], size=12.5, fill=SOFT, dy=19); f.save()

# ---------------------------------------------------------------- round 22
def wedgerule():
    u = lambda *v: unit(v)
    f=Fig('wedge-rule',900,400,'Colouring with a cap and with a wedge'); f.text(24,34,'From one arrow to two',16,bold=True)
    s=Sphere(f,140,185,112,(0,0,1),up=(0,1,0)); s.base('#fafafa'); s.region(lambda p:p[2]**2-.5,fill=ORANGE2,stroke=ORANGE,sw=1.4)
    f.dot((140,185),4,INK); f.text(150,182,'a',14,INK,bold=True); f.dot((140,185),112,'none',AXIS,1.2)
    f.text(140,324,'one arrow',13.5,INK,'middle',bold=True); f.lines(140,344,['everything in the cap','is orange'],size=12.5,fill=SOFT,dy=17,anchor='middle')
    s=Sphere(f,430,185,112,(0,0,1),up=(0,1,0)); s.base('#fafafa')
    s.region(lambda p:min(p[2]-abs(p[0]),p[1]),fill=AQUA2,stroke=AQUA,sw=1.4); s.region(lambda p:min(p[2]-abs(p[0]),-p[1]),fill=BLUE2,stroke=BLUE,sw=1.4)
    f.dot((430,185),112,'none',AXIS,1.2); f.dot((430,185),4,INK); f.text(439,181,'a',14,INK,bold=True); f.dot((542,185),4,INK); f.text(550,190,'b',14,INK,bold=True)
    v=u(.25,.62,.62); w0=(0,1,0)
    c=lambda a,b:(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
    w=u(*c(v,u(.9,-.25,.1))); w=w if w[2]>0 else tuple(-x for x in w); t=c(v,w); t=t if t[2]>0 else tuple(-x for x in t)
    I=[abs(x[2])>abs(x[0]) for x in (v,w,t)]; assert I==[True,True,False] and v[1]*w[1]<0
    P=[s.xy(x) for x in (v,w,t)]
    for i in range(3): f.line(P[i],P[(i+1)%3],stroke=SOFT,sw=1.2)
    f.dot(P[0],7,AQUA); f.dot(P[1],7,BLUE); f.dot(P[2],7,'#fff',INK,1.5)
    f.text(430,324,'two arrows',13.5,INK,'middle',bold=True); f.lines(430,344,['orange only within the wedge, nearer to a than to b:','of each base one or two directions lie in it'],size=12.5,fill=SOFT,dy=17,anchor='middle')
    x0,y0,d=640,120,54
    f.text(740,76,'following the consequences',13.5,INK,'middle',bold=True)
    def chain(y,cols,labs,bad):
        X=[(x0+44*i,y+(0 if i%2==0 else d)) for i in range(len(cols))]
        for i in range(len(X)-1): f.line(X[i],X[i+1],stroke=INK if i%2==0 else BLUE3,sw=1.3 if i%2==0 else 5)
        for i,p in enumerate(X):
            f.dot(p,9,ORANGE if cols[i]==1 else '#fff',RED if bad and i==len(X)-1 else INK,2.6 if bad and i==len(X)-1 else 1.4)
            if i in labs: f.text(p[0],p[1]+(-15 if i%2==0 else 24),labs[i],12,RED if bad and i==len(X)-1 else SOFT,'middle')
        return X
    chain(y0,[1,0,1,0,1],{0:'must',4:'must'},False); f.text(836,y0+30,'fine',13,AQUA,bold=True)
    chain(y0+112,[1,0,1,0],{0:'must',3:'must'},True); f.text(836,y0+142,'clash',13,RED,bold=True)
    f.lines(740,344,['black: a right angle, at most one is orange','blue: a base, exactly one is orange'],size=12.5,fill=SOFT,dy=17,anchor='middle')
    f.save()

def balancerule():
    V=[(0,1,-1),(0,2,1),(1,0,-1),(2,0,1)]; w=[1/3,1/6,1/3,1/6]
    assert all(abs(sum(a*v[i]*v[j] for a,v in zip(w,V))-(i==j))<1e-9 for i in range(3) for j in range(3))
    f=Fig('balance-rule',900,372,'Regions given by a score, and a balanced set of directions'); f.text(24,34,'A score that adds up to zero on every base',16,bold=True)
    EYE = [(1,0,0),(0,1,0),(0,0,1)]
    for i,(s,t,l) in enumerate((((1,-1,0),'the wedge','scores 1, 0, −1 on three axes'),((1,-.5,-.5),'a cap of 55°','scores 1, −½, −½'),((1,-.7,-.3),'something in between','scores 1, −0.3, −0.7'))):
        cx=118+212*i; k=Sphere(f,cx,180,92,(1,0,0),up=(0,0,1)); k.base('#fafafa')
        k.region(lambda p:sum(x*y*y for x,y in zip(s,p)),fill=ORANGE2,stroke=ORANGE,sw=1.4); f.dot((cx,180),92,'none',AXIS,1.2)
        f.text(cx,300,t,13.5,INK,'middle',bold=True); f.text(cx,319,l,12.5,SOFT,'middle')
    cx=118+212*3; k=Sphere(f,cx,180,92,(1,.8,.75),up=(0,0,1)); k.base('#fafafa'); f.dot((cx,180),92,'none',AXIS,1.2)
    for e in EYE: f.line(k.xy(tuple(-x for x in e)),k.xy(e),stroke=GRID,sw=1.2)
    for q,v in zip(w,V):
        u=unit(v); W=q*sum(x*x for x in v); f.line(k.xy(tuple(-x for x in u)),k.xy(u),stroke=ORANGE,sw=7*W)
    f.text(cx,300,'balanced',13.5,INK,'middle',bold=True); f.text(cx,319,'fits in no region at all',12.5,SOFT,'middle')
    f.text(24,354,'Orange region: positive score. Right: four orange directions of the set of 33, thickness = weight.',12.5,SOFT); f.save()

def planelemma():                                                  # F: the arcs where the window catches nothing, at the tight plane of Conway-Kochen
    F=[[[156.43, 182.99], [272.99, 291.43], [381.43, 426.43]], [[92.99, 111.43], [201.43, 246.43], [336.43, 362.99]], [[66.43, 92.99], [182.99, 201.43], [291.43, 336.43]], [[111.43, 156.43], [246.43, 272.99], [362.99, 381.43]]]
    assert abs(sum(b-a for g in F for a,b in g)-360)<.1
    f=Fig('plane-lemma',900,400,'Every plane misses at least four bases'); f.text(24,34,'Why every plane misses at least four bases',16,bold=True)
    pol=lambda cx,cy,r,a:(cx+r*math.cos(math.radians(a)),cy-r*math.sin(math.radians(a)))
    def sector(cx,cy,r0,r1,a,b,**k):
        N=max(2,int((b-a)/2)+1); P=[pol(cx,cy,r1,a+(b-a)*i/N) for i in range(N+1)]+[pol(cx,cy,r0,b-(b-a)*i/N) for i in range(N+1)]; f.poly(P,True,**k)
    AR=[(70,.8),(195,.86),(310,.8)]
    for cx,m,t,l,good in ((150,85,'the window catches one arrow','that direction becomes orange',True),(410,10,'the window catches none','this base goes wrong',False)):
        cy=185; f.dot((cx,cy),112,'#fafafa',AXIS,1.2); sector(cx,cy,0,112,m-45,m+45,fill=ORANGE2 if good else '#eee',stroke=ORANGE if good else SOFT)
        for a,r in AR: 
            inn=abs((a-m+180)%360-180)<45; f.arrow((cx,cy),pol(cx,cy,112*r,a)); f.dot(pol(cx,cy,112*r+3,a),6,ORANGE if inn else BLUE)
        f.text(cx,324,t,13.5,INK,'middle',bold=True); f.text(cx,343,l,12.5,SOFT,'middle')
    cx,cy=720,185; C4=[BLUE,AQUA,RED,ORANGE]
    for i,g in enumerate(F):
        r=112-20*i; f.dot((cx,cy),r,'none',GRID,1)
        for a,b in g: sector(cx,cy,r-17,r,a,b,fill=C4[i])
    f.text(cx,324,'Conway-Kochen: four bases',13.5,INK,'middle',bold=True); f.lines(cx,343,['where the window catches nothing, one ring per base;','each a quarter, together exactly the whole circle'],size=12.5,fill=SOFT,dy=17,anchor='middle')
    f.text(24,390,'Seen from above the plane. Each base sends up three arrows, more than 90 degrees apart; the window is 90 degrees wide.',12.5,SOFT); f.save()

def ringtest():
    f=Fig('ring-test',900,392,'The ring test'); f.text(24,34,'The ring test: what you see when you look along one direction',16,bold=True)
    P=lambda cx,cy,r,a:(cx+r*math.cos(math.radians(a)),cy-r*math.sin(math.radians(a)))
    def disc(cx,cy,r=108): f.dot((cx,cy),r,'#fafafa',AXIS,1.2)
    # 1: a neighbour a of r is a line in the plane; whatever is perpendicular to a points straight across it
    cx,cy=150,188; disc(cx,cy)
    f.line(P(cx,cy,108,20),P(cx,cy,108,200),stroke=BLUE,sw=3); f.text(*P(cx,cy,122,16),'a',14,BLUE,'middle',bold=True)
    f.arrow((cx,cy),P(cx,cy,84,110)); f.dot(P(cx,cy,88,110),6,ORANGE); f.text(*P(cx,cy,99,98),'v',14,ORANGE,'middle',bold=True)
    f.text(cx,322,'v perpendicular to a',13.5,INK,'middle',bold=True); f.lines(cx,341,['a is a neighbour of r:','v points straight across it'],size=12.5,fill=SOFT,dy=17,anchor='middle')
    # 2
    cx=430; disc(cx,cy)
    for a,t in ((75,'v'),(205,'w')):
        f.arrow((cx,cy),P(cx,cy,80,a)); f.dot(P(cx,cy,84,a),6,ORANGE); x,y=P(cx,cy,100,a); f.text(x,y+5,t,14,ORANGE,'middle',bold=True)
    q=[P(cx,cy,34,75+130*i/30) for i in range(31)]; f.poly(q,False,fill='none',stroke=SOFT,sw=1.6); x,y=P(cx,cy,56,140); f.text(x,y+4,'> 90°',12.5,SOFT,'middle')
    f.text(cx,322,'v perpendicular to w',13.5,INK,'middle',bold=True); f.lines(cx,341,['neither is a neighbour of r:','more than 90° apart'],size=12.5,fill=SOFT,dy=17,anchor='middle')
    K=[unit(v) for v in system('ck31')]; n=len(K); A=[[j for j in range(n) if abs(dot(K[i],K[j]))<1e-7] for i in range(n)]
    r=max(range(n),key=lambda v:len(A[v])); c=K[r]; a0=K[A[r][0]]; e=cross(c,a0); cx=725; disc(cx,cy); S={}
    for v in range(n):
        if v==r: continue
        z=dot(K[v],c); g=1 if z>0 else -1; x,y=dot(K[v],a0),dot(K[v],e)
        if abs(z)<1e-7: t=math.degrees(math.atan2(y,x)); f.line(P(cx,cy,108,t),P(cx,cy,108,t+180),stroke=BLUE,sw=1.6)
        else: S[v]=(math.degrees(math.atan2(g*y,g*x)),math.hypot(x,y))
    assert all(abs((S[v][0]-S[w][0]+180)%360-180)>90 for v in S for w in S if w in A[v])
    for t,h in S.values(): f.dot(P(cx,cy,104*h,t),5,ORANGE)
    f.text(cx,322,'Conway-Kochen, a real ring',13.5,INK,'middle',bold=True); f.lines(cx,341,['%d neighbours as lines, %d others as dots:'%(len(A[r]),len(S)),'everything fits'],size=12.5,fill=SOFT,dy=17,anchor='middle'); f.save()

def covergraph():                                                  # layout computed once, crossings minimised
    f=Fig('cover-graph',860,480,'The graph of the cover on 28 rays beside that of Conway-Kochen'); f.text(24,34,'A cover is much looser than a system',16,bold=True)
    for i,(G,t,l) in enumerate(zip(DATA['covergraph'],('the cover with 28 rays','Conway-Kochen, 31 rays'),('57 right angles, 17 bases; three colours suffice','71 right angles, 17 bases; three colours are not enough'))):
        P=G['P']; lo=[min(p[k] for p in P) for k in (0,1)]; hi=[max(p[k] for p in P) for k in (0,1)]
        s=min(370/(hi[0]-lo[0]),320/(hi[1]-lo[1])); P=[((p[0]-(lo[0]+hi[0])/2)*s+222+415*i,(p[1]-(lo[1]+hi[1])/2)*s+232) for p in P]
        inb={frozenset(x) for b in G['B'] for x in ((b[0],b[1]),(b[0],b[2]),(b[1],b[2]))}; assert len(G['E'])==(57,71)[i]
        if i==0: assert all(G['c'][u]!=G['c'][v] for u,v in G['E'])
        for b in G['B']: f.path('M'+'L'.join('%.1f %.1f'%P[v] for v in b)+'Z',fill=BLUE2,stroke=BLUE3)
        for u,v in G['E']:
            if frozenset((u,v)) not in inb: f.line(P[u],P[v],stroke=INK,sw=1.1)
        for v,p in enumerate(P): f.dot(p,6,[ORANGE,BLUE,AQUA][G['c'][v]] if i==0 else INK,'#fff',1.2)
        f.text(222+415*i,424,t,13.5,INK,'middle',bold=True); f.text(222+415*i,443,l,12.5,SOFT,'middle')
    f.text(24,468,'Triangles are bases, black lines the other right angles.',12.5,SOFT); f.save()

def ruleimplications():
    f=Fig('rule-implications',860,430,'Implications between five conjectures about small sets'); f.text(24,34,'If the upper one is true, so is the lower one',16,bold=True)
    N={'45':(300,92,'45 degrees','false: a cover on 28 rays'),'soft':(190,192,'soft cap','open'),'wedge':(430,192,'wedge','open'),'clump':(670,192,'clump','open'),'bal':(430,292,'balance','open, asks for the least'),'31':(430,382,'31 is the minimum','')}
    box=lambda k:(N[k][0]-95,N[k][1]-24,190,48)
    for a,b in (('45','soft'),('45','wedge'),('soft','bal'),('wedge','bal'),('clump','bal'),('bal','31')):
        (x,y),(X,Y)=N[a][:2],N[b][:2]; g=max(-70,min(70,(X-x)*.4)); f.arrow((x+g,y+25),(X-max(-70,min(70,(X-x)*.3)),Y-(27 if b!='31' else 20)),stroke=INK,sw=1.6)
    for k,(x,y,t,l) in N.items():
        bx=box(k)
        if k=='31': f.rect(bx[0],y-18,190,34,ORANGE2,8,ORANGE); f.text(x,y+4,t,13.5,INK,'middle',bold=True); continue
        f.rect(*bx,'#fff' if k=='45' else BLUE2,8,RED if k=='45' else BLUE); f.text(x,y-3,t,13.5,INK,'middle',bold=True); f.text(x,y+15,l,12,RED if k=='45' else SOFT,'middle')
    f.lines(610,284,['On single sets, balance can hold','alone (37 rays), and wedge without','soft cap and clump (35 rays).','All four fail on a set of 33.'],size=12.5,fill=SOFT,dy=18); f.save()

ALL = [census, edges, separators, rounds4, patterns, tendisjoint, degree3, gadgets, wild, descent, oldnew, timing28, units, unitscover, hubs, bowcover, flat, tworules, rotate, rule23, proposals, ladder, seedsearch, threeholes, coverfrontier, wedgerule, balancerule, planelemma, ringtest, covergraph, ruleimplications]
