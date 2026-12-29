"""Figures for cost.md"""
from fig import *
def cpu():
    f = Fig('cpu-per-order', 860, 420, 'CPU time per order')
    f.text(24, 34, 'CPU time per order (logarithmic scale)', 16, bold=True)
    a = Axes(f, 80, 80, 520, 270, (21.5, 30.5), (1 / 3600, 4e6), ylog=True)
    a.ygrid([1 / 3600, 1 / 60, 1, 24, 24 * 365, 24 * 3650], ['1 s', '1 min', '1 h', '1 day', '1 year', '10 years']); a.xticks(range(22, 31)); a.bottom(); a.titles('order', 'one core')
    old = [(22, 17 / 3600), (23, 112 / 3600), (24, 25 / 60), (25, 4), (26, 130), (27, 1400)]
    new = [(22, 4 / 3600), (23, 22 / 3600)]; ne = [(23, 22 / 3600), (24, 6.5 / 60), (25, 1)]; run = (28, 2100); far = [(29, 39500), (30, 9e5)]
    a.plot(old, BLUE, 2.2, 5); a.plot(ne, ORANGE, 2, dash='5 4'); a.plot(new, ORANGE, 2.2, 5); a.plot([ne[-1], run] + far, ORANGE, 2, dash='5 4'); f.dot(a.p(*run), 5, ORANGE)
    for q in ne[1:] + far: f.dot(a.p(*q), 5, '#fff', ORANGE, 2)
    f.text(a.X(28) + 12, a.Y(2100) + 14, 'order 28: 2100 h', 12)
    f.key(630, 110, [('dot', BLUE, 'old program, from logs'), ('dot', ORANGE, 'new solver, measured'), ('ring', ORANGE, 'new solver, estimated')], gap=24, size=12)
    f.lines(630, 200, ['Every ray costs about 16 times', 'more.  A faster program shifts', 'the line down; nothing tried', 'makes it less steep.', '', 'Orders 29 and 30 are rough:', '26,000 to 60,000 hours and', '400,000 to 2 million.'], size=12.5); f.save()

def sparse():
    f = Fig('where-time-goes', 860, 370, 'Structures and time by number of bases')
    f.text(24, 34, 'Few bases, much work: order 23 by number of bases', 16, bold=True)
    n = {10: 321, 11: 5010, 12: 33540, 13: 110721, 14: 141624, 15: 53076, 16: 2861, 17: 17}; t = {10: 2.5, 11: 40.9, 12: 66.5, 13: 38.1, 14: 16.6, 15: 3.2, 16: 1.1, 17: 0}
    a = Axes(f, 66, 80, 520, 224, (9.4, 17.6), (0, 45)); a.ygrid([0, 10, 20, 30, 40], ['0%', '10%', '20%', '30%', '40%']); a.xticks(range(10, 18)); a.bottom(); a.titles('bases in the structure', 'share')
    N, S = sum(n.values()) + 19, sum(t.values()); assert N == 347189
    for k in n: a.col(k - .2, 100 * n[k] / N, 18, BLUE3); a.col(k + .2, 100 * t[k] / S, 18, ORANGE)
    f.key(620, 110, [('box', BLUE3, 'share of the structures'), ('box', ORANGE, 'share of the solving time')], gap=24)
    f.lines(620, 190, ['On average, one with 11 bases', 'takes %d times as long as' % round(t[11] / n[11] / (t[14] / n[14]) ,-1), 'one with 14.', '', 'Fewer triangles mean fewer', 'constraints: many more ways', 'to add the other pairs, and', 'slower proofs.'], size=12.5); f.save()

def order28():
    f = Fig('order-28', 860, 230, 'Estimated cost of order 28')
    f.text(24, 34, 'Order 28: at least 2400 CPU-hours, almost two thirds in sparse structures', 16, bold=True)
    x = 40; k = 780 / 2372
    for v, c, t, n in ((1310, ORANGE, '13 bases', '27,473 structures'), (180, '#f8a578', '12', '1007'), (32, ORANGE2, '11', '46'), (850, BLUE, 'everything else', 'projected')):
        w = v * k; f.rect(x + 1, 90, w - 2, 28, c, 4)
        if w > 100: f.text(x + 10, 109, '%d h' % v, 12.5, '#fff' if c in (BLUE, ORANGE) else INK, bold=True)
        if w > 100: f.text(x + 4, 78, t, 12.5); f.text(x + 4, 138, n, 12, SOFT)
        else: y = 146 if t == '12' else 168; f.line((x + w / 2, 120), (x + w / 2, y - 12), stroke=SOFT, sw=1); f.text(x + w / 2 + 4, y, '%s bases: %d h, %s structures' % (t, v, n), 12, SOFT, 'end')
        x += w
    f.text(40, 206, 'The three orange parts are lower bounds: 29 of the 46 structures with 11 bases hit the limit of one hour.', 12.5, SOFT); f.save()

def run28():
    # the finished run, 29 December 2026; bases: structures, CPU-hours, candidates (from its records; without tries stopped at the limit)
    D = {11: (46, 624, 0), 12: (1007, 628, 0), 13: (27468, 330, 0), 14: (643198, 151, 3), 15: (10217723, 94, 23), 16: (88006493, 63, 16), 17: (291556837, 36, 66565), 18: (235674880, 10, 86654), 19: (28493858, .5, 730)}
    f = Fig('run-28', 860, 396, 'Order 28 by number of bases')
    f.text(24, 34, 'Order 28: what costs time gives hardly any candidates', 16, bold=True)
    f.text(24, 54, 'Share of each number of bases, in the finished run.  19 stands for 19 and more.', 12.5, SOFT)
    f.text(60, 88, 'bases', 12.5, SOFT, 'middle')
    for k, (t, c) in enumerate((('structures', AQUA), ('time', BLUE), ('candidates', ORANGE))):
        x = 110 + 250 * k; f.text(x, 88, t, 13.5, bold=True); S = sum(v[k] for v in D.values()); f.line((x, 98), (x, 376), stroke=AXIS, sw=1.2)
        for i, (n, v) in enumerate(D.items()):
            y = 104 + 30 * i; q = 100 * v[k] / S; w = 2.6 * q
            if v[k]: f.rect(x + 1, y, max(1.5, w), 20, c, 3)
            f.text(x + max(1.5, w) + 8, y + 15, ('%.0f%%' % q if q >= 1 else 'under 1%') if v[k] else 'none', 12.5, INK if q >= 1 else SOFT)
    for i, n in enumerate(D): f.text(60, 119 + 30 * i, n, 13.5, INK, 'middle', bold=True)
    f.save()

def gains():
    f = Fig('speed-ups', 860, 480, 'What made the search faster, and what did not')
    f.text(24, 34, 'What helped and what did not', 16, bold=True)
    f.text(24, 54, 'Factor in time against the plain program, on the structures named (logarithmic scale).', 12.5, SOFT)
    L = [('constraint on ten bases', 26.7, 26.7, 'structures with 10 bases, order 24'), ('new solver, sparse', 7, 18, 'three of the slowest of order 27'), ('new solver, ordinary', 4, 6, 'orders 24 to 27'),
         ('rays in many bases first', 1.3, 4, 'sparse structures'), ('cube-and-conquer', 1.6, 1.6, 'above a minute'), ('sign patterns in the old solver', 1.1, 1.5, 'many bases'), ('prune partial structures', 1.08, 1.25, 'orders 20 to 24'),
         ('sign variables in the SAT problem', 1 / 2.3, 1 / 1.3, 'orders 21 and 22'), ('split on the 8-vertex gadget', .22, .3, 'one timed case'), ('build base by base', .01, .01, 'at least 100 times slower')]
    a = Axes(f, 270, 84, 340, 340, (.008, 40), (0, 1), xlog=True); a.xgrid([.01, .1, 1, 10], ['1/100', '1/10', '1', '10'])
    f.line((a.X(1), 84), (a.X(1), 424), stroke=SOFT, sw=1.5)
    for i, (t, lo, hi, w) in enumerate(L):
        y = 102 + 33 * i; c = BLUE if lo > 1 else RED; f.text(258, y + 4, t, 12.5, INK, 'end'); f.text(626, y + 4, w, 12, SOFT)
        f.line((a.X(lo), y), (a.X(hi), y), stroke=c, sw=6)
        f.dot((a.X(lo), y), 5, c); f.dot((a.X(hi), y), 5, c)
    f.text(a.X(1) + 8, 466, 'faster →', 12.5, SOFT); f.text(a.X(1) - 8, 466, '← slower', 12.5, SOFT, 'end'); f.save()

def patterns():
    f = Fig('sign-patterns', 860, 350, 'The most frequent sign patterns')
    f.text(24, 34, 'Small impossible patterns do most of the pruning', 16, bold=True)
    L = open(os.path.join(HERE, '../../experiments/sign-patterns/top10.txt')).read().split('\n')
    from lowerbound import nice
    for i in range(2):
        w = L[i].split(); n = int(w[0]); E = sorted(tuple(sorted(map(int, e.split('-')))) for e in w[2:]); T, X = split(n, E)
        P = nice(n, E, T, X, (50 + 250 * i, 75, 170, 200), seeds=range(1, 30), it=400); draw_graph(f, P, T, X, r=6.5, sw=2)
        f.text(135 + 250 * i, 318, '%d rays, %d pairs' % (n, len(E)), 12.5, SOFT, 'middle')
    f.text(560, 92, 'Share of the refutations covered by', 13, bold=True)
    for i, (t, v) in enumerate((('these two', 50), ('the first ten', 82), ('all 128 patterns', 100))):
        y = 116 + 40 * i; f.text(672, y + 14, t, 12.5, INK, 'end'); hbar(f, 682, y, 1.2 * v, 20); f.text(690 + 1.2 * v, y + 14, '%d%%' % v, 12.5)
    f.lines(560, 262, ['Neither can be drawn with right angles, so any', 'partial solution that contains one is dropped.'], size=12.5, fill=SOFT); f.save()
ALL = [cpu, sparse, order28, run28, gains, patterns]
