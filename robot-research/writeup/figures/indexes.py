"""Figures for IDEAS.md and the README files of the directories"""
from fig import *
import re
ROOT = os.path.join(HERE, '../../')

# short names of the rows of the tables in IDEAS.md: used or proved / some gain or partial / nothing
IDEAS = [
 ('Making the search faster', ['dedicated solver', 'ten-bases constraint'],
  ['rules V, B, requirements', 'rays in many bases first', 'cube-and-conquer', 'prune by library', 'sign patterns', 'shortest clause', 'two-vertex rule', 'greedy, base by base', 'two outside neighbours', 'own decisions'],
  ['small graphs up front', 'cores only', 'vertex-critical', 'pendant edges', 'lines first', 'parity labels', 'base by base', 'more symmetry', 'degree-3 rule', 'split on gadget', 'counting', 'more per failure', 'refute structures', 'shared clauses', 'pentagons', 'one neighbour apart', 'core first', 'angles in the solver']),
 ('Number of bases', ['threshold: 10 bases', 'greedy: 11 bases'], ['covering: 13?', 'flat systems', 'few bases', 'needed bases'], ['pairs that fit', 'best pure rules', 'cells and Euler', 'bow-ties', 'few rays cover']),
 ('Embeddability', ['z3, Singular, msolve', 'squared cosines', 'signs', 'products of sines', 'ring test', 'forced angles', 'three squares', 'an interval per angle', 'one near/far split', 'rings of five', 'one group', 'exact ring of five'], ['two linked rings'], []),
 ('Restricted theorems', ['no symmetry', 'over Q: 25 rays', '3-connected'], ['Q(√2)', 'odd primes'], ['list of fields']),
 ('Arguments without enumeration', [], ['degeneration', 'rule of 23', 'triangle rules', 'colouring rules', 'a loose base', 'case trees', 'three forced 1s', 'linked gaps', 'seven right angles', 'counting loose bases', 'rigid by count', 'enough to stop', 'three loose bases', 'cutting at a ray', 'a forced 0', 'pattern rule', 'taking over', 'cap rule', 'n + 33 - 3T', 'three halves', 'five untouched', 'stars of three', 'both ends', 'two choices', 'which flat ones fit', 'twelve off the planes', 'joined bases', 'rings that move axes'], ['two swaps', 'every ray at once', 'islands', 'space of bases', 'one ray, one base', 'ring and loose bases', 'theorems on lines', 'topology', 'finite fields', 'short proofs', 'fractional colouring', 'edge counts', 'tolerance', 'types: replacing', 'two apart', 'five or more triangles', 'altitudes', 'moving together', 'turning the frame', 'core of 25 rays', 'exchanging rays', 'prices of pairs', 'half a gap', 'rings of bases', 'Hall by topology', 'field of coordinates', 'larger tables', 'stresses']),
 ('Looking for a smaller system', ['7 rays outside C-K', 'with the 13: none to 29'], ['colourings left', 'hub bases', 'moving rays', 'folding', 'wedges that work'], ['counting alone', 'rebuild to the 13', 'other fields', 'cross products', 'near misses', 'surplus of pairs', 'four conflicts'])]
def ideas():
    rows = {}
    for sec, body in re.findall(r'\n([^\n]+)\n-{5,}\n(.*?)(?=\n[^\n]+\n-{5,}\n|\Z)', open(ROOT + 'IDEAS.md').read(), re.S):
        rows[sec] = len([l for l in body.split('\n') if l.startswith('| ')]) - 1
    for sec, *c in IDEAS: assert rows[sec] == sum(map(len, c)), (sec, rows[sec], sum(map(len, c)))
    f = Fig('ideas', 860, 700, 'Every idea by subject and outcome')
    f.text(24, 34, 'All %d ideas at a glance' % sum(len(x) for r in IDEAS for x in r[1:]), 16, bold=True)
    X = [154, 334, 514]; W = [170, 172, 326]; C = [(BLUE2, BLUE), (AQUA2, AQUA), ('#f0f0f0', AXIS)]
    for x, t in zip(X, ('worked: used or a result', 'some gain, or partial', 'no use for the bound')): f.text(x, 66, t, 12.5, SOFT)
    y = 80
    for sec, *cols in IDEAS:
        h = 0
        for j, items in enumerate(cols):
            x, yy = X[j], y + 8
            for t in items:
                w = 14 + 6.6 * len(t)
                if x + w > X[j] + W[j] and x > X[j]: x = X[j]; yy += 27
                f.rect(x, yy, w, 22, C[j][0], 5, C[j][1]); f.text(x + w / 2, yy + 15, t, 11.5, INK, 'middle'); x += w + 6
            if items: h = max(h, yy + 22 - y)
        ts = {'Making the search faster': ['Making the', 'search faster'], 'Restricted theorems': ['Restricted', 'theorems'], 'Arguments without enumeration': ['Without', 'enumeration'],
              'Looking for a smaller system': ['Looking for a', 'smaller system']}.get(sec, [sec])
        f.lines(24, y + 24, ts, size=12.5, bold=True); h = max(h, 20 + 17 * len(ts)) + 12; y += h; f.line((24, y), (836, y), stroke=GRID if sec != IDEAS[-1][0] else '#fff', sw=1)
    f.h = int(y + 4); f.save()

ROUNDS = [(1, 18, 18, 'first ideas'), (2, 18, 19, 'left field'), (3, 19, 19, 'ten bases, signs'), (4, 19, 19, 'Lean, sharper inequality'), (5, 19, 20, 'more left field'), (6, 20, 21, 'number of bases'), (7, 21, 21, 'reassessment, new solver'),
          (8, 22, 23, 'tolerance'), (9, 22, 22, 'known systems'), (10, 22, 22, 'near misses, cells'), (11, 22, 23, 'review, end of order 27'), (12, 23, 23, 'timing order 28'), (13, 22, 23, 'units'), (14, 25, 25, 'hubs, sparse, bow-ties'), (15, 25, 25, 'flat systems'), (16, 25, 25, 'smallest systems'), (17, 25, 25, 'motions, rule of 23'), (18, 25, 25, '35 proposals'), (19, 25, 25, 'ten worked out'), (20, 25, 26, 'Lean, other seeds'), (21, 26, 26, 'covers, types'), (22, 26, 26, 'colouring and triangle rules'), (23, 26, 26, 'sharper rules, faster solver'), (24, 26, 29, 'order 28'), (25, 28, 28, 'minimality and the sphere'), (26, 28, 28, 'what a base does'), (27, 28, 29, 'loose, angles'), (28, 29, 29, 'three forced 1s'), (29, 29, 29, 'chains, switches'), (30, 29, 29, 'rigidity, loose bases'), (31, 29, 29, 'hand proofs in Lean'), (32, 29, 29, 'forcing a 0'), (33, 29, 29, 'one mistake, pattern rule'), (34, 29, 29, 'more proofs in Lean'), (35, 29, 29, 'taking over the 1'), (36, 30, 30, 'the cap rule'), (37, 30, 30, 'squeezing 11 bases'), (38, 30, 30, 'all angles at once'), (39, 30, 30, 'rings of five'), (40, 30, 30, 'one group'), (41, 30, 30, 'thirteen structures left'), (42, 30, 30, 'nine structures left'), (43, 31, 31, 'the space of bases')]
def rounds():
    T = re.findall(r'^\| \[R(\d+)\]\[r\d+\] \| (\d+)(?: to (\d+))? \|', open(ROOT + 'IDEAS.md').read(), re.M)
    assert [(int(a), int(b), int(c or b)) for a, b, c in T] == [r[:3] for r in ROUNDS]
    f = Fig('rounds', 860, 520, 'The rounds of the notebook')
    f.h = 1056
    f.text(24, 34, 'The notebook: forty-three rounds in fourteen days', 16, bold=True); X = lambda d: 30 + 58 * (d - 18)
    for d in range(18, 33): f.line((X(d), 66), (X(d), 976), stroke=GRID)
    for d in range(18, 32): f.text(X(d) + 29, 60, '%d Dec' % d, 12.5, SOFT, 'middle')
    for i, (r, a, b, t) in enumerate(ROUNDS):
        y = 74 + 20.9 * i; f.rect(X(a) + 3, y, X(b + 1) - X(a) - 6, 19, BLUE2, 5); f.text(X(a) + 10, y + 14, 'R%d' % r, 12, bold=True)
        out = b == a; f.text(X(b + 1) + 4 if out else X(a) + 40, y + 14, t, 12, INK) if not (out and a >= 23) else f.text(X(a) - 4, y + 14, t, 12, INK, 'end')
    f.text(24, 1000, 'The bound at that time:', 13, bold=True)
    for a, b, t, c in ((18, 18.95, '25', BLUE2), (18.95, 19.07, '26', '#b4d5fb'), (19.07, 23.70, '27', BLUE3), (23.70, 29.05, '28', ORANGE2), (29.05, 32, '29', ORANGE)):
        f.rect(X(a), 1012, X(b) - X(a), 24, c, 0)
    for x, t in ((X(18.45), '25'), (X(18.95) + 12, '26'), (X(21.4), '27'), (X(26.35), '28'), (X(30), '29')): f.text(x, 1029, t, 13, INK, 'middle', bold=True)
    f.save()

def files():                                                       # data/README.md
    from collections import Counter
    from setting import gadget_xy, GT, GX
    f = Fig('graph-files', 860, 390, 'How to read the data files')
    f.text(24, 34, 'What is in the files', 16, bold=True)
    n, E = g6('GwCyS_'); T, X = split(n, E); names = dict(zip(range(8), ('q1', 'q2', 'q3', 'p1', 'p2', 'p3', 'v', 'u')))
    # match the graph6 numbering to the drawing of the gadget
    from itertools import permutations
    keys = list(gadget_xy(0, 0)); D = {frozenset(p) for t in GT for p in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2]))} | {frozenset(p) for p in GX}
    m = next(p for p in permutations(keys) if all(frozenset((p[a], p[b])) in D for a, b in E)); G = gadget_xy(130, 224, .95); P = [G[k] for k in m]
    f.text(24, 66, 'A graph: one line of text', 13, bold=True)
    draw_graph(f, P, T, X, r=11, sw=2.2)
    for v, p in enumerate(P): f.text(p[0], p[1] + 4.5, v, 12, '#fff', 'middle', bold=True)
    f.text(240, 120, 'graph6 (.g6)', 12.5, SOFT); f.text(240, 144, 'GwCyS_', 17, bold=True)
    f.text(240, 196, 'library (.txt)', 12.5, SOFT); f.lines(240, 218, ['%d %d' % (n, len(E))] + [' '.join('%d-%d' % e for e in E[i:i + 4]) for i in range(0, len(E), 4)], size=14, bold=True, dy=20)
    f.text(240, 312, 'numbers of rays and pairs, the pairs', 12.5, SOFT)
    C = Counter(int(l.split()[0]) for l in open(ROOT + 'data/library/libE.txt') if l.strip()); assert sum(C.values()) == 1655
    f.text(500, 66, 'library/libE.txt: 1655 unembeddable graphs', 13, bold=True)
    a = Axes(f, 500, 100, 330, 218, (12.4, 25.6), (0, 350)); a.ygrid([0, 100, 200, 300]); a.xticks(range(13, 26, 2)); a.bottom(); a.titles('rays in the graph', 'graphs')
    for k, v in C.items(): a.col(k, v, 18, BLUE)
    f.text(24, 378, 'Points: rays.  Lines: orthogonal pairs.  Blue triangles: bases.', 12.5, SOFT); f.save()

def codemap():                                                     # experiments/README.md
    f = Fig('experiments-map', 860, 467, 'Which experiment belongs to which step')
    f.text(24, 34, 'Where the experiments attach to the search', 16, bold=True)
    B = [('1. structures', 'triangles only', ['census-prune-cores.diff', 'criticality.diff', 'lemma.py']),
         ('2. completions', 'SAT, library', ['bulk-solver/', 'hub-base/', 'bases-constraint.diff', 'sign-patterns/', 'sparse-cubes.diff', 'richer-skeleton.diff', 'eager-obstructions.diff']),
         ('3. candidates', 'sign test, exact algebra', ['audit/ (also steps 1, 2)'])]
    for i, (h, s, L) in enumerate(B):
        x = 24 + 278 * i; f.rect(x, 58, 250, 52, BLUE2, 8, BLUE); f.text(x + 14, 80, h, 14, bold=True); f.text(x + 14, 99, s, 12, SOFT)
        if i < 2: f.arrow((x + 255, 84), (x + 274, 84))
        for j, t in enumerate(L):
            assert os.path.exists(ROOT + 'experiments/' + t.split()[0]), t
            y = 122 + 23 * j; f.rect(x + 14, y, 222, 19, PALE, 4); f.text(x + 22, y + 14, t, 12)
    f.line((24, 290), (836, 290), stroke=GRID); f.text(24, 314, 'Beside the search', 14, bold=True)
    for i, (h, L) in enumerate((('number of bases', ['ten-bases-cert.py', 'eleven-bases/', 'free-pieces/', 'flat-greedy/', 'covering/']), ('smaller systems', ['local-minimality/', 'colourings-walk/', 'minimal/']), ('limits and arithmetic', ['graph-B-hermitian.py', 'mod8-notes.txt', 'tolerance/']))):
        x = 24 + 278 * i; f.text(x + 14, 338, h, 12.5, SOFT)
        for j, t in enumerate(L):
            assert os.path.exists(ROOT + 'experiments/' + t), t
            y = 346 + 23 * j; f.rect(x + 14, y, 222, 19, PALE, 4); f.text(x + 22, y + 14, t, 12)
    f.save()

def classes():                                                     # lean-symmetry/README.md
    f = Fig('symmetry-classes', 860, 420, 'The classes of symmetric systems')
    f.text(24, 34, 'What the theorem leaves to search: the possible numbers of fixed rays', 16, bold=True)
    f.text(24, 54, 'A symmetry of prime order p on n rays: every ray is fixed or lies in an orbit of p rays.', 12.5, SOFT)
    N = range(25, 32); P = [p for p in range(2, 32) if all(p % q for q in range(2, p))]
    for j, n in enumerate(N): f.text(148 + 72 * j, 86, 'n = %d' % n, 12.5, INK, 'middle', bold=True)
    for i, p in enumerate(P):
        y = 96 + 27 * i; f.text(98, y + 16, 'p = %d' % p, 12.5, INK, 'end', bold=True)
        for j, n in enumerate(N):
            F = [k for k in range(n % p, n, p) if (3 * k <= n + 2 if p == 2 else k <= 1)]
            f.rect(114 + 72 * j, y, 68, 23, BLUE2 if F else PALE, 4)
            if F: f.text(148 + 72 * j, y + 16, '%d' % F[0] if len(F) == 1 else '%d, %d … %d' % (F[0], F[1], F[-1]), 12, INK, 'middle')
    f.lines(650, 112, ['Blue: a class to search, with', 'the number of fixed rays.', 'Grey: impossible.', '', 'p odd: at most 1 fixed ray,', 'the axis.', 'p = 2: at most (n + 2)/3, on', 'the axis and in the plane', 'orthogonal to it.', '', 'A symmetric system contains', 'one in a blue class, perhaps', 'with fewer rays.'], size=12.5); f.save()

def laststep():                                                    # lean-unembeddable/README.md
    f = Fig('lean-last-step', 860, 250, 'What the Lean proof covers')
    f.text(24, 34, 'From every system to the bound: which part is in Lean', 16, bold=True)
    B = [(24, 'Kochen-Specker systems', 'with at most 27 rays', '#f0f0f0', AXIS), (330, '1622 graphs', '31 + 1067 + 524', '#f0f0f0', AXIS), (636, 'none is embeddable', 'so no such system', BLUE2, BLUE)]
    for x, a, b, c, d in B: f.rect(x, 84, 200, 70, c, 8, d); f.text(x + 100, 114, a, 13.5, INK, 'middle', bold=True); f.text(x + 100, 136, b, 12.5, SOFT, 'middle')
    f.arrow((226, 119), (326, 119), stroke=ORANGE, sw=2.5); f.arrow((532, 119), (632, 119), stroke=BLUE, sw=2.5)
    f.text(277, 184, 'the search', 13.5, INK, 'middle', bold=True); f.lines(277, 204, ['our programs;', 'not proved in Lean'], size=12.5, fill=SOFT, anchor='middle')
    f.text(582, 184, 'certificates', 13.5, INK, 'middle', bold=True); f.lines(582, 204, ['proved in Lean', 'for each graph'], size=12.5, fill=SOFT, anchor='middle'); f.save()

def proofmap():                                                    # lean-ten-bases/README.md
    f = Fig('lean-ten-bases', 860, 420, 'How the Lean proof of ten bases is built')
    f.text(24, 34, 'The files of the proof and what each one shows', 16, bold=True)
    W, H = 148, 58
    N = {'Statement': (24, 70, 'what is proved'), 'Geometry': (190, 70, 'orthogonal frames'), 'Counting': (356, 70, 'relations that fit'), 'Core': (522, 70, 'rule and union bound'),
         'Defs': (24, 200, 'measure, threshold'), 'PairBound': (190, 200, 'two rays above t'), 'PairGen': (356, 200, 'the same, any t'), 'Zones': (522, 200, 'bound for T bases'), 'Table': (688, 200, '10 to 17 bases'),
         'ConeBound': (190, 330, 'three rays below t'), 'ConeGen': (356, 330, 'the same, any t'), 'Main': (688, 70, 'the theorems')}
    imp = {k: re.findall(r'^import TenBases\.(\w+)', open(ROOT + 'lean-ten-bases/TenBases/%s.lean' % k).read(), re.M) for k in N}
    assert {l[:-5] for l in os.listdir(ROOT + 'lean-ten-bases/TenBases') if l.endswith('.lean')} == set(N)
    def edge(a, b):
        (x, y, _), (u, v, _) = N[a], N[b]
        if (a, b) == ('PairBound', 'Main'): f.poly([(x + W / 2 + 30, y), (x + W / 2 + 30, 164), (u + 40, 164)], stroke=AXIS); f.arrow((u + 40, 164), (u + 40, v + H + 3), stroke=AXIS)
        elif (a, b) == ('ConeBound', 'Main'): f.poly([(x + W / 2, y + H), (x + W / 2, 406), (848, 406), (848, v + H / 2)], stroke=AXIS); f.arrow((848, v + H / 2), (u + W + 3, v + H / 2), stroke=AXIS)
        elif x == u: f.arrow((x + W / 2, y if v < y else y + H), (u + W / 2, v + H + 3 if v < y else v - 3), stroke=SOFT)
        elif y == v: f.arrow((x + W, y + H / 2), (u - 3, v + H / 2), stroke=SOFT)
        else: f.arrow((x + W, y + H / 2), (u - 3, v + H / 2 + (12 if v < y else -12)), stroke=SOFT)
    for b, L in imp.items():
        for a in L: edge(a, b)
    for k, (x, y, t) in N.items():
        f.rect(x, y, W, H, ORANGE2 if k == 'Statement' else BLUE2, 7, ORANGE if k == 'Statement' else BLUE)
        f.text(x + 11, y + 24, k, 13.5, bold=True); f.text(x + 11, y + 43, t, 11.5, SOFT)
    f.text(522, 350, 'Orange: definitions and statements.', 12.5, SOFT); f.text(522, 369, 'The rest is proof.', 12.5, SOFT); f.text(522, 388, 'An arrow means "is used by".', 12.5, SOFT); f.save()

SMALL = {3: ['012'], 5: ['014 234'], 6: ['012 345'], 7: ['016 236 456', '015 236 456'], 8: ['012 347 567'],
         9: ['012 345 678', '016 237 468 578', '016 237 458 678', '017 238 458 678', '018 238 458 678']}
def small():                                                       # search/README.md
    f = Fig('small-structures', 860, 400, 'All basis structures with at most nine rays')
    f.text(24, 34, 'Step 1 on a small scale: all basis structures with at most nine rays', 16, bold=True)
    L = [(n, s) for n in SMALL for s in SMALL[n]]
    for i, (n, s) in enumerate(L):
        x, y = 24 + 137 * (i % 6), 58 + 158 * (i // 6); T = [tuple(map(int, t)) for t in s.split()]
        E = sorted({p for a, b, c in T for p in ((a, b), (a, c), (b, c))}); assert len({v for t in T for v in t}) == n and len(triangles(n, E)) == len(T)
        assert all(len({c for c in range(n) if {tuple(sorted((a, c))), tuple(sorted((b, c)))} <= set(E)}) <= 1 for a in range(n) for b in range(a))
        f.rect(x, y, 127, 148, PALE, 8); f.text(x + 10, y + 19, '%d rays' % n, 12, SOFT)
        comp = []                                  # connected parts are drawn side by side
        for t in T:
            hit = [c for c in comp if c & set(t)]; comp = [c for c in comp if c not in hit] + [set(t).union(*hit)]
        P = [None] * n; comp.sort(key=len); h = 104 / len(comp)
        for q, c in enumerate(comp):
            ix = sorted(c); F = [(ix.index(a), ix.index(b)) for a, b in E if a in c]; k = .36 if len(ix) == 3 else 1
            L2 = layout(len(ix), F, [tuple(ix.index(v) for v in t) for t in T if t[0] in c], seed=4, it=900)
            for v, p in zip(ix, fit(L2, x + 63.5 - 48 * k, y + 30 + h * q + 4, 96 * k, h - (14 if len(comp) == 3 else 8))): P[v] = p
        draw_graph(f, P, T, [], r=4.5)
    x = 24 + 137 * 5 
    f.lines(x + 4, 236, ['No structure', 'has 4 rays.', '', '10 rays: 4', '11 rays: 9', '17 rays: 310', '27 rays:', '425,593,323'], size=12.5)
    f.text(24, 388, 'Each triangle is a base.  Two bases share at most one ray, and there is no four-cycle.  Step 2 adds single pairs to these.', 12.5, SOFT); f.save()
ALL = [ideas, rounds, files, codemap, classes, laststep, proofmap, small]
