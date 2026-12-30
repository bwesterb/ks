"""Figures for notebook/38: all angles at once"""
from fig import *
from fractions import Fraction

def row_of_four():
    f = Fig('row-of-four', 900, 400, 'Four directions in a row'); f.text(24, 34, 'Four directions in a row: two angles fix the third', 16, bold=True)
    y = 190; X = (70, 165, 260, 355)
    for i in range(3): f.line((X[i], y), (X[i + 1], y), INK, 2)
    for x, t, c in zip(X, 'pabq', (BLUE, SOFT, SOFT, ORANGE)): f.dot((x, y), 9, c); f.text(x, y + 32, t, 16, INK, 'middle', bold=True)
    f.text(212, 130, 'each line is a right angle', 13, SOFT, 'middle')
    f.lines(48, 285, ['c(p,q) = (1 - c(p,b)) · (1 - c(a,q))', 'c = squared cosine of the angle'], size=15, dy=24)
    S = Sphere(f, 655, 215, 150, look=(1, .8, .55)); S.base(); a, b = (1, 0, 0), (0, 1, 0); t, u = math.radians(42), math.radians(38)
    p, q = (0, math.sin(t), math.cos(t)), (math.sin(u), 0, math.cos(u))
    for v, c in ((a, BLUE), (b, ORANGE)): S.circle(v, pi / 2, stroke=c, sw=1.4, dash='5 5')
    S.arc(p, q, stroke=INK, sw=3); S.arc(p, b, stroke=BLUE, sw=3); S.arc(q, a, stroke=ORANGE, sw=3)
    for v, t, c, dx, dy in ((a, 'a', SOFT, -14, 24), (b, 'b', SOFT, 14, 20), (p, 'p', BLUE, 14, -8), (q, 'q', ORANGE, -22, -6)):
        x, yy = S.xy(v); f.dot((x, yy), 7, c); f.text(x + dx, yy + dy, t, 16, INK, 'middle', bold=True)
    f.text(655, 390, 'p lies on the circle of a, q on the circle of b', 13, SOFT, 'middle'); f.save()

def three_halves():
    f = Fig('three-halves', 860, 380, 'Within 45 degrees of a whole base'); f.text(24, 34, 'No direction is within 45 degrees of all three directions of a base', 16, bold=True)
    S = Sphere(f, 215, 210, 145, look=(1, 1, 1)); S.base()
    for v, c, d in (((1, 0, 0), BLUE, BLUE2), ((0, 1, 0), ORANGE, ORANGE2), ((0, 0, 1), AQUA, AQUA2)):
        S.region(lambda p, v=v: dot(p, v) - math.sqrt(.5), fill=d); S.circle(v, pi / 4, stroke=c, sw=2); f.dot(S.xy(v), 7, c)
    f.dot(S.xy(unit((1, 1, 1))), 6, INK); x, y = S.xy(unit((1, 1, 1))); f.text(x + 15, y + 5, 'v', 15, INK, 'middle', bold=True)
    f.lines(420, 110, ['The circles only touch.  So a direction v is', 'within 45 degrees of at most one of the three', '(or exactly between two of them).'], size=14, dy=21)
    f.lines(420, 200, ['If the graph forces v to be near x, near y', 'and near z, it is not embeddable.'], size=14, dy=21, bold=True)
    f.lines(420, 265, ['"Near" follows from steps such as: a, b at a right', 'angle, v near a, so v is far from b.'], size=13, dy=20, fill=SOFT); f.save()

GROUPS = (('11 bases,', '29 rays', 232), ('made to survive', 'another test', 19), ('16 to 18 bases,', '26 and 27 rays', 200), ('order 28, satisfy', 'the linear equations', 43), ('real systems', '(must survive)', 50))
TESTS = (('one ray, one base', (232, 11, 26, 29, 0)), ('linear equations with 1/9', (232, 19, 200, 0, 0)), ('three halves', (232, 16, 60, 14, 0)), ('intervals, 2 moves', (232, 18, 43, 0, 0)), ('intervals, 5 moves', (232, 19, 200, 43, 0)), ('one split, no bounds', (232, 19, 189, 28, 0)))
def which_test():
    f = Fig('which-test', 900, 440, 'Which test excludes which graphs'); f.text(24, 34, 'Intervals with all bounds exclude all graphs we had; one split comes close without them', 16, bold=True)
    X = lambda j: 230 + 131 * j; Y = lambda i: 116 + 50 * i
    for j, (a, b, n) in enumerate(GROUPS): f.text(X(j) + 62, 66, a, 12.5, INK, 'middle'); f.text(X(j) + 62, 82, b, 12.5, INK, 'middle'); f.text(X(j) + 62, 100, '%d graphs' % n, 12, SOFT, 'middle')
    for i, (t, r) in enumerate(TESTS):
        f.text(24, Y(i) + 28, t, 13.5, INK, bold=i == 4)
        for j, k in enumerate(r):
            n = GROUPS[j][2]; f.rect(X(j), Y(i), 125, 44, '#f3f3f3', 4)
            if k: f.rect(X(j), Y(i), 125 * k / n, 44, BLUE2 if k < n else BLUE3, 4)
            f.text(X(j) + 62, Y(i) + 28, 'all' if k == n else 'none' if not k else '%d' % k, 14, INK, 'middle', bold=k == n)
    f.save()

def ten_on_25():
    M = V = None; V, T = [], []
    for l in open(os.path.join(HERE, '../../experiments/forcing-a-zero/ten-on-25.txt')):
        if l.startswith('# field'): t = float(l.split('t =')[1].split(',')[0])
        elif l.startswith('ray'): V.append(unit([sum(float(Fraction(c)) * t ** i for i, c in enumerate(p.split())) for p in l.split('|')[1:]]))
        elif l.startswith('base'): T.append(tuple(map(int, l.split()[1:])))
    assert len(V) == 26 and len(T) == 10; f = Fig('ten-on-25', 900, 520, 'Ten bases on 25 directions that force a 0'); f.text(24, 34, 'Ten bases on 25 directions: v can never be 1', 16, bold=True)
    cx, cy, R = 300, 280, 215; f.dot((cx, cy), R, '#fafafa', AXIS, 1.2); up = [tuple(-x for x in v) if v[2] < -1e-9 else v for v in V]; P = [(cx + R * v[0], cy - R * v[1]) for v in up]
    on = [abs(v[2]) < 1e-9 for v in V]; tb = [any(on[r] for r in b) for b in T]; assert sum(tb) == 6
    for b, k in zip(T, tb):
        for i in range(3):
            a, c = V[b[i]], V[b[i - 1]]; a = tuple(-x for x in a) if a[2] < -1e-9 else a; c = tuple(-x for x in c) if c[2] < -1e-9 else c
            if abs(a[2]) < 1e-9 and dot(a, V[0]) == 0 and a[0] * c[0] + a[1] * c[1] < 0: a = tuple(-x for x in a)
            f.line((cx + R * a[0], cy - R * a[1]), (cx + R * c[0], cy - R * c[1]), BLUE if k else ORANGE, 1.6, op=.75)
    for i, p in enumerate(P):
        if on[i]: f.dot((2 * cx - p[0], 2 * cy - p[1]), 5, '#fff', INK, 1.3)
        f.dot(p, 9 if i == 0 else 5.5, RED if i == 0 else INK)
    f.text(cx + 14, cy - 12, 'v', 17, INK, bold=True)
    f.key(560, 120, [('line', BLUE, 'six bases with a direction at a right angle to v'), ('line', ORANGE, 'four bases without one')])
    f.lines(560, 190, ['Seen from above: v in the middle, the directions', 'at a right angle to v on the edge (open circle:', 'the other end of the same line).'], size=13, dy=19, fill=SOFT)
    f.lines(560, 275, ['In a real system a direction in one or two bases', 'leaves at least five bases without a neighbour.', 'Here only four.  So this set cannot be what', 'forces a direction in a system with 12 bases.'], size=13.5, dy=20); f.save()

CHAIN = 'F 0 5, N 0 6, F 6 27, N 6 26, F 6 9, N 6 8, F 6 14, N 6 10, F 6 26, N 6 27, F 6 0, N 0 5'      # first chain of graph 19 in lean-structure/Interval/Crit.lean
def near_far():
    f = Fig('near-far', 900, 300, 'A chain of near and far'); f.text(24, 34, 'If ray 0 is far from ray 5, then it is near ray 5.  So it is near.', 16, bold=True)
    C = [c.split() for c in CHAIN.split(', ')]
    for i, (k, a, b) in enumerate(C):
        r, j = divmod(i, 6); x, y = 24 + 146 * j, 80 + 95 * r; near = k == 'N'; end = i in (0, 11)
        f.rect(x, y, 112, 40, BLUE2 if near else '#f0f0f0', 6, ORANGE if end else BLUE if near else AXIS, 2.5 if end else 1.2); f.text(x + 56, y + 25, '%s %s %s' % (a, 'near' if near else 'far from', b), 13.5, INK, 'middle', bold=end)
        if j < 5: f.arrow((x + 114, y + 20), (x + 143, y + 20), INK, 1.5)
        elif r == 0: f.poly([(x + 56, y + 42), (x + 56, y + 66), (80, y + 66)], stroke=INK, sw=1.5); f.arrow((80, y + 66), (80, y + 92), INK, 1.5)
    f.lines(24, 252, ['near: at most 45 degrees, far: at least 45.  From near to far: the two others are at a right angle.', 'From far to near: they share a base whose third ray is at a right angle to the first.'], size=13, dy=20, fill=SOFT); f.save()

def one_split():
    f = Fig('one-split', 900, 400, 'One case distinction'); f.text(24, 34, 'Near or far?  If both are impossible, the graph has no position in space', 16, bold=True)
    S = Sphere(f, 190, 225, 145, look=(.15, .1, 1)); S.base(); y = (0, 0, 1); S.region(lambda p: abs(p[2]) - math.sqrt(.5), fill=BLUE2); S.circle(y, pi / 4, stroke=BLUE, sw=2)
    a, b = math.radians(28), math.radians(68); u, w = (math.sin(a), 0, math.cos(a)), (math.sin(b) * .85, -math.sin(b) * math.sqrt(1 - .85 ** 2), math.cos(b))
    for v, c, t in ((y, INK, 'y'), (u, BLUE, 'u?'), (w, ORANGE, 'u?')): p = S.xy(v); f.dot(p, 7, c); f.text(p[0] - 14, p[1] - 10, t, 15, c, 'middle', bold=True)
    for k, (c, t, L) in enumerate(((BLUE, 'near: at most 45 degrees', 'c(u,y) between 1/2 and 1'), (ORANGE, 'far: at least 45 degrees', 'c(u,y) between 0 and 1/2'))):
        Y = 80 + 130 * k; f.arrow((345, 215), (415, Y + 45), INK, 1.6); f.rect(420, Y, 230, 90, '#fafafa', 6, c, 1.8); f.text(436, Y + 28, t, 14, INK, bold=True); f.text(436, Y + 50, L, 13, INK); f.text(436, Y + 72, 'shrink all the intervals', 13, SOFT)
        f.arrow((652, Y + 45), (700, Y + 45), INK, 1.6); f.rect(705, Y, 170, 90, RED2 if 'RED2' in globals() else '#fdecea', 6, RED, 1.8); f.text(790, Y + 40, 'an interval', 14, INK, 'middle', bold=True); f.text(790, Y + 60, 'becomes empty', 14, INK, 'middle', bold=True)
    f.text(420, 345, 'Used: base sums, right angles, four in a row.  No bound from colourings.', 13, SOFT); f.save()

ALL = [one_split, near_far, row_of_four, three_halves, which_test, ten_on_25]
