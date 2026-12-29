"""Figures for notebook/30: rigidity, eleven bases with loose ones, two positions of one graph"""
from fig import *

def loose_piece():
    f = Fig('loose-piece', 900, 380, 'Why the system on 36 rays moves'); f.text(24, 34, 'The system on 36 rays: a rigid block and a piece that can move', 16, bold=True)
    f.rect(40, 70, 210, 240, PALE, 60, AXIS); f.lines(120, 180, ['rigid block', '30 rays'], size=15, bold=True, anchor='middle')
    S = [[(400, 85), (400, 155), (470, 120)], [(400, 225), (400, 295), (470, 260)]]
    for t in S: f.poly(t, close=True, fill=BLUE2, stroke=BLUE, sw=2)
    for (x, y), b in zip([p for t in S for p in t[:2]], (105, 190, 190, 275)): f.line((x, y), (232, b), ORANGE, 2.5); f.dot((232, b), 7, ORANGE)
    f.line(S[0][2], S[1][2], ORANGE, 2.5)
    for t in S:
        for p in t: f.dot(p, 7, INK)
    f.text(560, 92, 'What the loose piece has', 13.5, bold=True); f.text(560, 118, '6 rays, 2 freedoms each', 13.5); f.text(850, 118, '12', 15, BLUE, 'end', bold=True)
    f.text(560, 160, 'What holds it', 13.5, bold=True)
    for y, t, k in ((186, 'inside the two bases', 6), (210, 'to the block', 4), (234, 'between the two bases', 1)): f.text(560, y, t, 13.5); f.text(850, y, str(k), 13.5, INK, 'end')
    f.line((560, 246), (850, 246), AXIS); f.text(560, 268, 'right angles', 13.5); f.text(850, 268, '11', 15, ORANGE, 'end', bold=True)
    f.text(560, 304, 'One freedom is left.', 14, bold=True)
    f.text(24, 352, 'It can only stop a colouring in which all three orange rays of the block are 1: such a block is expensive.', 13.5); f.save()

def freedoms():
    f = Fig('freedoms', 900, 330, 'Right angles compared with what rigidity needs'); f.text(24, 34, 'Right angles more or fewer than a rigid set needs', 16, bold=True); X = lambda k: 470 + 19 * k
    for k in range(-20, 21, 5): f.line((X(k), 62), (X(k), 262), INK if k == 0 else GRID, 1.6 if k == 0 else 1); f.text(X(k), 282, '%+d' % k if k else '0', 12.5, SOFT, 'middle')
    f.text(X(-10), 306, 'too few: can move', 13, SOFT, 'middle'); f.text(X(10), 306, 'more than needed', 13, SOFT, 'middle')
    for k, t in ((-20, '11'), (-17, '12'), (-14, '13'), (-11, '14')): f.dot((X(k), 100), 13, BLUE2, BLUE, 1.5); f.text(X(k), 104.5, t, 12, INK, 'middle', bold=True)
    f.text(X(-9.6), 96, 'only the bases, 28 rays', 13); f.text(X(-9.6), 113, '(number of bases)', 12.5, SOFT)
    f.rect(X(3) - 8, 142, X(9) - X(3) + 16, 26, ORANGE2, 6, ORANGE); f.text(X(9) + 16, 160, 'candidates of order 28: 3 to 9', 13)
    f.rect(X(9) - 8, 202, X(20.6) - X(9) + 8, 26, AQUA2, 6, AQUA); f.text(X(14.5), 220, 'known systems: 9 to 34', 13, INK, 'middle'); f.arrow((X(20.4), 215), (X(21.8), 215), AQUA, 2)
    f.save()

def two_positions():
    f = Fig('two-positions', 900, 350, 'Two positions of the graph of Peres'); f.text(24, 34, 'One graph, two positions: Peres before and after changing the sign of √2', 16, bold=True); r2 = 2 ** .5
    for cx, s, h in ((215, 1, 'as Peres has it'), (625, -1, 'after the exchange')):
        cy, R = 200, 118; f.text(cx, 62, h, 14, INK, 'middle', bold=True); f.dot((cx, cy), R, '#fafafa', AXIS, 1.2)
        def ln(a, b, col, sw, t=None, dash=None):
            m = math.hypot(a, b); p = (a / m, -b / m); k = dict(dash=dash) if dash else {}
            f.line((cx - R * p[0], cy - R * p[1]), (cx + R * p[0], cy + R * p[1]), col, sw, **k)
            if t: f.text(cx + (R + 9) * p[0], cy + (R + 14) * p[1] + 4, t, 14, col, 'middle' if abs(p[0]) < .3 else 'start' if p[0] > 0 else 'end', bold=True)
        ln(1, 0, AXIS, 1.2); ln(0, 1, AXIS, 1.2); ln(-1, 1, BLUE, 3, 'a'); ln(-s * r2, 1, ORANGE, 3, 'b'); ln(1, s * r2, ORANGE, 3, 'c'); ln(1, 1, BLUE, 3, 'd')
        f.text(cx + 170, cy - 16, 'a and b:', 13.5); f.text(cx + 170, cy + 8, '9.7°' if s == 1 else '80.3°', 19, ORANGE, bold=True)
    f.text(24, 342, 'Rays in one plane.  a, d and b, c stay perpendicular.  In all of Peres every right angle survives, other angles do not.', 13.5); f.save()

def three_caps():
    f = Fig('three-caps', 900, 400, 'What it takes to stop a base'); f.text(24, 34, 'Three loose rays that stop a base e1, e2, e3', 16, bold=True)
    U = [unit(v) for v in ((0, 1, 1), (1, 0, 1), (1, 1, 0))]; s = Sphere(f, 215, 220, 160, (1, .93, 1.06)); s.base()
    s.region(lambda p: min(dot(p, u) ** 2 for u in U) - .5, fill=ORANGE, stroke='none')
    for u in U: s.circle(u, pi / 4, stroke=BLUE, sw=2); f.dot(s.xy(u), 6, BLUE)
    for v, t in (((1, 0, 0), 'e1'), ((0, 1, 0), 'e2'), ((0, 0, 1), 'e3')): p = s.xy(v); f.dot(p, 6, INK); f.text(p[0] + 9, p[1] - 8, t, 13, INK, bold=True)
    for u, t in zip(U, 'uvw'): p = s.xy(u); f.text(p[0] + 9, p[1] + 14, t, 14, BLUE, bold=True)
    f.lines(430, 90, ['u is perpendicular to e1, v to e2, w to e3.', 'If u, v, w are 1, then e1, e2, e3 are all 0.'], size=14, dy=20)
    f.lines(430, 148, ['All three are 1 only for directions less than', '45° from u, v and w: the orange part,', 'at most 2.05% of the sphere.'], size=14, dy=20)
    f.text(430, 232, 'One ray in five bases, six loose bases', 14, bold=True)
    for y, w, c, t in ((248, .272, BLUE3, 'must be stopped: at least 27.2%'), (296, .223, ORANGE2, 'can be stopped: at most 22.3%')): f.rect(430, y, 440 * w / .3, 26, c, 4); f.text(440, y + 18, t, 13.5)
    f.text(430, 354, 'So this cannot be a system.', 14, bold=True); f.save()

ALL = [loose_piece, freedoms, two_positions, three_caps]
