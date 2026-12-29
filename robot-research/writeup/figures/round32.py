"""Figures for notebook/32: cutting at one ray, covering a cap, extra pairs, one loose base"""
from fig import *

def cut_at_a_ray():
    f = Fig('cut-at-a-ray', 900, 380, 'Leave out the bases through one ray'); f.text(24, 34, 'Leave out every base through v: in the rest v is always 0', 16, bold=True)
    tri = lambda P, c, w, d=None: f.poly(P, close=True, fill=c, stroke=w, sw=1.8, dash=d)
    def draw(X, cut):
        v = (X + 120, 200); H = []
        for k in range(3):
            a = 90 + 120 * k; P = [(v[0] + 62 * math.cos(math.radians(a + s)), v[1] - 62 * math.sin(math.radians(a + s))) for s in (-26, 26)]; tri([v] + P, '#fafafa' if cut else BLUE2, AXIS if cut else BLUE, '5 4' if cut else None); H += P
        O = []
        for i, (x, y) in enumerate(((X + 268, 104), (X + 330, 176), (X + 330, 252), (X + 262, 306))):
            P = [(x + 24 * math.cos(math.radians(t + 25 * i)), y - 24 * math.sin(math.radians(t + 25 * i))) for t in (90, 210, 330)]; tri(P, BLUE2, BLUE); O.append(P)
        for h, (i, j) in zip((H[0], H[5], H[5], H[4]), ((0, 1), (1, 1), (2, 1), (3, 1))): f.line(h, O[i][j], AXIS if cut else AQUA, 1.6, dash='4 4' if cut else None)
        for a, b in (((0, 2), (1, 0)), ((1, 2), (2, 2)), ((2, 1), (3, 0))): f.line(O[a[0]][a[1]], O[b[0]][b[1]], AQUA, 1.8)
        for p in H: f.dot(p, 5, AXIS if cut else INK)
        for P in O:
            for p in P: f.dot(p, 5)
        f.dot(v, 9, '#fff' if cut else ORANGE, INK if cut else '#fff', 2); f.text(v[0], v[1] + 28, 'v = 0' if cut else 'v', 14, INK, 'middle', bold=True)
    draw(20, False); draw(470, True); f.arrow((410, 200), (470, 200), INK, 2, 9)
    f.text(24, 362, 'Why: if v could be 1 on the right, that single 1 would serve all bases through v, and the whole system would have a colouring.', 13); f.save()

def cap_cover():
    f = Fig('cap-cover', 900, 440, 'Forcing a 0 is covering a cap'); f.text(24, 34, 'If v is always 0, the bases have to cover the cap round v', 16, bold=True)
    v = (0, 0, 1); S = Sphere(f, 220, 236, 160, look=(.55, -.35, 1), up=(0, 1, 0)); S.base()
    B = (unit((1, .25, .95)), None, None); b2 = unit(cross(B[0], (.2, 1, .1))); B = (B[0], b2, cross(B[0], b2))
    S.region(lambda p: dot(p, v) - math.sqrt(.5), fill='#fff1ea')
    S.region(lambda p: .5 - max(dot(p, b) ** 2 for b in B), fill=BLUE3, op=.75)
    S.circle(v, pi / 4, stroke=ORANGE, sw=2.2)
    q = S.xy(v); f.dot(q, 7, ORANGE); f.text(q[0] + 11, q[1] - 7, 'v', 16, INK, bold=True)
    for b in B:
        b = b if S.z(b) > 0 else tuple(-x for x in b); f.dot(S.xy(b), 6, BLUE)
    f.lines(24, 420, ['Orange: directions within 45° of v.  Blue: the part taken care of by one base (blue dots).'], size=12.5)
    X, Y, W = 500, 100, 330; f.text(X, 76, 'Part of the cap left open, best found', 14, bold=True)
    for i, (k, u, t) in enumerate(((7, 7.1, '7.1%'), (8, 2.1, '2.1%'), (9, .012, '0.01%'), (10, 0, '0: ten bases of Peres'))):
        y = Y + 58 * i; f.text(X, y + 23, '%d bases' % k, 14); f.rect(X + 80, y, max(2, u / 7.5 * W * .72), 34, BLUE2 if k < 9 else AQUA2, 4, BLUE if k < 9 else AQUA); f.text(X + 80 + max(2, u / 7.5 * W * .72) + 10, y + 23, t, 14, INK, bold=True)
    f.lines(X, 356, ['Numerical.  If eight can never do it, a 0 takes nine bases,', 'and with 11 bases no ray lies in three of them.'], size=13.5, dy=20); f.save()

def extra_pairs():
    f = Fig('extra-pairs', 900, 250, 'How many extra right angles are needed'); f.text(24, 34, 'Four bow-ties and three loose bases: extra right angles', 16, bold=True)
    X = lambda e: 60 + 17 * (e - 0); y = 120
    f.rect(X(0), y, X(27) - X(0), 34, RED2, 0); f.rect(X(27), y, X(43) - X(27), 34, BLUE2, 0); f.rect(X(43), y, X(46) - X(43), 34, RED2, 0)
    for e in range(0, 47, 5): f.line((X(e), y + 34), (X(e), y + 40), AXIS); f.text(X(e), y + 56, e, 12, SOFT, 'middle')
    for e, t, h in ((14, ['14: counting', 'on the graph'], 62), (27, ['27: greedy rule', 'and minimality'], 62), (43, ['43: at most', 'in space'], 62)): f.line((X(e), y - 14), (X(e), y + 34), INK, 1.8); f.lines(X(e), y - 38, t, dy=16, size=12.5, anchor='middle')
    f.text((X(27) + X(43)) / 2, y + 22, 'still possible', 13.5, INK, 'middle', bold=True); f.text(X(7), y + 22, 'too few', 13.5, INK, 'middle')
    f.line((X(22), y), (X(22), y + 34), ORANGE, 2.4); f.text(24, 218, 'Orange: 22 is what fits without a coincidence.  So such a system exists only if at least five right angles come for free.', 13); f.save()

def one_loose_base():
    f = Fig('score-of-a-loose-base', 900, 300, 'The score of a loose base'); f.text(24, 34, 'From three loose bases to one: the score of a base for one colouring', 16, bold=True)
    for i, (s, dead, t) in enumerate((('0', (), 'g can still be 1'), ('¼', (0,), 'only g is blocked'), ('½', (0, 1), 'g and one more'), ('1', (0, 1, 2), 'all three'))):
        X = 120 + 220 * i; P = [(X + 46 * math.cos(math.radians(a)), 142 - 46 * math.sin(math.radians(a))) for a in (90, 210, 330)]; f.poly(P, close=True, fill=BLUE2, stroke=BLUE, sw=2)
        for k, p in enumerate(P):
            f.dot(p, 9, ORANGE if k == 0 and not dead else '#fff', INK, 1.6)
            if k in dead: f.cross(p, 6)
        f.text(P[0][0] + 15, P[0][1] + 4, 'g', 15, INK, bold=True, italic=True); f.text(X, 206, t, 13, SOFT, 'middle'); f.text(X, 240, s, 22, INK, 'middle', bold=True)
    f.text(24, 280, 'g has no right angle to another loose base.  If three loose bases block a colouring, their scores add up to at least 1.', 13); f.save()

ALL = [cut_at_a_ray, cap_cover, extra_pairs, one_loose_base]
