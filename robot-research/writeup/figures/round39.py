"""Figures for notebook/39: rings of five"""
from fig import *

def ring_sum():
    f = Fig('ring-sum', 900, 400, 'A ring of five right angles'); f.text(24, 34, 'In a ring of five right angles, the five other numbers add up to at most 2', 16, bold=True)
    P = [(190 + 125 * math.sin(2 * pi * i / 5), 215 - 125 * math.cos(2 * pi * i / 5)) for i in range(5)]
    for i in range(5): f.line(P[i], P[(i + 2) % 5], ORANGE, 2, dash='6 5')
    for i in range(5): f.line(P[i], P[(i + 1) % 5], INK, 2.5)
    for i in range(5): f.dot(P[i], 8, BLUE); f.text(190 + 150 * math.sin(2 * pi * i / 5), 220 - 150 * math.cos(2 * pi * i / 5), str(i), 15, INK, 'middle', bold=True)
    f.key(380, 85, [('line', INK, 'right angle: the squared cosine c is 0'), ('line', ORANGE, 'the five other pairs')])
    f.lines(380, 160, ['c02 + c13 + c24 + c30 + c41  =  2 - c30 (1 - c24 - c41)'], size=15, bold=True)
    f.lines(380, 195, ['c24 and c41 belong to ray 4 and the right angle 1, 2,', 'so together they are at most 1.  The sum is at most 2.'], size=13.5, dy=20)
    f.lines(380, 262, ['Without this rule, 1/2 for each of the five would be allowed:', '2.5 in total.  In space the sum lies between 1.91 and 2.', 'Three colours (c = 1 for equal colours) always give exactly 2.'], size=13, dy=20, fill=SOFT); f.save()

NAMES = (('11 bases, 29 rays', 209, 232), ('made to survive another test', 12, 19), ('16 to 18 bases, 26 and 27 rays', 179, 200), ('order 28, hardest for linear rules', 0, 43), ('real systems (must survive)', 0, 0))
TOTAL = (232, 19, 200, 43, 50)
def ring_test():
    f = Fig('five-ring-test', 900, 350, 'What the ring of five adds'); f.text(24, 34, 'Rings of five exclude every graph that the two older linear rules leave', 16, bold=True)
    for i, ((t, a, b), n) in enumerate(zip(NAMES, TOTAL)):
        y = 70 + 46 * i; f.text(24, y + 20, t, 13.5); f.rect(290, y, 420, 30, '#f3f3f3', 4)
        if b: f.rect(290, y, 420 * b / n, 30, ORANGE2, 4)
        if a: f.rect(290, y, 420 * a / n, 30, BLUE3, 4)
        f.text(724, y + 20, '%d, then %d of %d' % (a, b, n) if b else 'none of %d' % n, 13.5, INK, bold=True)
    f.rect(290, 312, 16, 14, BLUE3, 2); f.text(312, 324, 'base sums and right angles', 13); f.rect(500, 312, 16, 14, ORANGE2, 2); f.text(522, 324, 'with rings of five', 13); f.save()

def twelve_rays():
    f = Fig('twelve-rays', 860, 440, 'The smallest graph this test excludes'); f.text(24, 34, 'The smallest graph this test excludes: 12 rays, 6 bases', 16, bold=True)
    n, E = g6('K?bB@_WiciIS'); T = triangles(n, E); P = fit(layout(n, E, T, seed=4, it=4000), 40, 65, 430, 345); draw_graph(f, P, T, split(n, E)[1], r=8)
    assert len(T) == 6 and len(E) == 21
    f.key(520, 110, [('box', BLUE2, 'a base: three rays, all at right angles'), ('line', AQUA, 'a right angle outside the bases')])
    f.lines(520, 190, ['It has a colouring with 0 and 1, but none with', 'three colours.  Its certificate: 15 base sums and', '4 rings of five, with multipliers 1 and 2.'], size=13.5, dy=21)
    f.lines(520, 280, ['Without a ring of four there is none with fewer', 'rays, and no other with 12.'], size=13.5, dy=21, fill=SOFT); f.save()

ALL = [ring_sum, ring_test, twelve_rays]
