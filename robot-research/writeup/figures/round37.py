"""Figures for notebook/37: squeezing the case of 11 bases"""
from fig import *

def two_mates():
    f = Fig('two-mates', 900, 400, 'The polygon of a ray'); f.text(24, 34, 'The directions nearer to v than to its three neighbours: a polygon', 16, bold=True)
    for cx, A, mates, t, u in ((230, (0, 60, 120), (), 'evenly spaced: 30.98%', 'impossible: two of the three share a base with v'), (670, (0, 90, 45), (0, 90), 'two at a right angle: at least 31.78%', 'orange: the two other rays of the base')):
        cy, R = 205, 100; W = sorted(a % 180 for a in A); W = W + [a + 180 for a in W]; P = []
        for a, b in zip(W, W[1:] + [W[0] + 360]):
            m, h = math.radians((a + b) / 2), math.radians((b - a) / 2); P.append((cx + R / math.cos(h) * math.cos(m), cy - R / math.cos(h) * math.sin(m)))
        f.poly(P, close=True, fill=BLUE2, stroke=BLUE, sw=2); f.o.append('<circle cx="%d" cy="%d" r="%d" fill="none" stroke="%s" stroke-dasharray="4 4"/>' % (cx, cy, R, SOFT))
        for a in A:
            c, s = math.cos(math.radians(a)), math.sin(math.radians(a)); col = ORANGE if a in mates else INK
            f.line((cx - 138 * c, cy + 138 * s), (cx + 138 * c, cy - 138 * s), col, 1.6)
        f.dot((cx, cy), 6, ORANGE, INK, 1.2); f.text(cx + 14, cy - 12, 'v', 15, INK, bold=True); f.text(cx, 366, t, 14, INK, 'middle', bold=True); f.text(cx, 386, u, 13, SOFT, 'middle')
    f.save()

HAND = {26: .9331, 27: .9642, 28: .9954, 29: 1.0265, 30: 1.0370, 31: 1.0474}
CERT = {26: .8807, 27: .9057, 28: .9346, 29: .9740, 30: .9990, 31: 1.0240, 32: 1.0465}
def extra_31():
    f = Fig('extra-31', 860, 400, 'Three loose bases and four bow-ties'); f.text(24, 34, 'Three loose bases and four bow-ties: the most blame possible', 16, bold=True)
    a = Axes(f, 70, 60, 560, 270, (25.6, 32.4), (.86, 1.06)); a.ygrid((.9, .95, 1, 1.05), ('90%', '95%', '100%', '105%')); a.bottom(); a.xticks(range(26, 33), [str(i) for i in range(26, 33)])
    f.rect(a.X(25.6), a.Y(1), 560, a.Y(.86) - a.Y(1), AQUA2); f.line((a.X(25.6), a.Y(1)), (a.X(32.4), a.Y(1)), INK, 2); f.text(a.X(25.7), a.Y(1) - 8, 'needed: 100%', 13, INK, bold=True)
    for D, c in ((HAND, ORANGE), (CERT, BLUE)): a.plot(sorted(D.items()), col=c, dots=5)
    f.text(350, 376, 'number of extra right angles', 13, SOFT, 'middle')
    f.key(650, 110, [('line', ORANGE, 'by hand, in Lean'), ('line', BLUE, 'bow-ties counted once,'), ])
    f.text(676, 152, 'certified computation', 12.5, SOFT); f.text(650, 200, 'Below the line:', 13, INK, bold=True); f.lines(650, 220, ['impossible.  By hand up', 'to 28, by computation', 'up to 30.'], size=13, fill=INK); f.save()

# recorded seconds in the run of order 28, seconds with the new test
T11 = [(133,1.0),(1412,1.1),(688,3.4),(35,1.7),(134,.6),(226,4.1),(1251,1.8),(1626,4.9),(1649,.1),(2044,.1),(602,.3),(319,1.3),(720,48.8),(1786,164.3)]
T12 = [(154,116.0),(54,42.3),(371,307.3),(490,204.5),(537,266.2),(343,703.4),(804,1406.0),(283,71.7),(559,1499.7),(280,249.5),(887,721.6),(178,194.8),(132,147.0),(200,225.1)]
T13 = [(37,25.5),(281,248.0),(589,622.8),(573,574.5),(62,69.5),(388,547.5),(104,116.4),(318,699.9),(74,54.4),(388,418.0),(94,118.0),(45,51.1),(583,484.0),(82,126.2),(46,47.5),(84,122.7)]
def take_times():
    f = Fig('take-times', 860, 440, 'Time with and without the take-over test'); f.text(24, 34, 'Solved cases of order 28: 11 bases are almost free now, 12 and 13 are not', 16, bold=True)
    a = Axes(f, 90, 60, 540, 310, (20, 3000), (.07, 3000), xlog=True, ylog=True); v = (.1, 1, 10, 100, 1000); a.ygrid(v, ('0.1 s', '1 s', '10 s', '100 s', '1000 s')); a.bottom(); a.xticks((30, 100, 300, 1000), ('30 s', '100 s', '300 s', '1000 s'))
    f.line(a.p(20, 20), a.p(3000, 3000), SOFT, 1.5, dash='5 5'); f.text(a.X(48), a.Y(130), 'equally fast', 13, SOFT, 'middle')
    for D, c in ((T11, BLUE), (T12, ORANGE), (T13, AQUA)):
        for p in D: f.dot(a.p(*p), 6, c, '#fff', 1.2)
    f.text(360, 414, 'time in the run of order 28', 13, SOFT, 'middle'); f.text(30, 215, 'time with the test', 13, SOFT, 'middle', rot=-90)
    f.key(655, 100, [('dot', BLUE, '11 bases'), ('dot', ORANGE, '12 bases'), ('dot', AQUA, '13 bases')]); f.save()

ALL = [two_mates, extra_31, take_times]
