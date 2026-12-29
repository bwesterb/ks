"""Figures for notebook/36: the cap rule"""
import os
from fig import *

def ck():
    L = [l.split() for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../experiments/local-minimality/ck31.txt')) if l.strip()]; d = math.sqrt(int(L[0][0]))
    V = [unit(tuple(int(a[i]) + int(a[i + 1]) * d for i in (0, 2, 4))) for a in L[1:]]; n = len(V); O = lambda a, b: abs(dot(V[a], V[b])) < 1e-9
    return V, [(a, b, c) for a in range(n) for b in range(a + 1, n) if O(a, b) for c in range(b + 1, n) if O(a, c) and O(b, c)]

def cap_rule():
    f = Fig('cap-rule', 900, 420, 'The cap rule'); f.text(24, 34, 'In the circle of a ray v some base must fail everywhere, though v has the 1', 16, bold=True)
    V, T = ck(); v = 3; B = [t for t in T if v not in t]; C = [BLUE2, AQUA2, ORANGE2, '#ece4fa', '#fdf1c9', '#d5e8c8', '#f7d6e0', '#cfe3ee', '#e8dcc8', '#dfe0f5', '#c9efe6', '#f3e3ff', '#ffe3cf', '#dcefb9', '#e3e3e3', '#cddafd', '#fbd3c8']
    up = (0, 0, 1) if abs(V[v][2]) < .9 else (0, 1, 0)
    for cx, inside in ((210, False), (640, True)):
        r = 140 if not inside else 226; S = Sphere(f, cx, 212, 140 if not inside else 220, look=tuple(a + b for a, b in zip(V[v], (.5, .35, .2))) if not inside else V[v], up=up)
        cap = lambda p: dot(p, V[v]) - math.sqrt(.5)
        if not inside:
            S.base(); S.region(cap, step=2, fill=BLUE2, stroke=BLUE, sw=1.6)
            for q in V:
                w = q if S.z(q) > 0 else tuple(-a for a in q); f.dot(S.xy(w), 3.6, '#fff', INK, 1)
            f.dot(S.xy(V[v]), 6, ORANGE, INK, 1.2); x, y = S.xy(V[v]); f.text(x + 10, y - 8, 'v', 15, INK, bold=True)
        else:
            for t, c in zip(B, C): S.region(lambda p, t=t: min(cap(p), *(math.sqrt(.5) - abs(dot(p, V[x])) for x in t)), step=1.6, fill=c, stroke='#666', sw=.8)
            S.circle(V[v], pi / 4, stroke=BLUE, sw=2); f.dot(S.xy(V[v]), 6, ORANGE, INK, 1.2)
    f.text(210, 388, 'the circle of v: 29.29% of the directions', 13.5, INK, 'middle'); f.text(640, 388, 'the same circle in Conway-Kochen: each colour is a base that fails', 13.5, INK, 'middle'); f.save()

LISTS = [('25 rays, all 31', 31, 0), ('26 rays, all 1067', 968, 99), ('27 rays, all 524', 423, 101), ('28 rays, 200 of 153,991', 169, 31), ('29 rays, 15 graphs, 11 bases', 15, 0)]
def cap_lists():
    f = Fig('cap-lists', 860, 270, 'What the cap rule excludes'); f.text(24, 34, 'Graphs without a colouring: excluded by the cap rule with two numbers', 16, bold=True)
    for i, (t, a, b) in enumerate(LISTS):
        y = 58 + 34 * i; w = 480; k = w * a / (a + b); f.text(260, y + 18, t, 13.5, INK, 'end'); f.rect(272, y, k, 25, AQUA, 2)
        if b: f.rect(272 + k, y, w - k, 25, ORANGE2, 2)
        f.text(280, y + 17, a, 13, '#fff', bold=True); f.text(764, y + 18, '%d%%' % round(100 * a / (a + b)), 13, INK)
        if b: f.text(272 + w - 8, y + 17, b, 13, INK, 'end')
    f.key(272, 252, [('box', AQUA, 'excluded'), ('box', ORANGE2, 'passes')], horizontal=True); f.save()

def cap_scale():
    f = Fig('cap-scale', 860, 250, 'The cost of the cheapest ray'); f.text(24, 34, 'The cheapest ray of a graph: what its failures can add up to', 16, bold=True); X = lambda v: 60 + 3000 * (v - .14); y = 150
    f.rect(X(.14), y - 14, X(.29289) - X(.14), 28, AQUA2); f.rect(X(.29289), y - 14, X(.4) - X(.29289), 28, ORANGE2); f.line((X(.29289), 70), (X(.29289), 176), INK, 2); f.text(X(.29289), 62, 'needed: 29.29%', 13.5, INK, 'middle', bold=True)
    for v in (.15, .2, .25, .3, .35, .4): f.text(X(v), 196, '%d%%' % round(100 * v), 12.5, SOFT, 'middle')
    for v, t, dy, c in ((.1637, 'typical, 11 bases', -30, BLUE), (.2541, '13', -30, BLUE), (.2767, '11', -30, BLUE), (.2822, '12', -46, BLUE), (.3671, 'Conway-Kochen', -30, ORANGE), (.3726, 'Peres', -50, ORANGE)):
        f.line((X(v), y), (X(v), y + dy + 6), c, 1.4); f.dot((X(v), y), 6, c, '#fff', 1); f.text(X(v) + (8 if 'Con' in t else 0), y + dy, t, 12.5, INK, 'end' if 'Con' in t else 'middle')
    f.text(60, 226, 'Blue: 29 rays; 11, 12 and 13 are the hardest graphs found with so many bases.  Left of the line a graph is impossible.', 13, SOFT); f.save()

ALL = [cap_rule, cap_lists, cap_scale]
