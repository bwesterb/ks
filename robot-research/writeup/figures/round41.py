"""Figures for notebook/41: thirteen structures left"""
from fig import *

# the 18 ways to put 11 bases on 29 rays so that no two bases share two rays (data: lists of round 25), without the loose bases
S18 = ['0,1,2 0,3,4 0,5,6 0,7,8 0,9,10', '0,1,2 0,3,4 0,5,6 0,7,8 1,9,10', '0,1,2 0,3,4 0,5,6 0,7,8 9,10,11 9,12,13', '0,1,2 0,3,4 0,5,6 1,7,8 1,9,10', '0,1,2 0,3,4 0,5,6 7,8,9 7,10,11 7,12,13',
       '0,1,2 0,3,4 0,5,6 1,7,8 2,9,10', '0,1,2 0,3,4 0,5,6 1,7,8 3,9,10', '0,1,2 0,3,4 0,5,6 1,7,8 7,9,10', '0,1,2 0,3,4 0,5,6 1,7,8 9,10,11 9,12,13', '0,1,2 0,3,4 0,5,6 7,8,9 7,10,11 8,12,13', '0,1,2 0,3,4 0,5,6 7,8,9 7,10,11 12,13,14 12,15,16',
       '0,1,2 0,3,4 1,5,6 2,7,8 3,9,10', '0,1,2 0,3,4 1,5,6 2,7,8 9,10,11 9,12,13', '0,1,2 0,3,4 1,5,6 3,7,8 5,9,10', '0,1,2 0,3,4 1,5,6 3,7,8 9,10,11 9,12,13', '0,1,2 0,3,4 1,5,6 7,8,9 7,10,11 8,12,13', '0,1,2 0,3,4 5,6,7 5,8,9 10,11,12 10,13,14 1,15,16', '0,1,2 0,3,4 5,6,7 5,8,9 10,11,12 10,13,14 15,16,17 15,18,19']
WHY = {0: 'round 31', 1: '019', 2: '019', 3: '023b', 4: '023'}
def comps(T):
    C = []
    for t in T:
        hit = [c for c in C if any(set(t) & set(u) for u in c)]; new = [t] + [u for c in hit for u in c]; C = [c for c in C if c not in hit] + [new]
    return C
def eighteen(name='eighteen-structures', WHY=WHY):
    k = len(WHY); f = Fig(name, 940, 640, 'Eleven bases on 29 rays: 18 structures, %d open' % (18 - k)); f.text(24, 34, 'Eleven bases on 29 rays: 18 ways to share rays; %d are excluded, %d are open' % (k, 18 - k), 16, bold=True)
    f.key(24, 60, [('dot', BLUE, 'a base')]); f.dot((110, 56), 4.5, ORANGE); f.text(120, 60, 'a ray in two or more bases', 12.5, SOFT); f.rect(300, 50, 11, 11, '#d8dde3', 2); f.text(317, 60, 'a loose base', 12.5, SOFT)
    for i, s in enumerate(S18):
        T = [tuple(map(int, t.split(','))) for t in s.split()]; x, y = 24 + 150 * (i % 6), 78 + 184 * (i // 6); out = i in WHY; r = {}
        for t in T:
            for v in t: r[v] = r.get(v, 0) + 1
        assert sum(k - 1 for k in r.values()) + (29 - 3 * 11) == 0 and len(T) <= 8
        f.rect(x, y, 142, 174, '#f3f3f3' if out else '#fff', 8, GRID if out else BLUE, 1 if out else 1.6)
        C = sorted(comps(T), key=len, reverse=True); w = [len(c) ** .8 for c in C]; rows = [[C[0]], C[1:]] if len(C) in (2, 3) and len(C[0]) > 2 else [C[:2], C[2:]] if len(C) > 2 else [C]; rows = [q for q in rows if q]; H = [max(len(c) for c in q) ** .7 for q in rows]; yy = y + 14
        for q, h in zip(rows, H):
            hh = 116 * h / sum(H); ww = 122 / len(q)
            for j, c in enumerate(q):
                sh = sorted({v for t in c for v in t if r[v] > 1}); n = len(c); E = [(k, n + sh.index(v)) for k, t in enumerate(c) for v in t if v in sh]
                P = layout(n + len(sh), E, seed=3); P = fit(P, x + 10 + ww * j + 8, yy + 9, ww - 16, hh - 22)
                for a, b in E: f.line(P[a], P[b], '#b9bfc6' if out else INK, 1.4)
                for k in range(n): f.dot(P[k], 6.5, '#b9c9dc' if out else BLUE)
                for k in range(n, n + len(sh)): f.dot(P[k], 4.5, '#e6c9ae' if out else ORANGE)
            yy += hh
        L = 11 - len(T)
        for k in range(L): f.rect(x + 12 + 15 * k, y + 136, 11, 11, '#d8dde3', 2)
        f.text(x + 130, y + 166, 'excluded: ' + WHY[i] if out else 'open', 12, RED if out else BLUE, 'end', bold=not out)
    assert len(S18) == 18; f.save()

def quarter_turns():
    f = Fig('quarter-turns', 930, 430, 'Only four positions for a loose base'); f.text(24, 34, 'A loose base that meets all three pairs of leaves of v: four positions, quarter turns of each other', 16, bold=True)
    c = (1/2, 1/3, 1/6); M = [math.sqrt(x) for x in c]; v = M; e1 = unit(cross(v, (0, 0, 1))); e2 = cross(v, e1)
    P = [(dot(b, e1) / dot(b, v), dot(b, e2) / dot(b, v)) for b in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    for i in range(3): assert abs(P[i][0] * P[i-1][0] + P[i][1] * P[i-1][1] + 1) < 1e-9
    COL = (BLUE, ORANGE, AQUA)
    def view(cx, cy, s, q, big=True):
        R = 2.45 * s
        for p, col in zip(P, COL):
            a = math.atan2(p[1], p[0])
            for d in (0, pi / 2): u = (math.cos(a + d) * R, math.sin(a + d) * R); f.line((cx - u[0], cy + u[1]), (cx + u[0], cy - u[1]), col, 1.3 if big else 1, dash=None if d == 0 else '5 4', op=.75)
        for k in q:
            X = [(p[0] * math.cos(k * pi / 2) - p[1] * math.sin(k * pi / 2), p[0] * math.sin(k * pi / 2) + p[1] * math.cos(k * pi / 2)) for p in P]; X = [(cx + s * a, cy - s * b) for a, b in X]
            f.poly(X, close=True, stroke=INK, sw=1.8, fill='#00000010')
            for z, col in zip(X, COL): f.dot(z, 6 if big else 4.5, col)
        f.dot((cx, cy), 6 if big else 4.5, INK)
    view(200, 235, 62, [0]); f.text(210, 228, 'v', 15, INK, bold=True)
    f.text(200, 412, 'seen from v', 13, SOFT, 'middle')
    f.lines(385, 78, ['v lies in three bases: three pairs of lines, one', 'colour each, one solid and one dashed.', 'A loose base (triangle) has one ray above each', 'pair.  Its three rays are at right angles to each', 'other, and that fixes how far out they are.'], size=13.5, dy=20)
    f.lines(385, 192, ['So a quarter turn about v is the only freedom:'], size=13.5, bold=True)
    for k in range(4): view(450 + 118 * k, 285, 22, [k], False); f.text(450 + 118 * k, 362, ('start', '90°', '180°', '270°')[k], 13, SOFT, 'middle')
    f.lines(385, 392, ['If three such bases also have a right angle with each other, the', 'squared cosines with v must be 1/2, 1/3 and 1/6 (drawn here).'], size=13.5, dy=20, fill=SOFT); f.save()

def extra_window():
    f = Fig('extra-window', 900, 330, 'How many extra right angles are possible'); f.text(24, 34, 'Three loose bases and four bow-ties: how many extra right angles are possible?', 16, bold=True)
    R = (('round 32', 14, 43, 'graph rules'), ('round 37', 29, 43, 'two neighbours at a right angle'), ('round 37', 31, 43, 'certified computation'), ('011', 32, 43, 'shared winners, in Lean'), ('021', 32, 38, 'counting at both ends'))
    X = lambda e: 250 + 13.5 * (e - 12)
    for e in range(15, 46, 5): f.line((X(e), 62), (X(e), 262), GRID); f.text(X(e), 280, str(e), 12.5, SOFT, 'middle')
    for i, (a, lo, hi, t) in enumerate(R):
        y = 70 + 38 * i; last = i == len(R) - 1; f.text(24, y + 16, a, 13.5, INK, bold=True); f.text(96, y + 16, t if len(t) < 24 else '', 12.5, SOFT)
        if len(t) >= 24: f.text(96, y + 16, 'neighbours at 90°' if 'neigh' in t else t, 12.5, SOFT)
        f.rect(X(lo) - 6, y, X(hi) - X(lo) + 12, 24, ORANGE2 if last else BLUE2, 5, ORANGE if last else BLUE, 1.4); f.text(X(lo) + 2, y + 17, str(lo), 13, INK, bold=True); f.text(X(hi), y + 17, str(hi), 13, INK, 'end', bold=True)
    f.text(X(28), 306, 'extra right angles (in no base)', 13, INK, 'middle'); f.lines(700, 200, ['Not empty yet:', '32 to 38 is open.'], size=13.5, dy=20, bold=True); f.save()

def one_line():
    f = Fig('one-line', 880, 380, 'One line for bases and extra right angles'); f.text(24, 34, 'Loose bases and bow-ties only: a system lies on or above the line', 16, bold=True)
    A = Axes(f, 80, 66, 430, 250, (9.5, 19.5), (0, 42)); A.ygrid([0, 10, 20, 30, 40]); A.bottom(); A.xticks(list(range(10, 20))); A.titles('bases', 'extra right angles')
    g = lambda T: (1 - .05362104 * T) / .0132312; need = {T: max(0, math.ceil(g(T) - 1e-9)) for T in range(10, 20)}; assert need[11] == 32 and need[12] == 27, need
    f.poly([A.p(9.5, 0), A.p(9.5, g(9.5)), A.p(18.649, 0)], close=True, fill='#d0302015'); f.line(A.p(9.5, g(9.5)), A.p(18.649, 0), RED, 2.2)
    for T, e in need.items(): f.dot(A.p(T, e), 6, BLUE); f.text(A.X(T) + 9, A.Y(e) - 6, str(e), 13, INK, bold=True)
    f.text(A.X(10), A.Y(9), 'no system', 14, RED, bold=True)
    f.lines(545, 100, ['1 ≤ 0.0132 E + 0.0536 T'], size=17, bold=True); f.lines(545, 135, ['E: extra right angles, T: bases', 'dots: the least whole number allowed'], size=13.5, dy=20, fill=SOFT)
    f.lines(545, 200, ['Why: at almost every direction something', 'goes wrong at some ray.  A ray is blamed for', 'at most 0.0066 per extra neighbour and', '0.0179 per base.  All blame together must', 'cover the whole sphere: 1.'], size=13.5, dy=20); f.save()

def four_conflicts():
    f = Fig('four-conflicts', 900, 390, 'Four rays, six short conflicts'); f.text(24, 34, 'Four rays of which no two can be 1 together, each for a short reason', 16, bold=True)
    Q = Cube(f, 190, 215, 105); Q.draw(); D = ((1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)); R9 = [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1)]
    for r in R9: f.dot(Q.at(r), 6, BLUE)
    for r in D: f.dot(Q.at(r), 8, ORANGE)
    f.lines(30, 352, ['Four corners (orange) and nine other rays (blue)'], size=13, fill=SOFT)
    P = [(470, 100), (640, 100), (640, 270), (470, 270)]
    for i in range(4):
        for j in range(i): f.line(P[i], P[j], AQUA, 2.4, dash='7 5')
    for p in P: f.dot(p, 12, ORANGE)
    f.text(555, 312, 'six pairs, each held by 6 further rays', 13, SOFT, 'middle')
    f.lines(690, 110, ['One such pair:', 'cos² at most 1/9.', '', 'Four rays, six pairs:', 'then all six are exactly', '1/9, and the rays are the', 'four diagonals of a cube.'], size=13.5, dy=20)
    f.lines(690, 268, ['The nine others follow:', 'Yu and Oh.'], size=13.5, dy=20, bold=True); f.save()

def no_fit():
    f = Fig('eight-bases-no-fit', 920, 420, 'Eight bases that do not fit in space'); f.text(24, 34, 'Eight bases that do not fit in space, whatever else is in the graph', 16, bold=True)
    B = [(0,1,2),(0,3,4),(9,5,10),(9,7,11)]; 
    v, w = (110, 215), (410, 215); L = [(205, 95), (205, 165), (205, 265), (205, 335)]; Rr = [(315, 95), (315, 165), (315, 265), (315, 335)]
    tri = lambda a, b, c, col: f.poly([a, b, c], close=True, fill=col, stroke=col, sw=1.5)
    tri(v, L[0], L[1], BLUE2); tri(v, L[2], L[3], BLUE2); tri(w, Rr[0], Rr[1], ORANGE2); tri(w, Rr[2], Rr[3], ORANGE2)
    m = (0, 2, 1, 3)
    for i in range(4): f.line(L[i], Rr[m[i]], AQUA, 2.6)
    for p in L: f.dot(p, 8, BLUE)
    for p in Rr: f.dot(p, 8, ORANGE)
    f.dot(v, 10, BLUE); f.dot(w, 10, ORANGE); f.text(v[0] - 22, v[1] + 5, 'v', 16, bold=True); f.text(w[0] + 14, w[1] + 5, 'w', 16, bold=True)
    f.key(40, 385, [('line', AQUA, 'right angle, here part of a base with one more ray (not drawn)')])
    f.lines(480, 80, ['Measure each leaf by the tangent of its angle', 'with the common normal of v and w.'], size=13.5, dy=20)
    f.lines(480, 135, ['inside a base:   x  →  −1/x', 'green line:         x  →  −λ/x,   λ > 1'], size=15, dy=26, bold=True)
    f.lines(480, 205, ['One step of each kind: x  →  λx.  The ring has', 'four of each.  Go round once:'], size=13.5, dy=20)
    f.lines(480, 260, ['x  →  λ⁴ x,   but it must be x again.'], size=15, bold=True)
    f.lines(480, 300, ['Not possible, as λ is more than 1.'], size=13.5); f.save()

ALL = [eighteen, quarter_turns, extra_window, one_line, four_conflicts, no_fit]
