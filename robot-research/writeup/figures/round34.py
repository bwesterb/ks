"""Figure for notebook/34 and lean-structure/README.md: five more groups of theorems in Lean"""
from fig import *

def five_theorems():
    f = Fig('five-theorems', 900, 560, 'Five more groups of theorems in Lean'); f.text(24, 34, 'What the five new folders prove', 16, bold=True)
    T = [('Cutting', ['Without the bases through v, the ray', 'v is 0 in every colouring.']), ('PatternRule', ['How often a base fails, alone and with', 'its neighbours, excludes 55 graphs.']),
         ('OneMistake', ['A single mistake can be moved', 'from one base to another.']), ('ThreeLoose', ['11 bases on 29 rays, three loose: 14', 'to 43 right angles between them.']), ('FourGraphs', ['Four graphs whose last right angle', 'never closes.'])]
    tri = lambda a, b, c, fill=BLUE2, col=BLUE: f.poly([a, b, c], close=True, fill=fill, stroke=col, sw=1.8)
    for i, (n, t) in enumerate(T):
        x, y = 24 + 290 * (i % 3), 56 + 250 * (i // 3); f.rect(x, y, 272, 234, '#fafafa', 8, GRID); f.text(x + 14, y + 26, n, 14.5, bold=True); f.lines(x + 14, y + 196, t, size=13, dy=19); X, Y = x + 136, y + 108
        P = lambda a, r, cx=X, cy=Y: (cx + r * math.cos(math.radians(a)), cy - r * math.sin(math.radians(a)))
        D = lambda L, c=INK, r=5: [f.dot(p, r, c) for p in L]
        if i == 0:
            for k in range(3): L = [(X, Y), P(120 * k + 72, 60), P(120 * k + 108, 60)]; f.poly(L, close=True, fill='none', stroke=AXIS, sw=1.6, dash='5 4'); D(L[1:], INK, 4)
            f.dot((X, Y), 13, '#fff', ORANGE, 2.4); f.text(X, Y + 5, '0', 14, ORANGE, 'middle', bold=True)
        if i == 1:
            S = Sphere(f, X, Y - 2, 66, look=(-.55, 1, .8)); S.base(); v = unit((0, 1, 1)); gap = lambda p: .5 - max(c * c for c in p)
            S.region(gap, step=1.4, fill='#e6e6e6', stroke=AXIS, sw=.6); S.region(lambda p: min(gap(p), dot(p, v) ** 2 - .5), step=1.4, fill=ORANGE2, stroke=ORANGE, sw=1); S.circle(v, pi / 4, stroke=AQUA, sw=1.6); f.dot(S.xy(v), 5, AQUA)
        if i == 2:
            Q = [(X - 78, Y), (X + 78, Y)]
            for k, q in enumerate(Q): L = [P(a, 30, *q) for a in (90, 210, 330)]; tri(*L, fill='#fde3e0' if k == 0 else BLUE2, col=RED if k == 0 else BLUE); D(L)
            L = [P(330, 30, *Q[0]), (X - 18, Y - 14), (X + 18, Y + 16), P(210, 30, *Q[1])]; f.poly(L, stroke=ORANGE, sw=2.2); D(L[1:3], ORANGE)
            f.line((X - 18, Y - 14), (X - 6, Y - 52), ORANGE, 2.2); f.dot((X - 6, Y - 52), 5, ORANGE)
        if i == 3:
            for k in range(4): c = (x + 44 + 61 * k, Y - 30); A = [(c[0] - 16, c[1] - 30), (c[0] + 16, c[1] - 30), (c[0] - 16, c[1] + 30), (c[0] + 16, c[1] + 30)]; tri(c, A[0], A[1]); tri(c, A[2], A[3]); D([c] + A, INK, 3.6)
            for k in range(3): L = [P(a, 18, x + 66 + 70 * k, Y + 50) for a in (90, 210, 330)]; tri(*L); D(L, INK, 3.6)
        if i == 4:
            L = [P(200 - 220 * k / 6, 62) for k in range(7)]; f.poly(L, stroke=INK, sw=1.8); f.line(L[0], L[-1], RED, 2.2, dash='6 5'); D(L[1:-1]); D([L[0], L[-1]], ORANGE, 6.5); f.text(X, Y + 50, 'never 90°', 13, RED, 'middle')
    f.save()

ALL = [five_theorems]
