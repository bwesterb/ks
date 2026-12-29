"""Figures for notebook/31 and lean-structure/README.md: hand proofs that were put into Lean"""
from fig import *

def six_theorems():
    f = Fig('six-theorems', 900, 560, 'Six groups of theorems in Lean'); f.text(24, 34, 'What the six folders prove', 16, bold=True)
    T = [('ThreeSquares', ['Three squared cosines round a', 'base add up to at most 1.']), ('Exchange', ['Two colourings, each with a mistake:', 'a chain links the two mistakes.']),
         ('BowTies', ['Two pairs of bases have at most', 'three right angles between them.']), ('Balance', ['A base can be hung on every balanced', 'colouring, and stops it.']),
         ('StarBases', ['Bases through one ray need at least', 'seven others.']), ('Fields', ['A second position, or an odd-even', 'arithmetic at 2.'])]
    tri = lambda a, b, c: f.poly([a, b, c], close=True, fill=BLUE2, stroke=BLUE, sw=1.8)
    for i, (n, t) in enumerate(T):
        x, y = 24 + 290 * (i % 3), 56 + 250 * (i // 3); f.rect(x, y, 272, 234, '#fafafa', 8, GRID); f.text(x + 14, y + 26, n, 14.5, bold=True); f.lines(x + 14, y + 196, t, size=13, dy=19); X, Y = x + 136, y + 108
        P = lambda a, r, cx=X, cy=Y: (cx + r * math.cos(math.radians(a)), cy - r * math.sin(math.radians(a)))
        D = lambda L, c=INK, r=5: [f.dot(p, r, c) for p in L]
        if i == 0:
            A = [P(a, 24) for a in (90, 210, 330)]; B = [P(a, 66) for a in (90, 210, 330)]; tri(*A)
            for a, b in zip(A, B): f.line(a, b, INK, 1.6)
            for a, b in ((0, 1), (0, 2), (1, 2)): f.line(B[a], B[b], ORANGE, 2, dash='5 4')
            D(A); D(B, ORANGE, 6)
        if i == 1:
            L = [(x + 32 + 40 * k, Y + (16 if k % 2 else -16)) for k in range(5)]; E = [L[4], (L[4][0] + 44, Y - 38), (L[4][0] + 44, Y + 6)]; tri(*E); f.line(L[0], (L[0][0], Y - 58), RED, 3); f.poly(L, stroke=INK, sw=1.6); f.dot((L[0][0], Y - 58), 5.5, ORANGE)
            for k, p in enumerate(L): f.dot(p, 5.5, ORANGE if k % 2 == 0 else INK)
            D(E[1:])
        if i == 2:
            Q = []
            for cx, s in ((X - 60, 1), (X + 60, -1)):
                c = (cx, Y); R = [(cx - 26, Y - 50), (cx + 26, Y - 50), (cx - 26, Y + 50), (cx + 26, Y + 50)]; tri(c, R[0], R[1]); tri(c, R[2], R[3]); Q.append((c, R))
            for a, b in ((Q[0][1][1], Q[1][1][0]), (Q[0][1][3], Q[1][1][2]), (Q[0][0], Q[1][0])): f.line(a, b, ORANGE, 2.4)
            for c, R in Q: D([c] + R)
        if i == 3:
            A = [P(a, 20) for a in (90, 210, 330)]; B = [P(a, 60) for a in (90, 210, 330)]; f.dot((X, Y), 74, 'none', AXIS, 1.2); tri(*A)
            for a, b in zip(A, B): f.line(a, b, INK, 1.6)
            D(A); D(B, ORANGE, 6.5)
        if i == 4:
            c = (x + 72, Y)
            for k in range(5): tri(c, P(72 * k + 72, 52, *c), P(72 * k + 108, 52, *c)); D([P(72 * k + 72, 52, *c), P(72 * k + 108, 52, *c)], INK, 4)
            for k in range(6): q = (x + 164 + 62 * (k % 2), Y - 46 + 46 * (k // 2)); L = [P(a, 17, *q) for a in (90, 210, 330)]; tri(*L); D(L, INK, 4)
            f.dot(c, 7, ORANGE)
        if i == 5:
            for cx, a in ((X - 62, 10), (X + 62, 80)): f.dot((cx, Y), 50, '#fff', AXIS, 1.2); f.line(P(0, 50, cx), P(180, 50, cx), BLUE, 3); f.line(P(a, 50, cx), P(a + 180, 50, cx), ORANGE, 3); f.text(cx, Y + 70, '9.7°' if a == 10 else '80.3°', 13, INK, 'middle')
    f.save()

def exact_45():
    f = Fig('exact-45', 900, 340, 'A chain can start at exactly 45 degrees'); f.text(24, 34, 'Where "more than 45°" was wrong', 16, bold=True)
    for cx, d, t in ((200, 0, 'p halfway between u and v'), (640, 18, 'any other direction p in that plane')):
        cy, R = 268, 180; f.text(cx, 66, t, 14, INK, 'middle', bold=True); P = lambda a, r=R: (cx + r * math.cos(math.radians(a)), cy - r * math.sin(math.radians(a)))
        f.poly([(cx, cy)] + [P(90 + d + k) for k in range(-45, 46, 3)], close=True, fill=BLUE2, stroke='none'); f.poly([P(k) for k in range(0, 181, 3)], stroke=AXIS, sw=1.2)
        for a, n in ((45, 'v'), (135, 'u')): f.line((cx, cy), P(a), ORANGE, 3); q = P(a, R + 16); f.text(q[0], q[1] + 4, n, 15, ORANGE, 'middle', bold=True)
        f.line((cx, cy), P(90 + d), BLUE, 2.2, dash='6 4'); q = P(90 + d, R - 26); f.text(q[0] + 10, q[1] + 4, 'p', 15, BLUE, bold=True)
        f.text(cx, 298, 'both exactly 45° away' if not d else 'u is %d° away, v is %d° away' % (45 - d, 45 + d), 13.5, INK, 'middle')
    f.text(24, 328, 'Blue: less than 45° from p.  u and v are the two wrong 1s, perpendicular; a chain has to start at one that is not in the blue part.', 13); f.save()

ALL = [six_theorems, exact_45]
