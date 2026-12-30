"""Figures for the notes of 30 December, evening."""
import math
from fig import *

def five_and_nine():
    f = Fig('five-and-nine', 900, 400, 'A group of five bases and a group of nine')
    f.text(24, 34, 'The case that was left out: a group of five bases and a group of nine', 16, bold=True)
    def group(cx, cy, r, n, chords, x=None):
        P = [(cx + r * math.sin(2 * math.pi * i / n), cy - r * math.cos(2 * math.pi * i / n)) for i in range(n)]
        E = [(i, (i + 1) % n) for i in range(n)] + chords; deg = [sum(v in e for e in E) for v in range(n)]
        assert len({frozenset(e) for e in E}) == len(E) and all(d in (2, 3) for d in deg)
        for a, b in E: f.line(P[a], P[b], BLUE, 2.4)
        k = 0
        for v, p in enumerate(P):
            if deg[v] == 2:
                k += 1; q = (cx + (p[0] - cx) * (r + 38) / r, cy + (p[1] - cy) * (r + 38) / r)
                f.line(p, q, ORANGE, 2.4); f.dot(q, 6, ORANGE)
                if v == x: f.text(q[0] + 12, q[1] + 5, 'x', 16, bold=True)
        for p in P: f.dot(p, 12, INK)
        return len(E), k
    assert group(150, 205, 75, 5, [], 0) == (5, 5); assert group(440, 205, 100, 9, [(1, 5), (4, 8), (7, 2)]) == (12, 3)
    f.text(150, 365, '5 bases, 10 directions', 13.5, INK, 'middle'); f.text(440, 365, '9 bases, 15 directions', 13.5, INK, 'middle')
    f.key(630, 90, [('dot', INK, 'a base'), ('line', BLUE, 'a direction in two bases'), ('line', ORANGE, 'a direction in one base')])
    f.lines(630, 180, ['Take x out of play and choose', 'something else in the five.', 'Nine bases are left, but the', 'argument handles only seven.'], size=13.5, dy=20)
    f.lines(630, 285, ['Repair: each group still has', 'two orange directions. Four', 'right angles between two and', 'two can’t happen in space.'], size=13.5, dy=20, bold=True); f.save()

ALL = [five_and_nine]
