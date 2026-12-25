"""Figures for symmetric.md"""
from fig import *
from cells import rot
def orbits():
    f = Fig('symmetries', 860, 400, 'Orbits of a rotation')
    f.text(24, 34, 'What a symmetry does to the rays', 16, bold=True)
    ax = unit((.25, .1, 1)); seeds = [unit((1, .1, .75)), unit((.6, -.75, .1)), unit((1, .45, -.1))]
    for j, (k, cols) in enumerate(((3, (BLUE, AQUA, ORANGE)), (2, (BLUE, AQUA, ORANGE)))):
        s = Sphere(f, 170 + 300 * j, 205, 130, (1, .15, .55)); s.base()
        if k == 2: s.circle(ax, pi / 2, stroke=INK, sw=2); s.circle(ax, pi / 2, back=True, stroke=AXIS, sw=1.2, dash='4 4')
        for v, c in zip(seeds, cols):
            O = [rot(v, ax, 2 * pi * i / k) for i in range(k)]; O = [o if s.z(o) >= 0 else tuple(-x for x in o) for o in O]
            for a, b in zip(O, O[1:] + O[:1] if k == 3 else O[1:]): f.line(s.xy(a), s.xy(b), stroke=c, sw=1.3, dash='4 4')
            for o in O: f.dot(s.xy(o), 7, c)
        q = s.xy(ax); f.dot(q, 7.5, INK)
        if k == 2:
            e = unit(cross(ax, (0, 1, 0))); g = cross(ax, e)
            for t in (.35, 1.0, -.55): v = tuple(math.cos(t) * a + math.sin(t) * b for a, b in zip(e, g)); v = v if s.z(v) > 0 else tuple(-x for x in v); f.dot(s.xy(v), 7, INK)
        f.text(170 + 300 * j, 362, ('turn by 120°: orbits of three', 'half-turn: orbits of two')[j], 13, INK, 'middle', bold=True)
        f.text(170 + 300 * j, 382, ('only the axis can be a fixed ray', 'fixed: the axis and the plane orthogonal to it')[j], 12.5, SOFT, 'middle')
    f.key(645, 120, [('dot', INK, 'fixed rays'), ('dot', BLUE, 'one orbit per colour')], size=12.5)
    f.lines(645, 190, ['The search chooses orbits', 'instead of rays, which makes it', 'much smaller.', '', 'By a theorem proved in Lean it', 'is enough to try rotations of', 'prime order: p odd with at most', '1 fixed ray, p = 2 with at most', '(n+2)/3.'], size=12.5); f.save()

def status():
    f = Fig('symmetric-status', 860, 300, 'Which symmetric systems are excluded')
    f.text(24, 34, 'Symmetric systems: what has been excluded', 16, bold=True)
    rows = ('p ≥ 5', 'p = 3', 'p = 2 (half-turn)'); cols = ('up to 26', '27', '28', '29', '30')
    for j, c in enumerate(cols): f.text(220 + 90 * j + 41, 76, c, 13, INK, 'middle', bold=True)
    for i, r in enumerate(rows):
        f.text(205, 113 + 50 * i, r, 13, INK, 'end')
        for j in range(5):
            op = i == 2 and j == 4; f.rect(220 + 90 * j, 88 + 50 * i, 84, 44, ORANGE2 if op else BLUE2, 6)
            if op: f.text(220 + 90 * j + 42, 115 + 50 * i, 'open', 13, INK, 'middle', bold=True)
            else: f.tick((220 + 90 * j + 42, 110 + 50 * i), 7, BLUE)
    f.text(262 + 180, 262, 'number of rays', 12.5, SOFT, 'middle')
    f.lines(700, 104, ['✓ none exists', '', 'Up to 26: by the', 'full search.', '', 'The open case is', 'partly run; about', '400 core-hours left.'], size=12.5, fill=SOFT); f.save()
ALL = [orbits, status]
