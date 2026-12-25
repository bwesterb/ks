"""Figures for embeddability.md"""
from fig import *
from setting import gadget_xy, GT, GX
def building():
    f = Fig('building-coordinates', 860, 390, 'How coordinates are assigned')
    f.text(24, 34, 'From graph to equations: placing rays one by one', 16, bold=True)
    st = [({'p1', 'p2', 'p3'}, set(), '1. one base is the axes'), ({'q1', 'q2', 'q3'}, {'q1', 'q2'}, '2. q₁ ⟂ p₁ and q₂ ⟂ q₁: one parameter each'), ({'u', 'v'}, set(), '3. the rest are cross products')]
    lab = dict(p1='100', p2='010', p3='001', q1='0 1 s', q2='t', q3='q₁×q₂', u='p₂×q₂', v='p₃×q₃'); seen = set()
    for i, (new, par, cap) in enumerate(st):
        P = gadget_xy(150 + 280 * i, 195, .95); seen |= new
        for t in GT:
            on = set(t) <= seen; f.poly([P[x] for x in t], close=True, fill=BLUE2 if on else '#fafafa', stroke=BLUE if on else GRID, sw=2)
        for a, b in GX: f.line(P[a], P[b], stroke=AQUA if {a, b} <= seen else GRID, sw=2.2)
        for a, p in P.items():
            f.dot(p, 8 if a in seen else 5, (ORANGE if a in par else BLUE if a in new else INK) if a in seen else '#d0d4d8')
            if a in seen:
                dx, an = {'p': (-13, 'end'), 'q': (13, 'start')}.get(a[0], (14, 'start'))
                if a in ('p1', 'q1'): f.text(p[0], p[1] + (26 if a == 'p1' else -16), lab[a], 12, INK, 'middle')
                else: f.text(p[0] + dx, p[1] + 4, lab[a], 12, INK, an)
        f.text(150 + 280 * i, 344, cap, 12.5, SOFT, 'middle')
    f.key(24, 374, [('dot', ORANGE, 'a free parameter'), ('dot', BLUE, 'determined')], horizontal=True)
    f.text(300, 374, 'An edge that is not used in the construction becomes an equation.  Here there is none.', 12.5, SOFT); f.save()

def cosines():
    f = Fig('squared-cosines', 860, 330, 'The linear program in squared cosines')
    f.text(24, 34, 'The linear program: squared cosines add up to 1 over a base', 16, bold=True)
    s = Sphere(f, 165, 185, 115, (1, .7, .55)); s.base()
    A = [(1., 0, 0), (0, 1., 0), (0, 0, 1.)]; w = unit((-.45, .72, .53)); names = 'abc'
    for i, a in enumerate(A):
        f.line((s.cx, s.cy), s.xy(a), stroke=BLUE, sw=2.5); q = s.xy(a); f.dot(q, 6, INK); f.text(q[0] + (-14 if i == 0 else 12), q[1] + 4, names[i], 15, italic=True)
    f.line((s.cx, s.cy), s.xy(w), stroke=ORANGE, sw=3); q = s.xy(w); f.dot(q, 7, ORANGE); f.text(q[0] + 10, q[1] - 8, 'w', 15, italic=True, bold=True)
    x = 330
    for i, a in enumerate(A):
        v = w[i] ** 2; f.rect(x + 1, 96, 460 * v - 2, 28, (BLUE, '#519ced', BLUE3)[i], 4); f.text(x + 10, 115, '⟨w,%s⟩² = %.2f' % (names[i], v), 12.5, '#fff' if i < 2 else INK); x += 460 * v
    f.text(790, 142, 'total 1', 12.5, SOFT, 'end')
    f.lines(330, 172, ['For a base:  y_wa + y_wb + y_wc = 1.     For an orthogonal pair:  y_wa + y_wb ≤ 1.', '', 'One such line for every ray w and every base or pair, and only the', 'numbers y as unknowns: a linear program.  If it has no solution, the',
                       'graph has no drawing, and the dual solution is a short proof.', '', 'It refuted all candidates of orders 25 and 26.  It cannot help when the', 'bases are pairwise disjoint: then it always has a solution.'], size=12.5, dy=18); f.save()

def signs():
    f = Fig('sign-rule', 860, 330, 'The sign rule')
    f.text(24, 34, 'The sign rule: two corners fix the sign between p and q', 16, bold=True)
    P = dict(p=(120, 170), q=(330, 170), a=(80, 90), b=(80, 250), c=(370, 90), d=(370, 250))
    for x, y in (('p', 'a'), ('p', 'b'), ('q', 'c'), ('q', 'd')): f.line(P[x], P[y], stroke=AQUA, sw=3)
    for x, y in (('a', 'c'), ('b', 'd')): f.line(P[x], P[y], stroke=BLUE, sw=1.6, dash='6 4')
    for x, y in (('a', 'd'), ('b', 'c')): f.line(P[x], P[y], stroke=RED, sw=1.6, dash='6 4')
    f.line(P['p'], P['q'], stroke=ORANGE, sw=3)
    for k, p in P.items(): f.dot(p, 8, INK); f.text(p[0] + (-18 if k in 'pab' else 18), p[1] + 5, k, 15, INK, 'middle', italic=True)
    f.key(60, 300, [('line', AQUA, 'orthogonal'), ('dash', BLUE, 'same sign'), ('dash', RED, 'opposite sign')], horizontal=True)
    f.lines(450, 82, ['p is orthogonal to a and b, so p is parallel to a × b.', 'q is orthogonal to c and d, so q is parallel to c × d.'], size=13)
    f.text(450, 138, '⟨a×b, c×d⟩ = ⟨a,c⟩⟨b,d⟩ − ⟨a,d⟩⟨b,c⟩', 15, bold=True)
    f.lines(450, 172, ['If the blue product is positive and the red one is not,', 'the sign of the orange pair is known, up to the', 'orientation of (a, b, p) and (c, d, q).', '', 'Only signs are used, no lengths or angles.  A SAT solver', 'looks for consistent signs in the whole graph; when there', 'are none, the graph has no drawing.'], size=13, dy=19); f.save()

def power():
    f = Fig('sign-test-power', 860, 370, 'What the sign test refutes')
    f.text(24, 34, 'What the sign test refutes, at about 0.1 s per graph', 16, bold=True)
    L = [('library of Li and Ganesh', 986, 1038), ('candidates of order 25', 31, 31), ('candidates of order 26', 1067, 1067), ('candidates of order 27', 523, 524), ('symmetric, order 29', 575, 575),
         ('open symmetric, order 28', 4186, 4193), ('open symmetric, order 30', 2769, 2798), ('decided only by Singular', 63, 64)]
    for i, (t, a, b) in enumerate(L):
        y = 66 + 32 * i; f.text(240, y + 14, t, 12.5, INK, 'end'); f.rect(252, y, 420, 18, GRID, 4); hbar(f, 252, y, 420 * a / b, 18); f.text(684, y + 14, '%s of %s' % (format(a, ','), format(b, ',')), 12.5)
    f.text(240, 66 + 32 * 8 + 14, 'embeddable controls', 12.5, INK, 'end'); f.rect(252, 66 + 32 * 8, 420, 18, GRID, 4); f.text(684, 66 + 32 * 8 + 14, '0 of 1,259, as it should', 12.5); f.save()

def library():
    f = Fig('real-or-complex', 860, 210, 'Why the library graphs are unembeddable')
    f.text(24, 34, 'Most graphs of the library fail only over the real numbers', 16, bold=True)
    w = 812 / 1037; a = 978 * w; f.rect(24, 76, a - 2, 28, BLUE, 4); f.rect(24 + a, 76, 59 * w, 28, ORANGE, 4)
    f.text(36, 95, '978 have complex solutions but no real ones', 12.5, '#fff', bold=True); f.text(836, 122, '59 have none at all', 12.5, SOFT, 'end')
    f.lines(24, 150, ['Typical end of the algebra: x² + 2 = 0.  No real x, but x = i√2 is fine over the complex numbers.', 'So the ordering of the real numbers has to be used, which is what the sign test does.  (1038 graphs in all; one is in neither group.)'], size=12.5, fill=SOFT, dy=19); f.save()
ALL = [building, cosines, signs, power, library]
