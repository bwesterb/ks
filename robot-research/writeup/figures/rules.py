"""Figures for round 23: the frame lemma, the triangle rules it gives, and what the bound rests on.
rules-r0.json: the 33 rays of a real system with entries 0, 1, 2 up to sign."""
import json, math, os
from fig import *

PURPLE, PURPLE2 = '#8e5bd0', '#e6dafa'
CLS = [(BLUE, BLUE2, 'blue'), (ORANGE, ORANGE2, 'orange'), (AQUA, AQUA2, 'green'), (PURPLE, PURPLE2, 'purple')]
SG = [(1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)]          # the four pairs of opposite octants
W = 760

def wtext(f, x, y, ts, width, size=13, dy=18, **k):
    """lines of text; complains when a line is likely to be wider than `width`"""
    for t in ts:
        if .56 * size * len(t) > width: print('  long line (%s): %s' % (f.name, t))
    f.lines(x, y, ts, dy=dy, size=size, **k)
    return y + dy * len(ts)

def info(V):
    V = [unit(v) for v in V]; n = len(V); E = graph(V); S = set(E) | {(b, a) for a, b in E}
    T = triangles(n, E); N = [{u for u in range(n) if (v, u) in S} for v in range(n)]
    return V, n, E, S, T, N
def ints(v):
    m = min(abs(x) for x in v if abs(x) > 1e-9)
    return '(' + ', '.join(('%d' % round(x / m)).replace('-', '−') for x in v) + ')'

R0 = json.load(open(os.path.join(HERE, 'rules-r0.json')))
RV, RW = 27, 13                                                   # the pair v, w of the example

# ------------------------------------------------------------------ (a) the frame lemma
def frame_lemma():
    V, n, E, S, T, N = info(R0)
    a = V[RV]; b = unit(cross(V[RV], V[RW])); c = cross(a, b)
    C = [(dot(v, a), dot(v, b), dot(v, c)) for v in V]            # coordinates in the frame
    onpl = [u for u in range(n) if min(abs(x) for x in C[u]) < 1e-9]
    off = [t for t in T if not set(t) & set(onpl)]
    assert len(onpl) == 8 and len(off) == 4 and len(T) == 17
    assert not any(all(max(abs(x) for x in C[u]) > 1 - 1e-9 for u in t) for t in T)      # the frame is no base
    def cls(p):
        s = [x > 0 for x in p]
        return 0 if s[0] == s[1] == s[2] else 1 if s[1] == s[2] else 2 if s[0] == s[2] else 3
    miss = {}
    for t in off:
        k = set(range(4)) - {cls(C[u]) for u in t}; assert len(k) == 1; miss[k.pop()] = t
    assert sorted(miss) == [0, 1, 2, 3]                           # one base for each pair of octants
    g = lambda k: (lambda p: max(min(s * x for s, x in zip(SG[k], p)), min(-s * x for s, x in zip(SG[k], p))))

    f = Fig('frame-lemma', W, 536, 'The frame lemma: four bases stay clear of three planes at right angles')
    f.text(24, 34, 'The frame lemma: four bases must stay clear of the three planes', 16, bold=True)
    f.text(24, 55, 'Three planes at right angles (a frame) cut the sphere into 8 octants: 4 opposite pairs, one colour each.', 13, SOFT)
    look = (1, .62, .5)
    def sphere(cx, cy, r, only=None, step=2.0):
        sp = Sphere(f, cx, cy, r, look); sp.base('#ffffff')
        for k in range(4):
            if only is None or k == only: sp.region(g(k), step=step, fill=CLS[k][1])
        for ax in ((1, 0, 0), (0, 1, 0), (0, 0, 1)): sp.circle(ax, pi / 2, stroke='#8a8a8a', sw=1.3)
        f.dot((cx, cy), r, 'none', '#8a8a8a', 1.3)
        return sp
    def rep(sp, p): return p if sp.z(p) >= 0 else tuple(-x for x in p)
    def base(sp, t, r, sw):
        P = [rep(sp, C[u]) for u in t]
        for i in range(3): sp.arc(P[i], P[(i + 1) % 3], stroke=INK, sw=sw)
        for p in P: f.dot(sp.xy(p), r, CLS[cls(p)][0], '#fff', 1.5)
    cx, cy, r = 172, 232, 142
    sp = sphere(cx, cy, r)
    for u in onpl:
        if u not in (RV, RW): f.dot(sp.xy(rep(sp, C[u])), 4.5, '#9a9a9a', '#fff', 1.3)
    base(sp, miss[0], 6.5, 2.2)
    for u, t, dx, dy in ((RV, 'v', -15, 5), (RW, 'w', 11, 16)):
        p = sp.xy(rep(sp, C[u])); f.dot(p, 6, INK, '#fff', 1.5); f.text(p[0] + dx, p[1] + dy, t, 15, INK, 'middle', bold=True, italic=True)
    f.text(cx, cy + r + 24, 'one base (three directions at right angles):', 13, INK, 'middle')
    f.text(cx, cy + r + 42, 'orange, green, purple – none in blue', 13, INK, 'middle')
    for k in range(4):
        x, y = 428 + 196 * (k % 2), 136 + 162 * (k // 2)
        s2 = sphere(x, y, 58, only=k, step=1.5); base(s2, miss[k], 5, 1.8)
        f.rect(x - 62, y + 69, 13, 13, CLS[k][1], 3, CLS[k][0], 1.2)
        f.text(x - 43, y + 80, 'no direction in ' + CLS[k][2], 13, INK)
    y = wtext(f, 24, 462, [
        'Two directions in the same pair of octants are never at right angles.  So "choose all directions in blue" picks at',
        'most one per base – and since no choice of exactly one per base exists, some base gets none.  That base lies clear',
        'of the planes (or is the frame).  The same for each colour: four different bases.'], W - 48, 12.5, 17)
    f.text(24, y + 8, 'A system of 33 directions, 17 bases: the 8 directions in the planes (grey, black) touch 13 bases; 4 are left.', 11.5, SOFT)
    f.save()

# ------------------------------------------------------------------ graph drawing helpers
def pol(c, r, deg): return (c[0] + r * math.cos(math.radians(deg)), c[1] - r * math.sin(math.radians(deg)))
def tri_at(c, r, rot): return [pol(c, r, rot + 120 * i) for i in range(3)]
def label(f, p, t, dx, dy, size=14, col=INK):
    f.text(p[0] + dx, p[1] + dy, t, size, col, 'middle', bold=True, italic=True)
def bullet(f, x, y): f.dot((x, y - 4.5), 2.6, INK, 'none', 0)

# ------------------------------------------------------------------ (b1) rules V and W
def rule_v():
    V, n, E, S, T, N = info(R0); v, w = RV, RW
    mates = {u for t in T if v in t for u in t} - {v}
    assert (v, w) not in S and not (N[w] & mates)
    left = [t for t in T if not set(t) & (N[v] | {v, w})]
    assert len(left) == 4 and len(T) == 17 and len(N[v]) == 6
    at_v = [t for t in T if v in t]; assert len(at_v) == 3 and {u for t in at_v for u in t} == N[v] | {v}
    f = Fig('rule-v', W, 500, 'Rules V and W: two directions that are not at right angles')
    f.text(24, 34, 'Rules V and W: two directions v, w that are not at right angles', 16, bold=True)
    f.text(24, 55, 'Cross out v, w and everything at right angles to v.  Four bases must be left – with one exception.', 13, SOFT)
    P = {}; c = (128, 262); P[v] = c
    for i, t in enumerate(at_v):
        o = [u for u in t if u != v]; P[o[0]] = pol(c, 68, 95 + 120 * i); P[o[1]] = pol(c, 68, 145 + 120 * i)
    P[w] = (128, 118)
    cen = [(300, 142), (392, 232), (300, 322), (392, 412)]
    for i, t in enumerate(left):
        for u, p in zip(t, tri_at(cen[i], 34, 90 + 60 * (i % 2))): P[u] = p
    f.dot(c, 96, PALE, AXIS, 1.2); f.dot(P[w], 22, PALE, AXIS, 1.2)
    drawn = set(P); inb = {frozenset(q) for t in at_v + left for q in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2]))}
    other = [e for e in E if e[0] in drawn and e[1] in drawn and frozenset(e) not in inb]
    for x, y in other: f.line(P[x], P[y], stroke='#cfcfcf', sw=1)
    for t in at_v: f.poly([P[u] for u in t], close=True, fill=BLUE2, stroke=BLUE, sw=1.8)
    for t in left: f.poly([P[u] for u in t], close=True, fill=ORANGE2, stroke=ORANGE, sw=2.2)
    for u in drawn: f.dot(P[u], 6.5 if u in (v, w) else 5, INK if u in (v, w) or u in N[v] else ORANGE, '#fff', 1.5)
    label(f, P[v], 'v', 15, -9); label(f, P[w], 'w', 17, 5)
    f.text(128, 382, 'crossed out', 13, SOFT, 'middle')
    f.text(346, 92, 'the four bases left', 13, ORANGE, 'middle', bold=True)
    f.key(24, 428, [('box', BLUE2, 'bases through v'), ('line', '#cfcfcf', 'other right angles among the directions drawn')], gap=20, size=12)
    f.text(24, 482, 'A system of 33 directions, v = %s, w = %s: 13 of its 17 bases are touched, exactly 4 are left.' % (ints(R0[v]), ints(R0[w])), 11.5, SOFT)
    x = 462; y = 98
    f.text(x, y, 'Rule V', 14.5, bold=True); y += 22
    y = wtext(f, x, y, ['In a smallest system, for any two', 'directions v, w not at right angles:'], 280)
    for ts in (['at least four bases are untouched,', 'or'], ['w is at right angles to a mate of v', '(a direction in a base with v).']):
        bullet(f, x + 6, y + 4); y = wtext(f, x + 18, y + 4, ts, 262)
    # the exception, drawn
    q = [(x + 40, y + 62), (x + 40, y + 18), (x + 92, y + 40)]
    f.poly(q, close=True, fill=BLUE2, stroke=BLUE, sw=1.8); f.line(q[1], (x + 170, y + 18), stroke=AQUA, sw=2.2)
    for p in q + [(x + 170, y + 18)]: f.dot(p, 5.5, INK, '#fff', 1.5)
    label(f, q[0], 'v', -14, 5); label(f, q[1], 'z', -14, 5); label(f, (x + 170, y + 18), 'w', 15, 5)
    f.text(x + 106, y + 58, 'the exception: then v, z and', 12, SOFT); f.text(x + 106, y + 74, 'their mate are the frame', 12, SOFT)
    y += 112
    f.text(x, y, 'Rule W', 14.5, bold=True); y += 22
    wtext(f, x, y, ['The same while some right angles are', 'still unknown, as inside the search.', 'In the exception, z and w then share', 'a base, or four bases are untouched', 'by z, w and all that is known to be', 'at right angles to z or w.'], 280)
    f.save()

# ------------------------------------------------------------------ (b2) rule B
def rule_b():
    V, n, E, S, T, N = info(system('peres33')); p, q, r = 3, 7, 24
    assert (p, q, r) in T
    touched = N[p] | N[q] | N[r]
    away = [t for t in T if not set(t) & touched]
    def side(a, b, c): return sorted(u for u in N[a] if u not in (b, c) and any(u in t and a not in t and not set(t) & (N[b] | N[c] | {b, c}) for t in T))
    assert len(away) == 4 and side(p, q, r) == [] and side(q, p, r) == [] and side(r, p, q) == [0, 5] and len(T) == 16
    f = Fig('rule-b', W, 506, 'Rule B: a base as the frame')
    f.text(24, 34, 'Rule B: when the frame is itself a base p, q, r', 16, bold=True)
    f.text(24, 55, 'Cross out p, q, r and everything at right angles to one of them.  How many bases must be left?', 13, SOFT)
    P = {p: (86, 186), q: (86, 306), r: (176, 246)}
    P[8], P[15] = (56, 108), (126, 108); P[10], P[13] = (56, 384), (126, 384)
    fan = {0: 62, 5: 36, 1: 13, 6: -13, 2: -36, 4: -62}
    for u, ang in fan.items(): P[u] = pol(P[r], 82, ang)
    order = [(16, 18, 31), (17, 30, 32), (21, 22, 29), (19, 26, 27)]; assert sorted(order) == sorted(away)
    cen = [(380, 128), (312, 196), (312, 316), (380, 384)]; place = {31: 0, 17: 0, 22: 0, 26: 0}
    for i, t in enumerate(order):
        pts = tri_at(cen[i], 34, 180 + (0 if i in (1, 2) else 60))
        first = [u for u in t if u in place]; rest = [u for u in t if u not in place]
        for u, pt in zip(first + rest, pts): P[u] = pt
    f.rect(26, 78, 252, 336, PALE, 26, AXIS, 1.2)
    drawn = set(P)
    listed = [t for t in T if set(t) <= drawn]
    mid = [t for t in listed if t not in away and not {p, q, r} & set(t)]            # touched through r only
    assert sorted(mid) == [(0, 17, 31), (5, 22, 26)]
    inb = {frozenset(e) for t in listed for e in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2]))}
    for x, y in [e for e in E if e[0] in drawn and e[1] in drawn and frozenset(e) not in inb]: f.line(P[x], P[y], stroke='#cfcfcf', sw=1)
    for t in mid: f.poly([P[u] for u in t], close=True, fill='none', stroke=BLUE3, sw=1.5, dash='5 4')
    for t in listed:
        if t in away or t in mid: continue
        main = t == (p, q, r)
        f.poly([P[u] for u in t], close=True, fill=BLUE3 if main else BLUE2, stroke=BLUE, sw=2.4 if main else 1.6)
    for t in away: f.poly([P[u] for u in t], close=True, fill=ORANGE2, stroke=ORANGE, sw=2.2)
    for u in drawn:
        if u in (0, 5): f.dot(P[u], 6, '#fff', INK, 2)
        else: f.dot(P[u], 6.5 if u in (p, q, r) else 5, ORANGE if any(u in t for t in away) else INK, '#fff', 1.5)
    label(f, P[p], 'p', -15, 2); label(f, P[q], 'q', -15, 9); label(f, P[r], 'r', -6, -13)
    f.text(152, 404, 'crossed out', 13, SOFT, 'middle')
    f.text(346, 440, 'the four bases left', 13, ORANGE, 'middle', bold=True)
    f.key(24, 462, [('ring', INK, 'side directions of r'), ('dash', BLUE, 'their bases: touched by r, not by p or q')], gap=20, size=12, horizontal=True)
    f.text(24, 490, "Peres' system of 33 directions and 16 bases: no side direction at p or q, and exactly four bases are left.", 11.5, SOFT)
    print('  rule B example: p, q, r =', [ints(V[u]) for u in (p, q, r)])
    x = 462; y = 98
    f.text(x, y, 'Rule B', 14.5, bold=True); y += 22
    y = wtext(f, x, y, ['In a smallest system with all its right', 'angles drawn, take any base p, q, r.'], 280) + 8
    y = wtext(f, x, y, ['A side direction of p is at right', 'angles to p and lies in a base without', 'p that q and r do not touch.'], 280) + 12
    f.text(x, y, 'side directions', 12.5, SOFT); f.text(x + 276, y, 'bases left', 12.5, SOFT, 'end'); y += 8
    for t, k in (('none at p', '4 or more'), ('at most one at p', '2 or more'), ('at most one at p, and at q', '3 or more')):
        f.line((x, y), (x + 276, y), stroke=GRID, sw=1); y += 20
        f.text(x, y, t, 13); f.text(x + 276, y, k, 13, INK, 'end', bold=True); y += 8
    f.line((x, y), (x + 276, y), stroke=GRID, sw=1); y += 28
    wtext(f, x, y, ['This is the exception of rule V: there', 'the frame was a base, and the lemma', 'alone says nothing.  Twelve choices', '(4 pairs of octants, 3 axes) give the', 'counts above.'], 280, fill=SOFT)
    f.save()

# ------------------------------------------------------------------ (c) what the bound rests on
KIND = {'lean': (AQUA, AQUA2, 'proved in Lean'), 'prog': (BLUE, BLUE2, 'checked by a separate program'),
        'hand': (ORANGE, ORANGE2, 'argued by hand'), 'trust': (RED, RED2, 'on trust')}
def chip(f, x, y, w, kind, ts, h=None, size=12.5):
    col, wash, name = KIND[kind]; h = h or 12 + 17 * len(ts)
    f.rect(x, y, w, h, wash, 5); f.rect(x, y, 5, h, col, 2)
    for t in ts:
        if .56 * size * len(t) > w - 20: print('  long chip line:', t)
    f.lines(x + 14, y + 18, ts, dy=17, size=size)
    return y + h + 6

def overview():
    f = Fig('bound-29-rests-on', W, 640, 'What the claim "at least 29 directions" rests on')
    f.text(24, 34, 'What the claim "at least 29" rests on', 16, bold=True)
    x = 24
    for k in ('lean', 'prog', 'hand', 'trust'):
        col, wash, name = KIND[k]; f.rect(x, 50, 14, 14, wash, 3); f.rect(x, 50, 4, 14, col, 1)
        f.text(x + 21, 62, name, 12.5, SOFT); x += 21 + 7.1 * len(name) + 22
    f.rect(24, 80, W - 48, 44, '#ffffff', 8, INK, 1.6)
    f.text(W / 2, 108, 'A Kochen-Specker system in space has at least 29 directions', 15.5, INK, 'middle', bold=True)
    f.arrow((W / 2, 152), (W / 2, 128), stroke=SOFT, sw=1.6)
    chip(f, 150, 154, W - 300, 'hand', ['The bound follows from the four statements below (Lean for 28)'], size=13)
    L, R = 24, 292; RW_ = W - 24 - R
    def row(y, head, sub):
        f.line((24, y - 10), (W - 24, y - 10), stroke=GRID, sw=1)
        f.text(L, y + 9, head, 13.5, bold=True); wtext(f, L, y + 28, sub, 256, 12, 16, fill=SOFT)
    y = 212
    row(y, '1  Not fewer than 25', ['Li and Ganesh, 2026'])
    y = chip(f, R, y - 4, RW_, 'prog', ['their certificates pass checkers proved correct in Lean;', 'their runs themselves are trusted']) + 12
    row(y, '2  The searches missed nothing', ['orders 25 to 28: every smallest', 'system would contain a candidate', 'or a forbidden graph;', '10, 62, 426 and 655 million'])
    y = chip(f, R, y - 4, RW_, 'trust', ['the runs of the program: no proof logs were kept'])
    y = chip(f, R, y, RW_, 'prog', ['structures recounted for orders 25 and 26, not for 27 and 28'])
    y = chip(f, R, y, RW_, 'hand', ['why the program looks at every possible smallest system'])
    y = chip(f, R, y, RW_, 'lean', ['the inequality on the number of bases; at order 28 also the', 'frame lemma, the triangle rules and the ring test']) + 12
    row(y, '3  Candidates: not embeddable', ['graphs the searches could not', 'exclude: 1622 up to order 27', 'and 153,991 at order 28'])
    y = chip(f, R, y - 4, RW_, 'lean', ['the 1622: by products of sines or squared cosines']); y = chip(f, R, y, RW_, 'prog', ['the 153,991: by a forbidden part, the sign test, or sines (10)']) + 12
    row(y, '4  Nor is any forbidden graph', ['7257 graphs the search may not', 'contain; embeddable = can be drawn', 'with directions in space'])
    # proportional bar
    n1, n2, n3 = 845 + 1280, 6412 - 1812, 1812 - 1280; tot = 7257; bw = RW_; bx = R; by = y - 4
    w1 = bw * n1 / tot; w3 = bw * n3 / tot; w2 = bw - w1 - w3
    f.rect(bx, by, w1 - 2, 26, AQUA, 4); f.rect(bx + w1, by, w2 - 2, 26, BLUE, 4); f.rect(bx + w1 + w2, by, w3, 26, BLUE3, 4)
    f.text(bx + w1 / 2 - 1, by + 18, '2125', 12.5, '#fff', 'middle', bold=True)
    f.text(bx + w1 + w2 / 2, by + 18, '4600', 12.5, '#fff', 'middle', bold=True)
    f.text(bx + w1 + w2 + w3 / 2, by + 18, '532', 12.5, INK, 'middle', bold=True)
    f.text(bx, by + 44, 'Lean', 12, SOFT); f.text(bx + w1, by + 44, 'other programs', 12, SOFT)
    f.text(bx + bw, by + 44, 'sign test only', 12, SOFT, 'end')
    y = by + 82
    f.line((24, y - 10), (W - 24, y - 10), stroke=GRID, sw=1)
    wtext(f, 24, y + 8, ['That the program applies the proved rules correctly was reviewed and tested, not proved.', 'Row 4: 5132 graphs have no proof in Lean; for 532 of them the only', 'check besides the program that found them is the sign test.'], W - 48, 12, 16, fill=SOFT)
    f.h = int(y + 56); f.save()


ALL = [frame_lemma, rule_v, rule_b, overview]
