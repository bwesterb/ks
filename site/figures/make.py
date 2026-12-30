#!/usr/bin/env python3
"""Draw the figures of the website: python3 make.py  ->  *.svg in this directory.

Python only.  Uses the drawing library of the robot-research write-up.  The
figures carry almost no text (captions are HTML) and take their colours from
the CSS variables of static/css/main.css, so that they follow dark mode.  The
results are committed: building the site does not need this script."""
import json, math, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__)); REPO = os.path.join(HERE, '../..')
sys.path.insert(0, os.path.join(REPO, 'robot-research/writeup/figures'))
from fig import *
from bases import AX, peres13
from lowerbound import cands, nice
from arithmetic import colour, rays, cone_eps
from constructive import copies, CATALOGUE

HERE = os.path.dirname(os.path.abspath(__file__))         # fig has its own

VAR = {INK: 'ink', '#fff': 'paper', '#ffffff': 'paper', '#fafafa': 'ball', BLUE: 'blue', BLUE2: 'blue2', BLUE3: 'blue3', ORANGE: 'one', ORANGE2: 'one2',
       AQUA: 'pair', RED: 'bad', RED2: 'bad2', AXIS: 'axis', GRID: 'grid', SOFT: 'soft', PALE: 'pale', '#fbfbfb': 'face1', '#f3f6fa': 'face2', '#eef1f5': 'face3', '#dfe3e8': 'grid', '#b9bfc6': 'axis', '#aab1b8': 'axis', '#7a3fc4': 'prov'}
class Art(Fig):
    def save(s):
        body = '\n'.join(s.o)
        body = re.sub(r'"(#[0-9a-f]{3,6})"', lambda m: '"var(--%s)"' % VAR[m[1]], body)
        open(os.path.join(HERE, s.name + '.svg'), 'w').write('<svg viewBox="0 0 %d %d" role="img" aria-label="%s">\n%s\n</svg>\n' % (s.w, s.h, s.title, body))

CK = system('ck31'); E31 = graph(CK); T31, X31 = split(31, E31)
N31 = [set() for _ in CK]
for a, b in E31: N31[a].add(b); N31[b].add(a)
assert len(T31) == 17 and len(E31) == 71

def propagate(c, v):
    """give v colour 1 and draw conclusions; the colours and the failure"""
    c = dict(c); q = [(v, 1)]
    while q:
        v, x = q.pop(0)
        if c.get(v, x) != x:
            w = [u for u in N31[v] if c.get(u) == 1]; return c, (v, w[0]) if w else (v,)
        if v in c: continue
        c[v] = x
        if x: q += [(w, 0) for w in N31[v]]
        for t in T31:
            z = [u for u in t if c.get(u) == 0]; r = [u for u in t if u not in c]
            if len(z) == 3: return c, t
            if len(z) == 2 and r: q.append((r[0], 1))
    return c, None

def puzzle():
    """data for static/js/puzzle.js: places on the cube, orthogonal pairs, bases"""
    f = Art('cube', 400, 444, 'Conway and Kochen’s 31 directions, marked on a cube'); c = Cube(f, 200, 222, 212); c.draw()
    P = [c.at(v) for v in CK]; assert len({(round(x), round(y)) for x, y in P}) == 31
    f.save()
    d = {'name': [' '.join('%d' % x for x in v).replace('-', '−') for v in CK], 'at': [[round(x, 1), round(y, 1)] for x, y in P], 'pairs': E31, 'bases': T31, 'odd': [i for i, v in enumerate(CK) if all(round(x) % 2 for x in v)]}
    open(os.path.join(HERE, '../static/js/puzzle-data.js'), 'w').write('// written by site/figures/make.py\nconst KS31 = %s;\n' % json.dumps(d, ensure_ascii=False, separators=(',', ':')))

def rules():
    look = (1, .72, .5)
    for name, V, ones, title in (('rule-three', AX, 1, 'Three perpendicular directions, one of them orange'), ('rule-two', [unit((1, -.35, .5)), None], 2, 'Two perpendicular directions, both orange: not allowed')):
        f = Art(name, 260, 260, title); s = Sphere(f, 130, 130, 112, look); s.base()
        if V[1] is None: V = [V[0], unit(cross(V[0], (.45, .1, -1)))]
        V = [v if s.z(v) >= 0 else tuple(-x for x in v) for v in V]
        for v in V: f.line((130, 130), s.xy(v), stroke=INK if ones == 1 else RED, sw=3)
        f.dot((130, 130), 4, INK, 'none', 0)
        for i, v in enumerate(V): f.dot(s.xy(v), 13, ORANGE if i < ones or ones == 2 else '#fff', INK, 2)
        f.save()

def spin():
    f = Art('spin', 560, 190, 'A particle flies through a magnet: it goes straight on, or it is deflected up or down')
    f.line((20, 95), (190, 95), stroke=SOFT, sw=2, dash='6 5'); f.dot((60, 95), 9, ORANGE, INK, 2)
    f.path('M190 20h130v42l-65 18l-65 -18z', fill=BLUE2, stroke=BLUE, sw=2); f.path('M190 170h130v-34h-130z', fill=BLUE2, stroke=BLUE, sw=2)
    f.path('M190 95C260 95 300 90 470 34', stroke=SOFT, sw=2, dash='6 5'); f.path('M190 95C260 95 300 100 470 156', stroke=SOFT, sw=2, dash='6 5'); f.line((190, 95), (470, 95), stroke=SOFT, sw=2, dash='6 5')
    f.line((482, 14), (482, 176), stroke=INK, sw=4)
    f.dot((482, 95), 10, ORANGE, INK, 2); f.dot((482, 30), 10, '#fff', INK, 2); f.dot((482, 160), 10, '#fff', INK, 2); f.save()

def cases():
    ax = {i: next(k for k, v in enumerate(CK) if [x != 0 for x in v] == [j == i for j in range(3)]) for i in range(3)}
    for col, i in enumerate((2, 1, 0)):
        a = ax[i]; c0, bad = propagate({}, a); assert bad is None
        t, (p, q) = next((t, fr) for t in T31 for fr in [[u for u in t if u not in c0]] if len(fr) == 2 and all(propagate(c0, u)[1] for u in fr))
        for row, u in enumerate((p, q)):
            c, bad = propagate(c0, u); f = Art('case-%d%d' % (col, row), 280, 312, 'Case: axis %d and a second choice lead to a contradiction' % (3 - col))
            k = Cube(f, 140, 156, 140); k.draw()
            if len(bad) > 1: f.poly([k.at(CK[v]) for v in bad], close=len(bad) == 3, fill=RED2 if len(bad) == 3 else 'none', stroke=RED, sw=4)
            for v in range(31):
                if v not in c: f.dot(k.at(CK[v]), 4, '#b9bfc6', '#fff', 1)
            for v, z in c.items(): f.dot(k.at(CK[v]), 9 if z else 7, ORANGE if z else '#fff', INK, 1.6)
            for v in (a, u): f.dot(k.at(CK[v]), 14, 'none', ORANGE, 2.5)
            f.save()

def ckgraph():
    from setting import crossing
    f = Art('graph-31', 440, 400, 'The 31 directions as a graph: triangles are perpendicular triples')
    P = min((fit(layout(31, E31, T31, seed=s, it=900), 20, 20, 400, 360) for s in range(1, 7)), key=lambda P: sum(crossing(P, a, b) for a in E31 for b in E31 if a < b))
    draw_graph(f, P, T31, X31, r=7, sw=2); f.save()
    f = Art('cube-31', 400, 444, 'The same 31 directions on a cube'); k = Cube(f, 200, 222, 212); k.draw()
    for v in CK: f.dot(k.at(v), 9, INK)
    f.save()

def square():
    f = Art('no-square', 560, 270, 'Two directions perpendicular to both a and c would have to be the same')
    P = [(40, 85), (170, 85), (170, 215), (40, 215)]; f.poly(P, close=True, stroke=AQUA, sw=4)
    for p, t, d in zip(P, 'abcd', ((-24, -8), (14, -8), (14, 24), (-24, 24))): f.dot(p, 10, INK); f.text(p[0] + d[0], p[1] + d[1], t, 24, italic=True)
    f.arrow((232, 150), (268, 150), sw=3, head=11); s = Sphere(f, 420, 152, 108, look=(1, .45, .5)); s.base()
    a, c = unit((1, -.35, .1)), unit((.55, .8, .05)); m = unit(cross(a, c))
    for v in (a, c): s.circle(v, pi / 2, stroke=BLUE, sw=3); s.circle(v, pi / 2, back=True, stroke=BLUE3, sw=1.5, dash='5 5')
    if s.z(m) < 0: m = tuple(-x for x in m)
    for v, t in ((a, 'a'), (c, 'c')): v = v if s.z(v) > 0 else tuple(-x for x in v); q = s.xy(v); f.dot(q, 9, INK); f.text(q[0] + 13, q[1] + 20, t, 24, italic=True)
    q = s.xy(m); f.dot(q, 11, ORANGE); f.text(q[0] + 4, q[1] - 16, 'b = d', 24, italic=True); f.save()

def mini(f, g, box, mono=(), r=3, sw=1.4, it=350, seeds=(1, 2, 3)):
    """a graph with the unembeddable part in red; mono maps the part into the graph"""
    n, E = g6(g); T, X = split(n, E); P = nice(n, E, T, X, box, seeds=seeds, it=it)
    red = set()
    if mono: sub, m = mono; red = {tuple(sorted((m[a], m[b]))) for a, b in g6(sub)[1]}; assert red <= set(E)
    for t in T: f.poly([P[v] for v in t], close=True, fill=BLUE2)
    for e in E: f.line(P[e[0]], P[e[1]], stroke=RED if e in red else BLUE3, sw=sw * 1.5 if e in red else sw)
    hot = {v for e in red for v in e}
    for v, p in enumerate(P): f.dot(p, r, RED if v in hot else INK, 'none', 0)
def uncolourable():
    L = []; d = os.path.join(REPO, 'graphs/candidates')
    for fn in sorted(os.listdir(d)):
        g = bytes.fromhex(fn[:-5]).decode()
        if fn.endswith('.json') and ord(g[0]) - 63 <= 19:
            r = json.load(open(os.path.join(d, fn))); m = r['mono']; m = json.loads(m) if isinstance(m, str) else m; L.append((g, (r['subgraph'], m)))
    assert [sum(ord(g[0]) - 63 == n for g, _ in L) for n in (17, 18, 19)] == [1, 2, 19]
    f = Art('uncolourable', 640, 392, 'The 22 smallest uncolourable graphs, each with an unembeddable part in red')
    for i, (g, m) in enumerate(L):
        big = i < 3; x, y, w = (20 + 205 * i, 6, 180) if big else (12 + 62 * ((i - 3) % 10), 236 + 92 * ((i - 3) // 10), 52)
        mini(f, g, (x + 8, y + 8, w - 16, w - 16), m, r=4.5 if big else 1.9, sw=2 if big else .9)
    f.save()

def unembeddable():
    """the minimal unembeddable graphs on 10 to 12 vertices, one file each, and the embeddable ones on 10"""
    d = os.path.join(REPO, 'graphs/class'); out = []
    for fn in sorted(os.listdir(d)):
        if not fn.endswith('.json'): continue
        g = bytes.fromhex(fn[:-5]).decode(); n = ord(g[0]) - 63
        if n > 12: continue
        r = json.load(open(os.path.join(d, fn))); m = r.get('embeddable') is False and r.get('reason') == 'quantifier-elimination'
        if m or n == 10:
            f = Art('small-' + fn[:-5], 150, 150, 'A graph on %d vertices' % n); k, E = g6(g); T, X = split(k, E)
            P = nice(k, E, T, X, (14, 14, 122, 122), seeds=range(1, 25), it=400); draw_graph(f, P, T, X, r=5, sw=2, extra=RED if m else AQUA)
            f.save(); out.append({'name': fn[:-5], 'n': n, 'embeddable': not m})
    assert [sum(o['n'] == n and not o['embeddable'] for o in out) for n in (10, 11, 12)] == [2, 5, 10]
    json.dump(out, open(os.path.join(HERE, '../data/gallery.json'), 'w'), indent=0)

def tree():
    f = Art('sat-tree', 560, 300, 'A tree of decisions of which most branches are cut off')
    def node(x, y, w, d, path):
        kill = path in ('LL', 'LRL', 'LRRR'); mirror = path == 'R'
        if d and not kill and not mirror:
            for k, s in (('L', -1), ('R', 1)):
                q = (x + s * w, y + 62); f.line((x, y), q, stroke=AXIS if path + k == 'R' else BLUE, sw=2.5, dash='6 5' if path + k == 'R' else None); node(*q, w / 1.75, d - 1, path + k)
        if kill: f.cross((x, y), 9, RED, 4)
        elif mirror:
            for r, op in ((44, .5),): f.poly([(x, y), (x - 95, y + 150), (x + 95, y + 150)], close=True, fill=PALE, stroke=AXIS, sw=1.5, dash='6 5')
            f.dot((x, y), 9, '#fff', AXIS, 2)
        else: f.dot((x, y), 9, BLUE)
    node(300, 26, 130, 4, ''); f.save()

def triangles_first():
    n, E = cands(25)[0]; T, X = split(n, E); P = nice(n, E, T, X, (20, 20, 360, 300))
    f = Art('triangles', 400, 340, 'Step one: only the triangles'); draw_graph(f, P, T, [], r=6.5, sw=2.2); f.save()
    f = Art('triangles-more', 400, 340, 'Step two: single pairs added until no colouring is left'); draw_graph(f, P, T, X, r=6.5, sw=3); f.save()

def cover():
    look = (.3, .25, 1); whole = lambda b: (lambda p: .5 - max(dot(p, v) ** 2 for v in b))
    f = Art('spoil-1', 260, 260, 'The directions one triple spoils: eight small curved triangles'); s = Sphere(f, 130, 130, 118, (1, .8, .72)); s.base(); s.region(whole(AX), step=.9, fill=BLUE3, stroke=BLUE, sw=2)
    for a in AX: f.dot(s.xy(a), 8, INK)
    f.save()
    for name, B, t in (('spoil-10', DATA['covers']['10'], 'Ten triples: some directions, in orange, are left unspoiled'), ('spoil-13', peres13(), 'Thirteen triples from the system of Peres spoil every direction')):
        f = Art(name, 260, 260, t); s = Sphere(f, 130, 130, 118, look, up=(0, 1, 0)); s.base()
        for b in B: s.region(whole(b), step=1.4, fill=BLUE3, op=.55)
        s.region(lambda p: min(max(dot(p, v) ** 2 for v in b) for b in B) - .5, step=1, fill=ORANGE); f.dot((130, 130), 118, 'none', AXIS, 1.5); f.save()

def corners8():
    """three planes at right angles; the directions in two opposite corners are orange.  The system is that of rules.frame_lemma"""
    from rules import R0, RV, RW, info
    V, n, E, S, T, N = info(R0); a = V[RV]; b = unit(cross(V[RV], V[RW])); ax = (a, b, cross(a, b))
    C = [tuple(0 if abs(dot(v, x)) < 1e-9 else dot(v, x) for x in ax) for v in V]
    inside = lambda p: all(x > 0 for x in p) or all(x < 0 for x in p)
    # closed corner without the axes, as in the proof
    orange = lambda p: sum(abs(x) > 1e-9 for x in p) > 1 and (all(x >= 0 for x in p) or all(x <= 0 for x in p))
    assert not any(orange(C[u]) and orange(C[v]) for u, v in E)
    off = [t for t in T if all(all(C[u]) for u in t)]; on = [t for t in T if t not in off]; assert len(off) == 4 and len(on) == 13
    assert all(sum(orange(C[u]) for u in t) == 1 for t in on); bad = [t for t in off if not any(orange(C[u]) for u in t)]; assert len(bad) == 1
    good = next(t for t in on if sum(all(C[u]) for u in t) == 2 and any(inside(C[u]) for u in t))
    for name, t, title in (('corner-colour', None, 'Three planes at right angles; two opposite corners are orange'), ('corner-good', good, 'A triple with a direction in one of the planes: exactly one is orange'), ('corner-bad', bad[0], 'A triple clear of the planes, with no direction in the orange corners')):
        f = Art(name, 260, 260, title); s = Sphere(f, 130, 130, 116, (1, .62, .5)); s.base()
        s.region(lambda p: max(min(p), min(-x for x in p)), step=1.5, fill=ORANGE2)
        for x in AX: s.circle(x, math.pi / 2, stroke=SOFT, sw=1.5)
        f.dot((130, 130), 116, 'none', AXIS, 1.5)
        if t is None:
            for x in AX[:2]: f.dot(s.xy(x), 8, INK)
        else:
            P = [C[u] if s.z(C[u]) >= 0 else tuple(-x for x in C[u]) for u in t]
            for i in range(3): s.arc(P[i], P[(i + 1) % 3], stroke=INK, sw=2.4)
            for u, p in zip(t, P): f.dot(s.xy(p), 9, ORANGE if orange(C[u]) else '#fff', INK, 2)
        f.save()

def ring():
    """what you see when you look along one direction"""
    P = lambda r, a: (130 + r * math.cos(math.radians(a)), 130 - r * math.sin(math.radians(a)))
    def disc(name, title): f = Art(name, 260, 260, title); f.dot((130, 130), 116, '#fafafa', AXIS, 1.5); return f
    f = disc('ring-line', 'A line, and an arrow straight across it'); f.line(P(116, 20), P(116, 200), stroke=BLUE, sw=4); f.arrow((130, 130), P(84, 110), sw=2.4, head=10); f.dot(P(94, 110), 8, ORANGE); f.save()
    f = disc('ring-arrows', 'Two arrows more than a quarter turn apart')
    for a in (75, 205): f.arrow((130, 130), P(80, a), sw=2.4, head=10); f.dot(P(90, a), 8, ORANGE)
    f.poly([P(36, 75 + 130 * i / 30) for i in range(31)], False, fill='none', stroke=SOFT, sw=2); x, y = P(66, 140); f.text(x, y + 6, '> 90°', 18, INK, 'middle'); f.save()
    # sixteen places: lines a and b and what is straight across them; in steps of one place, a quarter turn is 4
    A = [20, 37.5, 55, 82.5]; at = lambda k: (A + [x + 90 for x in A])[k % 8] + 180 * (k // 8 % 2)
    across = lambda k: {(k + d) % 16 for d in range(4, 13) if not (d in (4, 12) and k % 2 == 0) and (k % 2 or d not in (4, 12)) and not (k % 2 and (k + d) % 2 == 0 and d in (4, 12))}
    one = 4; two = [k for k in (6, 14) if k in across(one)]; assert two == [14]; three = across(one) & across(two[0]); assert three == {9}
    for ang in range(1, 90):                                         # the same outcome for every angle between a and b
        g = lambda x, y: abs((x - y + 180) % 360 - 180) > 90; assert g(90, ang + 270) and not g(90, ang + 90)
        ok = [t for t in [i + .5 for i in range(360)] if g(t, 90) and g(t, ang + 270)]; assert all(180 < t < 180 + ang for t in ok) and len(ok) == ang
    def wedge(f, u, v, c): f.poly([(130, 130)] + [P(115, u + (v - u) * i / 40) for i in range(41)], True, fill=c)
    for name, title, step in (('ring-places', 'Two lines and what is straight across them divide the circle into sixteen places', 0), ('ring-second', 'Dot 1 leaves a half circle for dot 2, and only one place straight across the second line', 1), ('ring-third', 'For dot 3 a single gap is left', 2)):
        f = disc(name, title)
        if step == 1: wedge(f, 200, 380, ORANGE2)
        if step == 2: wedge(f, 200, 235, ORANGE2)
        for t in (110, 145): f.line(P(116, t), P(116, t + 180), stroke=SOFT, sw=1.6, dash='5 5')
        for t, n in ((20, 'a'), (55, 'b')): f.line(P(116, t), P(116, t + 180), stroke=BLUE, sw=3.5); x, y = P(98, t + 9); f.text(x, y + 6, n, 17, INK, 'middle', bold=True, italic=True)
        for n, t in ((1, 110), (2, 325), (3, 217.5))[:0 if step == 0 else step + 1]:
            f.arrow((130, 130), P(74, t), sw=2.4, head=10); f.dot(P(87, t), 12, ORANGE); x, y = P(87, t); f.text(x, y + 5.5, str(n), 15, INK, 'middle', bold=True)
        f.save()
    r = max(range(31), key=lambda v: len(N31[v])); K = [unit(v) for v in CK]; c = K[r]; a0 = K[min(N31[r])]; e = cross(c, a0); W = {}
    f = disc('ring-real', 'The system of Conway and Kochen, seen along one of its directions: everything fits')
    for v in range(31):
        if v == r: continue
        g = 1 if dot(K[v], c) > 0 else -1; x, y = dot(K[v], a0), dot(K[v], e)
        if v in N31[r]: t = math.degrees(math.atan2(y, x)); f.line(P(116, t), P(116, t + 180), stroke=BLUE, sw=2)
        else: W[v] = (math.degrees(math.atan2(g * y, g * x)), math.hypot(x, y))
    assert len(N31[r]) == 8 and all(abs((W[v][0] - W[w][0] + 180) % 360 - 180) > 90 for v in W for w in N31[v] if w in W)
    for t, h in W.values(): f.dot(P(112 * h, t), 6.5, ORANGE)
    f.save()

def sines():
    """the graph on 10 dots that is refuted by one multiplication; dots 1 to 10"""
    T = [(0, 3, 6), (4, 1, 8), (2, 5, 9)]; X = [(7, 0), (7, 4), (7, 2), (6, 1), (8, 5), (9, 3)]; n = [set() for _ in range(10)]
    for a, b in [p for t in T for p in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2]))] + X: n[a].add(b); n[b].add(a)
    f = Art('sines', 400, 390, 'Ten dots, three triangles and six more lines; three pairs that are not joined are dotted'); c = (200, 205); P = [c] * 10
    at = lambda t, r: (c[0] + r * math.sin(math.radians(t)), c[1] - r * math.cos(math.radians(t)))
    for k, (l, m, o) in enumerate(T): P[l] = at(120 * k, 82); P[m] = at(120 * k - 27, 182); P[o] = at(120 * k + 27, 182)
    draw_graph(f, P, T, X, r=8, sw=2.6)
    for (l, u, w), col in zip(((0, 1, 3), (4, 5, 1), (2, 3, 5)), (ORANGE, '#7a3fc4', RED)):
        m, = n[u] & n[w]; assert m in n[l] and 7 in n[l] and w in n[l] and u not in n[l]      # rows u-m-l-7 and w-m-l-7, and w is joined to l
        f.line(P[l], P[u], stroke=col, sw=3.6, dash='3 6')
    for v, p in enumerate(P): f.dot(p, 14, INK); f.text(p[0], p[1] + 5.5, v + 1, 15, '#fff', 'middle', bold=True)
    f.save()

def above():
    f = Art('cube-33', 400, 444, 'The system of Peres on a cube'); k = Cube(f, 200, 222, 212); k.draw(grid=(-.7071, 0, .7071)); V = system('peres33'); assert len(V) == 33
    for v in V: f.dot(k.at(v), 9, INK)
    f.save()
    d = DATA['nearmiss']; V = [unit(v) for v in d['rays']]; f = Art('near-miss', 400, 444, 'Thirty directions in which every right angle is off by 0.42 degrees'); s = Sphere(f, 200, 222, 188, (.3, .4, 1), up=(0, 1, 0)); s.base()
    W = [v if s.z(v) >= 0 else tuple(-x for x in v) for v in V]
    for a, b in d['edges']: s.arc(W[a], W[b], stroke=BLUE, sw=1.5)
    for v in W: f.dot(s.xy(v), 8, INK)
    f.save()

def history():
    f = Art('history', 640, 500, 'Smallest known system and lower bounds over the years: 33 and 31 from above; 18, 21, 22, 23, 24, 25, 26, 27 and 28 from below, of which 25 and 28 are checked by programs proven correct, and provisionally 29')
    a = Axes(f, 44, 20, 560, 440, (1988.5, 2027.5), (15, 35)); a.ygrid([15, 20, 25, 30, 35]); a.xticks([1990, 2000, 2010, 2020]); a.bottom()
    steps = lambda L, end: [q for i, (x, y) in enumerate(L) for q in ((x, y), (L[i + 1][0] if i + 1 < len(L) else end, y))]
    up = [(1991, 33), (1993, 31)]; lo = [(2009, 18), (2014, 21), (2016, 22), (2022, 23), (2023, 24), (2026, 25), (2026.95, 28)]
    f.poly([a.p(*q) for q in [(2009, 31), (2027.3, 31)] + steps(lo, 2027.3)[::-1]], close=True, fill=BLUE2)
    a.plot(steps(up, 2027.3), ORANGE, 4); a.plot(steps(lo, 2027.3), BLUE, 4)
    for (x, y), c in [(q, ORANGE) for q in up] + [(q, AQUA if q[1] in (25, 28) else BLUE) for q in lo] + [((2026.95, 26), BLUE), ((2026.95, 27), BLUE)]: f.dot(a.p(x, y), 7, c)
    for x, y, dx, dy, an in ((1991, 33, 0, -14, 'middle'), (1993, 31, 24, -14, 'middle'), (2009, 18, -12, 7, 'end'), (2014, 21, -12, 7, 'end'), (2016, 22, -8, -10, 'end'), (2022, 23, 0, 36, 'middle'), (2023, 24, -8, -10, 'end'), (2026, 25, 6, 45, 'middle')):
        p = a.p(x, y); f.text(p[0] + dx, p[1] + dy, y, 20, INK, an, bold=True)
    for y, t, c, ink in ((26, '26 Yi Yu', BLUE, INK), (27, '27 ZchengH20', BLUE, INK), (28, '28 Kirchweger, Peitl, Szeider', AQUA, INK), (29, '29 provisional', 'var(--prov)', 'var(--prov)')):
        p = a.p(2026.95, y)
        if y == 29: f.add('<circle cx="%.1f" cy="%.1f" r="5.5" fill="var(--paper)" stroke="%s" stroke-width="3.5"/>' % (*p, c))
        f.add('<text x="%.1f" y="%.1f" font-size="17" font-weight="600" text-anchor="end" fill="%s">%s</text>' % (p[0] - 13, p[1] + 6, ink, t))
    f.save()
    svg = open(os.path.join(HERE, 'history.svg')).read().replace('font-size="12"', 'font-size="18"'); open(os.path.join(HERE, 'history.svg'), 'w').write(svg)

def gallery25():
    f = Art('order-25', 860, 500, 'All 31 candidates with 25 directions')
    for i, (n, E) in enumerate(cands(25)):
        T, X = split(n, E); x, y = 8 + 106 * (i % 8), 4 + 124 * (i // 8); P = nice(n, E, T, X, (x + 6, y + 6, 88, 108), seeds=(1,), it=350)
        for t in T: f.poly([P[v] for v in t], close=True, fill=BLUE3)
        f.path(''.join('M%.1f %.1fL%.1f %.1f' % (P[a] + P[b]) for a, b in X), stroke=AQUA, sw=1.6)
        for p in P: f.dot(p, 2, INK, 'none', 0)
    f.save()

def corners():
    """the odd-even rule on the directions with coordinates up to 3"""
    R = rays(3); col = {v: colour(v) for v in R}; f = Art('corners', 400, 444, 'Directions with whole coordinates up to 3, coloured by the odd-even rule; those with three odd coordinates have no colour')
    for a in R:
        for b in R:
            assert dot(a, b) or not col[a] == col[b] == 1
            c = cross(a, b)
            if a < b and dot(a, b) == 0 and None not in (col[a], col[b]):
                g = math.gcd(*c); c = [x // g for x in c]; c = tuple(c if next(x for x in c if x) > 0 else [-x for x in c])
                if colour(c) is not None: assert col[a] + col[b] + colour(c) == 1
    odd = [v for v in CK if all(round(x) % 2 for x in v)]; assert len(odd) == 4 and all(sorted(map(abs, v)) == [1, 1, 1] for v in odd)
    c = Cube(f, 200, 222, 212); c.draw(grid=())
    for v in R:
        p = c.at(v)
        if col[v] is None: f.line((p[0] - 4, p[1] - 4), (p[0] + 4, p[1] + 4), stroke=RED, sw=2); f.line((p[0] - 4, p[1] + 4), (p[0] + 4, p[1] - 4), stroke=RED, sw=2)
        else: f.dot(p, 5.5, ORANGE if col[v] else '#fff', INK, 1.2)
    f.save()

def altitudes():
    """three altitudes of a spherical triangle meet: ten directions, and the last right angle comes for free"""
    f = Art('altitudes', 400, 400, 'A triangle on a sphere whose three altitudes meet in one point'); s = Sphere(f, 200, 200, 188, (1, .75, .7)); s.base()
    N = [unit((.3, .3, 1)), unit((1, .12, .1)), unit((.2, 1, .25))]; up = lambda v: v if s.z(v) > 0 else tuple(-x for x in v)
    pole = [cross(N[(i + 1) % 3], N[(i + 2) % 3]) for i in range(3)]; alt = [cross(N[i], pole[i]) for i in range(3)]
    h = up(unit(cross(alt[0], alt[1]))); assert abs(dot(h, alt[2])) < 1e-12
    for i in range(3): s.arc(N[i], N[(i + 1) % 3], stroke=BLUE, sw=3)
    for i in range(3):
        foot = up(unit(cross(alt[i], pole[i]))); s.arc(N[i], foot, stroke=AQUA, sw=3)
    for v in N: f.dot(s.xy(v), 9, INK)
    f.dot(s.xy(h), 11, ORANGE); f.save()

def glueing():
    """Conway-Kochen as three theorems"""
    P = copies(CATALOGUE['A'], 31, E31); Q = copies(CATALOGUE['B'], 31, E31); vs = lambda c: {v for e in c for v in e}
    from itertools import combinations
    a, b = next((x, y) for x, y in combinations(Q, 2) if len(vs(P[0]) | vs(x) | vs(y)) == 31); done = set(); new = []
    for i, c in enumerate((P[0], a, b)):
        f = Art('theorem-%d' % (i + 1), 400, 444, 'The directions of the first %d theorems on the cube' % (i + 1)); q = Cube(f, 200, 222, 212); q.draw(grid=()); X = [q.at(v) for v in CK]
        for x, y in sorted(c): f.line(X[x], X[y], stroke=AQUA, sw=2.4)
        for v in range(31): on = v in vs(c); f.dot(X[v], 9 if on or v in done else 4, ORANGE if on and v not in done else INK if on or v in done else '#aab1b8')
        new.append(len(vs(c) - done)); done |= vs(c); f.save()
    assert new == [10, 11, 10]

def colourable(n, E):
    T, _ = split(n, sorted((min(e), max(e)) for e in E)); N = [set() for _ in range(n)]
    for a, b in E: N[a].add(b); N[b].add(a)
    def go(on, off):
        L = [[v for v in t if v not in off] for t in T if not set(t) & on]
        if not L: return True
        for v in min(L, key=len):
            if go(on | {v}, off | N[v]): return True
            off = off | {v}
        return False
    return go(frozenset(), frozenset())

def tolerance():
    """data for the slider: the smallest uncolourable sets known if a right angle may be off by a little"""
    out = []
    def add(V, E):
        V = [unit(v) for v in V]; tol = max(math.degrees(math.asin(min(1, abs(dot(V[a], V[b]))))) for a, b in E)
        assert not colourable(len(V), E); out.append({'n': len(V), 'off': round(tol, 2), 'rays': [[round(x, 4) for x in v] for v in V], 'pairs': [list(e) for e in sorted(tuple(sorted(e)) for e in E)]})
    for n in range(4, 26, 3):                             # a cone; see cone.py in robot-research/experiments/tolerance
        e, s2 = cone_eps(n); k = n // 3
        add([(math.sqrt(s2) * math.cos(2*pi*i/n), math.sqrt(s2) * math.sin(2*pi*i/n), math.sqrt(1 - s2)) for i in range(n)], {tuple(sorted((i, (i + d) % n))) for i in range(n) for d in (k, k + 1)})
    D = json.load(open(os.path.join(HERE, 'near-systems.json')))
    for n in ('26', '27'): add(D[n]['rays'], g6(D[n]['graph6'])[1])
    d = DATA['nearmiss']; add(d['rays'], [tuple(e) for e in d['edges']]); add(CK, E31)
    assert [o['n'] for o in out] == [4, 7, 10, 13, 16, 19, 22, 25, 26, 27, 30, 31] and all(a['off'] > b['off'] for a, b in zip(out, out[1:])) and out[-1]['off'] == 0
    open(os.path.join(HERE, '../static/js/tolerance-data.js'), 'w').write('// written by site/figures/make.py\nconst NEAR = %s;\n' % json.dumps(out, separators=(',', ':')))
    print([(o['n'], o['off']) for o in out])

if __name__ == '__main__':
    os.makedirs(os.path.join(HERE, '../static/js'), exist_ok=True)
    for g in (puzzle, rules, spin, cases, ckgraph, square, uncolourable, unembeddable, tree, triangles_first, cover, corners8, ring, sines, above, history, gallery25, corners, altitudes, glueing, tolerance):
        if len(sys.argv) < 2 or g.__name__ in sys.argv[1:]: g(); print(g.__name__)
