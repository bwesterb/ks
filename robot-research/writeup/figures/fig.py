"""Small SVG drawing library for the write-up figures.  Python only, no packages."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__))
IMG = os.path.join(HERE, '..', 'img')
DATA = json.load(open(os.path.join(HERE, 'data.json')))
pi = math.pi

INK, SOFT, GRID, AXIS, PALE = '#191919', '#666666', '#e7e7e7', '#c2c2c2', '#f4f4f4'
BLUE, ORANGE, AQUA, RED = '#257de0', '#f47230', '#00b894', '#dc3c3d'
BLUE2, BLUE3 = '#cce3fd', '#9dc8f7'          # washes of blue
ORANGE2, AQUA2, RED2 = '#fde0d1', '#c9f0e7', '#f9d5d5'
# meaning of colours throughout: blue = bases, aqua = orthogonal pairs in no base,
# orange = colour 1 or the thing the figure is about, red = a failure

class Fig:
    def __init__(s, name, w, h, title, desc=''):
        s.name, s.w, s.h, s.o = name, w, h, []
        s.title, s.desc = title, desc
    def add(s, x): s.o.append(x)
    def path(s, d, fill='none', stroke='none', sw=1.5, dash=None, op=None, rule=None, cap='round'):
        a = '<path d="%s" fill="%s"' % (d, fill)
        if stroke != 'none': a += ' stroke="%s" stroke-width="%g" stroke-linejoin="round" stroke-linecap="%s"' % (stroke, sw, cap)
        if dash: a += ' stroke-dasharray="%s"' % dash
        if op is not None: a += ' opacity="%g"' % op
        if rule: a += ' fill-rule="%s"' % rule
        s.add(a + '/>')
    def poly(s, P, close=False, **k):
        if len(P) > 1: s.path('M' + 'L'.join('%.1f %.1f' % p for p in P) + ('Z' if close else ''), **k)
    def line(s, a, b, stroke=INK, sw=1.5, **k): s.poly([a, b], stroke=stroke, sw=sw, **k)
    def dot(s, p, r=5, fill=INK, stroke='#fff', sw=2, op=None):
        s.add('<circle cx="%.1f" cy="%.1f" r="%g" fill="%s" stroke="%s" stroke-width="%g"%s/>' % (
            p[0], p[1], r, fill, stroke, sw, '' if op is None else ' opacity="%g"' % op))
    def rect(s, x, y, w, h, fill=PALE, r=0, stroke='none', sw=1):
        s.add('<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" rx="%g" fill="%s"%s/>' % (
            x, y, w, h, r, fill, '' if stroke == 'none' else ' stroke="%s" stroke-width="%g"' % (stroke, sw)))
    def text(s, x, y, t, size=13, fill=INK, anchor='start', bold=False, italic=False, rot=None):
        t = str(t).replace('&', '&amp;').replace('<', '&lt;')
        s.add('<text x="%.1f" y="%.1f" font-size="%g" fill="%s" text-anchor="%s"%s%s%s>%s</text>' % (
            x, y, size, fill, anchor, ' font-weight="600"' if bold else '', ' font-style="italic"' if italic else '',
            ' transform="rotate(%g %.1f %.1f)"' % (rot, x, y) if rot else '', t))
    def lines(s, x, y, ts, dy=17, **k):
        for i, t in enumerate(ts): s.text(x, y + i * dy, t, **k)
    def arrow(s, a, b, stroke=SOFT, sw=1.5, head=7, **k):
        s.line(a, b, stroke=stroke, sw=sw, **k)
        t = math.atan2(b[1] - a[1], b[0] - a[0])
        s.poly([(b[0] - head * math.cos(t + u), b[1] - head * math.sin(t + u)) for u in (.45,)] + [b] +
               [(b[0] - head * math.cos(t - .45), b[1] - head * math.sin(t - .45))], stroke=stroke, sw=sw)
    def cross(s, p, r=7, stroke=RED, sw=3):
        s.line((p[0] - r, p[1] - r), (p[0] + r, p[1] + r), stroke=stroke, sw=sw)
        s.line((p[0] - r, p[1] + r), (p[0] + r, p[1] - r), stroke=stroke, sw=sw)
    def tick(s, p, r=7, stroke='#0aac23', sw=3):
        s.poly([(p[0] - r, p[1]), (p[0] - r / 3, p[1] + r * .7), (p[0] + r, p[1] - r * .7)], stroke=stroke, sw=sw)
    def key(s, x, y, items, gap=22, size=12.5, horizontal=False):
        """legend: items are (kind, colour, text), kind in dot ring line dash box"""
        for kind, col, t in items:
            if kind == 'dot': s.dot((x + 7, y - 4), 6, col)
            if kind == 'ring': s.dot((x + 7, y - 4), 5, '#fff', col, 1.6)
            if kind == 'line': s.line((x, y - 4), (x + 15, y - 4), stroke=col, sw=2.5)
            if kind == 'dash': s.line((x, y - 4), (x + 15, y - 4), stroke=col, sw=1.6, dash='4 3')
            if kind == 'box': s.rect(x, y - 11, 14, 14, col, 3)
            s.text(x + 22, y, t, size, SOFT)
            if horizontal: x += 22 + 6.9 * size / 12.5 * len(t) + 18
            else: y += gap
    def save(s):
        os.makedirs(IMG, exist_ok=True)
        head = ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d" role="img" '
                'font-family="system-ui, -apple-system, \'Segoe UI\', \'DejaVu Sans\', sans-serif">\n<title>%s</title>\n'
                '<rect width="%d" height="%d" rx="10" fill="#ffffff"/>\n') % (
                s.w, s.h, s.w, s.h, s.title.replace('&', '&amp;').replace('<', '&lt;'), s.w, s.h)
        open(os.path.join(IMG, s.name + '.svg'), 'w').write(head + '\n'.join(s.o) + '\n</svg>\n')

# ---------------------------------------------------------------- vectors
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def unit(a):
    n = math.sqrt(dot(a, a)); return tuple(x / n for x in a)
def g6(s):
    d = [ord(c) - 63 for c in s.strip()]
    n = d[0]; bits = [(x >> k) & 1 for x in d[1:] for k in range(5, -1, -1)]
    return n, [p for p, b in zip([(i, j) for j in range(n) for i in range(j)], bits) if b]
def triangles(n, E):
    S = set(E)
    return [(a, b, c) for a, b in sorted(E) for c in range(b + 1, n) if (a, c) in S and (b, c) in S]
def split(n, E):
    """triangles, and the edges in no triangle"""
    T = triangles(n, E); used = {p for a, b, c in T for p in ((a, b), (a, c), (b, c))}
    return T, [e for e in E if e not in used]
def graph(V, tol=1e-9):
    return [(i, j) for j in range(len(V)) for i in range(j) if abs(dot(V[i], V[j])) < tol]

# ---------------------------------------------------------------- known systems
LM = os.path.join(HERE, '../../experiments/local-minimality/')
def system(name):
    """conway-kochen (ck31) or Peres (peres33): rays with entries a + b sqrt(d)"""
    L = [l for l in open(LM + name + '.txt').read().split('\n') if l.strip()]; d = math.sqrt(int(L[0]))
    return [tuple(a[i] + a[i + 1] * d for i in (0, 2, 4)) for a in (list(map(int, l.split())) for l in L[1:])]

# ---------------------------------------------------------------- the sphere
class Sphere:
    """orthographic view of the unit sphere; look = direction towards the viewer"""
    def __init__(s, f, cx, cy, r, look=(1, .55, .45), up=(0, 0, 1)):
        s.f, s.cx, s.cy, s.r = f, cx, cy, r
        s.k = unit(look); s.i = unit(cross(up, s.k)); s.j = cross(s.k, s.i)
    def xy(s, p): return (s.cx + s.r * dot(p, s.i), s.cy - s.r * dot(p, s.j))
    def z(s, p): return dot(p, s.k)
    def base(s, fill='#fafafa', stroke=AXIS):
        s.f.dot((s.cx, s.cy), s.r, fill, stroke, 1.2)
    def curve(s, P, back=False, **k):
        run = []
        for p in P:
            if (s.z(p) >= -1e-9) != back: run.append(s.xy(p))
            elif run: s.f.poly(run, **k); run = []
        s.f.poly(run, **k)
    def circle(s, v, rad, back=False, n=180, **k):
        v = unit(v); a = unit(cross(v, (0, 0, 1) if abs(v[2]) < .9 else (1, 0, 0))); b = cross(v, a)
        P = [tuple(math.cos(rad) * v[i] + math.sin(rad) * (math.cos(t) * a[i] + math.sin(t) * b[i]) for i in range(3))
             for t in (2 * pi * m / n for m in range(n + 1))]
        # start where the curve is hidden, so that the visible part is one piece
        m = next((m for m in range(n) if (s.z(P[m]) < 0) != back), 0)
        s.curve(P[m:-1] + P[:m + 1], back, **k)
    def arc(s, a, b, n=40, **k):
        a, b = unit(a), unit(b); w = math.acos(max(-1, min(1, dot(a, b))))
        s.curve([tuple((math.sin((1 - t) * w) * x + math.sin(t * w) * y) / math.sin(w) for x, y in zip(a, b))
                 for t in (m / n for m in range(n + 1))], **k)
    def region(s, g, step=2.0, **k):
        """fill {g > 0}; g is continuous on the sphere.  Contours by marching squares."""
        N = int(s.r / step) + 2
        def h(ix, iy):
            x, y = ix / (N - 2), iy / (N - 2); q = 1 - x * x - y * y
            if q < 0: return min(-1e-6, q)
            z = math.sqrt(q)
            return min(g(tuple(x * a + y * b + z * c for a, b, c in zip(s.i, s.j, s.k))), q + 1e-9)
        to = lambda p: (s.cx + p[0] * s.r / (N - 2), s.cy - p[1] * s.r / (N - 2))
        fill_contours(s.f, h, range(-N, N + 1), range(-N, N + 1), to, **k)

def fill_contours(f, h, X, Y, to, **k):
    V = {(x, y): h(x, y) for x in X for y in Y}
    nxt = {}
    def cut(a, b):
        u, v = V[a], V[b]; t = u / (u - v)
        return (a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1]))
    pts = {}
    for x in X[:-1]:
        for y in Y[:-1]:
            C = [(x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1)]; pos = [V[c] > 0 for c in C]
            if all(pos) or not any(pos): continue
            out, inn = [], []                      # edges where the boundary leaves / enters the region
            for m in range(4):
                a, b = C[m], C[(m + 1) % 4]
                if pos[m] != pos[(m + 1) % 4]:
                    key = (min(a, b), max(a, b)); pts[key] = cut(*key)
                    (out if pos[m] else inn).append(key)
            if len(out) == 1: nxt.setdefault(out[0], []).append(inn[0])
            else:                                   # saddle: decide by the mean
                mid = sum(V[c] for c in C) > 0
                o0 = out[0]; i0 = next(i for i in inn if set(i) & set(o0) and any(V[c] > 0 for c in set(i) & set(o0)))
                i1 = next(i for i in inn if i != i0)
                for o, i in ((out[0], i1 if mid else i0), (out[1], i0 if mid else i1)): nxt.setdefault(o, []).append(i)
    d = []
    while nxt:
        a = next(iter(nxt)); loop = [a]
        while a in nxt:
            b = nxt[a].pop()
            if not nxt[a]: del nxt[a]
            a = b
            if a == loop[0]: break
            loop.append(a)
        P = [to(pts[e]) for e in loop]
        Q = [P[0]]
        for p in P[1:]:
            if abs(p[0] - Q[-1][0]) + abs(p[1] - Q[-1][1]) > .25: Q.append(p)
        if len(Q) > 2: d.append('M' + 'L'.join('%.1f %.1f' % p for p in Q) + 'Z')
    if d: f.path(''.join(d), rule='evenodd', **k)

# ---------------------------------------------------------------- the cube picture
class Cube:
    """rays as points on the three visible faces of a cube with half-edge 1"""
    def __init__(s, f, cx, cy, size): s.f, s.cx, s.cy, s.a = f, cx, cy, size
    def xy(s, p):                                    # isometric, viewer at (1,1,1)
        c = math.cos(pi / 6)
        return (s.cx + s.a * c * (p[1] - p[0]) * .5, s.cy + s.a * (.5 * (p[0] + p[1]) - p[2]) * .5)
    def at(s, v):
        """representative of the ray on a visible face"""
        m = max(abs(x) for x in v); v = [x / m for x in v]
        if max(v) < 1 - 1e-9: v = [-x for x in v]
        # on an edge or corner two or three faces apply; prefer one with +1
        return s.xy(v)
    def draw(s, grid=(-.5, 0, .5), faces=('#fbfbfb', '#f3f6fa', '#eef1f5')):
        F = (lambda u, v: (1, u, v), lambda u, v: (u, 1, v), lambda u, v: (u, v, 1))
        for g, fill in zip(F, (faces[1], faces[2], faces[0])):
            s.f.poly([s.xy(g(*q)) for q in ((-1, -1), (1, -1), (1, 1), (-1, 1))], close=True, fill=fill, stroke=AXIS, sw=1.3)
            for t in grid:
                s.f.line(s.xy(g(t, -1)), s.xy(g(t, 1)), stroke='#dfe3e8', sw=1)
                s.f.line(s.xy(g(-1, t)), s.xy(g(1, t)), stroke='#dfe3e8', sw=1)

# ---------------------------------------------------------------- charts
class Axes:
    def __init__(s, f, x, y, w, h, xr, yr, xlog=False, ylog=False):
        s.f, s.x, s.y, s.w, s.h, s.xr, s.yr, s.xl, s.yl = f, x, y, w, h, xr, yr, xlog, ylog
    def _t(s, v, r, lg): return (math.log(v / r[0]) / math.log(r[1] / r[0])) if lg else (v - r[0]) / (r[1] - r[0])
    def X(s, v): return s.x + s.w * s._t(v, s.xr, s.xl)
    def Y(s, v): return s.y + s.h * (1 - s._t(v, s.yr, s.yl))
    def p(s, a, b): return (s.X(a), s.Y(b))
    def ygrid(s, vals, labels=None):
        for v, l in zip(vals, labels or vals):
            s.f.line((s.x, s.Y(v)), (s.x + s.w, s.Y(v)), stroke=GRID, sw=1)
            s.f.text(s.x - 8, s.Y(v) + 4, l, 12, SOFT, 'end')
    def xgrid(s, vals, labels=None):
        for v, l in zip(vals, labels or vals):
            s.f.line((s.X(v), s.y), (s.X(v), s.y + s.h), stroke=GRID, sw=1)
            s.f.text(s.X(v), s.y + s.h + 18, l, 12, SOFT, 'middle')
    def xticks(s, vals, labels=None):
        for v, l in zip(vals, labels or vals): s.f.text(s.X(v), s.y + s.h + 18, l, 12, SOFT, 'middle')
    def bottom(s): s.f.line((s.x, s.y + s.h), (s.x + s.w, s.y + s.h), stroke=AXIS, sw=1.2)
    def titles(s, x='', y=''):
        if x: s.f.text(s.x + s.w / 2, s.y + s.h + 38, x, 12.5, SOFT, 'middle')
        if y: s.f.text(s.x - 8, s.y - 14, y, 12.5, SOFT)
    def plot(s, P, col=BLUE, sw=2, dots=0, **k):
        s.f.poly([s.p(*q) for q in P], stroke=col, sw=sw, **k)
        if dots:
            for q in P: s.f.dot(s.p(*q), dots, col)
    def ref(s, v, label, col=SOFT, anchor='end'):
        s.f.line((s.x, s.Y(v)), (s.x + s.w, s.Y(v)), stroke=col, sw=1.5, dash='6 4')
        s.f.text(s.x + s.w if anchor == 'end' else s.x + 4, s.Y(v) - 6, label, 12, SOFT, anchor)
    def col(s, v, y, w=22, fill=BLUE, y0=None, label=None):
        a, b = s.Y(y), s.Y(s.yr[0] if y0 is None else y0); x = s.X(v) - w / 2; r = min(4, max(0, b - a))
        s.f.path('M%.1f %.1fV%.1fQ%.1f %.1f %.1f %.1fH%.1fQ%.1f %.1f %.1f %.1fV%.1fZ' % (
            x, b, a + r, x, a, x + r, a, x + w - r, x + w, a, x + w, a + r, b), fill=fill)
        if label is not None: s.f.text(s.X(v), a - 6, label, 12, INK, 'middle')
def hbar(f, x, y, w, h=18, fill=BLUE):
    r = min(4, w / 2)
    f.path('M%.1f %.1fh%.1fq%g 0 %g %gv%gq0 %g -%g %gh-%.1fZ' % (x, y, w - r, r, r, r, h - 2 * r, r, r, r, w - r), fill=fill)

# ---------------------------------------------------------------- graphs
def layout(n, E, T=(), seed=1, it=1500, ideal=1.0):
    """force layout; edges in triangles pull harder"""
    import random
    R = random.Random(seed); P = [[R.gauss(0, 1), R.gauss(0, 1)] for _ in range(n)]
    tri = {p for a, b, c in T for p in ((a, b), (a, c), (b, c))}
    for s in range(it):
        t = .12 * (1 - s / it) + .002; F = [[0, 0] for _ in range(n)]
        for i in range(n):
            for j in range(i):
                dx, dy = P[i][0] - P[j][0], P[i][1] - P[j][1]; q = dx * dx + dy * dy + 1e-6; g = .35 / q
                F[i][0] += g * dx; F[i][1] += g * dy; F[j][0] -= g * dx; F[j][1] -= g * dy
        for a, b in E:
            dx, dy = P[a][0] - P[b][0], P[a][1] - P[b][1]; d = math.hypot(dx, dy) + 1e-9
            g = d * (1.6 if (a, b) in tri else .45)
            F[a][0] -= g * dx; F[a][1] -= g * dy; F[b][0] += g * dx; F[b][1] += g * dy
        for i in range(n):
            m = math.hypot(*F[i]) + 1e-9; u = min(m * .05, t)
            P[i][0] += F[i][0] / m * u; P[i][1] += F[i][1] / m * u
    return P
def fit(P, x, y, w, h):
    a, b = min(p[0] for p in P), max(p[0] for p in P); c, d = min(p[1] for p in P), max(p[1] for p in P)
    k = min(w / (b - a), h / (d - c))
    return [(x + w / 2 + k * (p[0] - (a + b) / 2), y + h / 2 + k * (p[1] - (c + d) / 2)) for p in P]
def draw_graph(f, P, T, X, r=5, tri=True, extra=AQUA, vcol=None, sw=1.6):
    for t in T:
        f.poly([P[v] for v in t], close=True, fill=BLUE2 if tri else 'none', stroke=BLUE, sw=sw, op=None)
    for a, b in X: f.line(P[a], P[b], stroke=extra, sw=sw)
    for v, p in enumerate(P): f.dot(p, r, (vcol or {}).get(v, INK), '#fff', 1.5)
