"""108b. Extend the decision and rank checks to overlap cost 15."""
from collections import Counter
from itertools import combinations
import sys

import sympy as sp
from sympy.polys.rings import ring

import geometry as geo

HERE = geo.HERE
sys.path.insert(0, str(HERE.parent/'local-freedom'))
import first_irrational as prior

CHARTS = """
19 aklid gkd bi mib jdb fgm emf hle clj
20 klmce dkc ble jcb amj fma he idh gfh
21 kmlda ida jai ekd clj flc bm heb gfb
28 blkga mga ham fkh ekf dgm cl jdc iec
40 bklah jkh ma nam ehm dme ild gli fng cjn
49 aklmf cmf jfc dm eld ide bm hib gjb
72 akolc do eod ml hdm fmh icf nci gen jng blm
57 ahgf ihg kgf mah dfm jmd lij bil ejl cke nak
65 afkh jkh lfk naj djn man ilm emi bhe gli cdg ohb
70 afgj kgj mfg oaj bjo lao iml dmi ckd hli ebh nkc
"""

R, A, B, T, U = ring('A,B,T,U', sp.ZZ)
O, I = R.zero, R.one
a, b, t, u = sp.symbols("A B T U")
CUBIC = 'afp alo beq bjo cdr ckn dim ehn fgm gjk hil'


def metric(p):
    return A*p[0], B*p[1], p[2]


def primitive(v):
    h = v[0].gcd(v[1]).gcd(v[2])
    assert h
    w = tuple(e//h for e in v)
    assert tuple(h*e for e in w) == v
    return w


def edges(g):
    return {chr(i+97)+chr(j+97) for i, j in combinations(range(len(g)), 2)
            if g[i] >> j & 1}


def edge(i, j):
    return ''.join(sorted([i, j]))


def reconstruct(g, start, *rules):
    unused = edges(g)
    if len(start) == 5:
        i, j, k, p, q = start
        begin = [(I, O, O), (O, I, O), (O, O, I), (O, I, I), (I, O, I)]
        required = {edge(i, j), edge(i, k), edge(j, k), edge(p, i), edge(q, j)}
    else:
        p, i, j, q = start
        begin = [(O, I, I), (I, O, O), (O, I, O), (I, O, I)]
        required = {edge(p, i), edge(i, j), edge(j, q)}
    assert required == {v for v in unused if all(x in start for x in v)}
    unused -= required
    v = dict(zip(start, begin))
    assert len(v) == len(start)
    free = iter((T, U))
    for x, *parents in rules:
        assert x not in v
        for y in parents:
            unused.remove(edge(x, y))
        if len(parents) == 2:
            v[x] = primitive(geo.cross(*(metric(v[y]) for y in parents)))
        else:
            assert len(start) == 5
            w = next(free)
            v[x] = [(O, I, w), (I, O, w), (I, w, O), (w, I, -B),
                    (I, w, -A)][start.index(parents[0])]
    assert sorted(v) == [chr(97+i) for i in range(len(g))]
    dots = {x+y: geo.product(metric(v[x]), v[y]) for x, y in edges(g)}
    assert {k for k in dots if dots[k]} == unused
    return {k: dots[k].as_expr() for k in unused}, v


def same(x, y):
    assert not sp.cancel(x-y), (x, y)


def quadratic(p, expected):
    assert sp.degree(p, t) == 2
    same(sp.discriminant(p, t), expected)


def check(idx, forms, v):
    def require(k, expr):
        same(forms[k]**2, expr**2)

    if idx == 19:
        require('ch', a**2*b*t*(b+t))
        # If T = -B, g and j are both perpendicular to b and d.
        same(geo.product(metric(v['g']), v['b']).as_expr().subs(t, -b), 0)
        for x, y in ('gd', 'jb', 'jd'):
            assert not geo.product(metric(v[x]), v[y])
    elif idx == 20:
        require('gi', a*(a*b+a+1))
    elif idx == 21:
        require('gh', a*b*(a**2+a*(t**2-t+1)+t**2))
    elif idx == 28:
        require('ij', a*b*(a**2*b+a*b*(2*t**2-t+1)+(a+b)*t**2))
    elif idx == 40:
        p = sp.cancel(forms['cf']/t)
        quadratic(p, -a*b*(4*(a+1)**2*(b+1)**2-a*b))
    elif idx == 49:
        p = (a*t**2*(a*u-b/2)**2+a*b**2*(b-t/2)**2
             + a*b**2*((u-t/2)**2+(1-t/2)**2)
             + a**2*b*(b+1)*(t**2+u**2)+2*a*b**3+b**4+b**3)
        require('gh', a*b*p)
    elif idx == 72:
        p = sp.cancel(forms['bj']/(a*b*t))
        h = (4*a**2*(b+1)*u**2+4*a*b*(u+b/2)**2
             + 7*a*b**3+11*a*b**2+4*a*b+4*b**3+4*b**2)
        quadratic(p, -a*(a+1)**2*(a*u-b)**2*(a*u**2+b**2+b)**2*h)
        z = b*(a*b+a+b)**2*(a*b*t-a+b*t)**2/a**2
        same(p.subs(u, b/a)**2, z**2)
        for x in v['i']:
            same(x.as_expr().subs({u: b/a, t: a/(b*(a+1))}), 0)
    elif idx == 57:
        require('cn', a*b**2)
    elif idx == 65:
        require('co', a**2*b**3*(a+1))
    elif idx == 70:
        require('en', a*b*(a+1)*(a*(b+1)**2-1))
        require('hn', b**2-a*b-a**2*(b+1)**2)
        verify_cubic(v)
    else:
        raise AssertionError(idx)


def verify_cubic(v):
    for x, y, z in ('paf', 'qbe', 'rcd'):
        v[x] = geo.cross(metric(v[y]), metric(v[z]))
    # Columns of the change to Cartesian coordinates have Gram matrix B D.
    h = geo.letters(CUBIC)
    m = b**3+b**2-1

    def reduce(x):
        return sp.rem(sp.expand(x), m, b)

    def convert(w):
        x, y, z = [r.as_expr().subs(a, b**4) for r in w]
        return tuple(map(reduce, (b**5*x-b*z, b*y, b**3*x+b**3*z)))

    cols = list(map(convert, [(I, O, O), (O, I, O), (O, O, I)]))
    for i, x in enumerate(cols):
        for j, y in enumerate(cols):
            assert not reduce(geo.product(x, y)-([b**5, b**2, b][i] if i == j else 0))
    p = [convert(v[k]) for k in sorted(v)]
    assert len(p) == len(h) and all(any(x) for x in p)
    for i, j in combinations(range(len(h)), 2):
        assert any(map(reduce, geo.cross(p[i], p[j])))
        assert bool(h[i] >> j & 1) == (not reduce(geo.product(p[i], p[j])))
    assert 42**3 % 101 == (1-42**2) % 101
    points = [tuple(int(r.subs(b, 42)) for r in w) for w in p]
    assert geo.independent(h, points)


def old_cases(graphs):
    cases = {3: 11, 6: 12, 17: 15, 36: 42}
    for line in prior.CASES.strip().splitlines():
        tags, rules = line.split('|')
        num, *words = tags.split()
        i = int(num)
        if i not in cases:
            continue
        g = geo.letters(' '.join(words))
        assert g == graphs[cases[i]]
        if i == 36:
            assert edges(g) == edges(geo.letters('bgl cfk dej aj ak al bi ci di eh fh gh'))
            continue
        prior.reconstruct(i, words, rules.strip())
        # The fourth ray is at distance three by a simple path from
        # each axis. A perpendicularity would give a four-cycle.
        axes = rules.strip()[:3]
        x = ord(rules.strip()[3])-97
        for y in axes:
            j = ord(y)-97
            assert any(g[x] >> z & g[j] >> w & g[z] >> w & 1
                       for z in range(len(g)) for w in range(len(g))
                       if len({x, j, z, w}) == 4)
    return set(cases.values())


def catalogue():
    table = geo.starts()
    for words in [geo.A, geo.Q]:
        g = geo.letters(words)
        table[geo.canon(g)] = g, 'no'
    graphs = {}
    negative = set()
    for line in (HERE/'starts15.txt').read_text().splitlines():
        labels, points = line.split('|')
        num, words = labels.split(' ', 1)
        i = int(num)
        assert i not in graphs
        g = graphs[i] = geo.letters(words)
        p = points.strip()
        if p in ['no', 'cubic']:
            assert (p == 'cubic') == (i == 70)
            negative.add(i)
        else:
            p = [tuple(map(int, x.split(','))) for x in p.split()]
            assert all(len(q) == 3 for q in p)
            assert geo.faithful(g, p) and geo.independent(g, p)
        k = geo.canon(g)
        assert (k in table) == (i == 1)
        table[k] = g, p
    assert len(table) == 78
    proved = old_cases(graphs)
    for line in CHARTS.strip().splitlines():
        num, *rules = line.split()
        i = int(num)
        check(i, *reconstruct(graphs[i], *rules))
        proved.add(i)
    assert negative == proved
    return table


def verify(lines):
    table = catalogue()
    seen = set()
    stats = Counter()
    h = geo.letters(CUBIC)
    for line in lines:
        g, bases = geo.parse(line)
        cost = 3*len(bases)-len(g)
        assert 5 <= cost <= 15
        core, ids, order = geo.peel(g)
        if not core:
            geo.place(g, ids, order, [])
            key = 'empty'
        elif not geo.signs(core):
            key = 'sign'
        else:
            k = geo.canon(core)
            seen.add(k)
            u, p = table[k]
            if isinstance(p, str):
                key = p
                if p == 'cubic':
                    assert geo.canon(g) == geo.canon(h)
            else:
                geo.place(g, ids, order, [p[i] for i in geo.match(core, u)])
                key = 'placed'
        stats[cost, key] += 1
    print('cost  total  empty  sign  no  placed  cubic')
    for c in sorted({i for i, _ in stats}):
        row = [stats[c, k] for k in ('empty', 'sign', 'no', 'placed', 'cubic')]
        print(c, sum(row), *row)
    assert seen == set(table)
    assert sum(stats.values()) == 5134
    assert stats[15, 'cubic'] == 1


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify(sys.stdin)
