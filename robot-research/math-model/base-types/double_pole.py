"""Two high rays at order 29 or 30. See 056v for the four cases."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import tempfile
import os
import subprocess

from six import INTERIOR, replace_once

HERE = Path(__file__).resolve().parent
WORDS = ('012', '013', '023', '123')
SIGNS = (None, ('01', '23'), ('02', '13'), ('03', '12'))


def slots(s, pair):
    # A nonnegative index names an existing pair, negative an
    # unpaired normal. Sign 0 is the positive projection.
    def go(t, numpairs, numfree):
        if len(t) == s:
            yield t
            return
        j = t[-1][0] if t else 0
        for sign in range(j, 2):
            for v in range(-numfree-1, min(numpairs+1, pair)):
                if v >= 0 and (sign, v) in t:
                    continue
                if v < 0 and ((1-sign, v) in t or t.count((sign, v)) >= 2):
                    continue
                yield from go(t+((sign, v),), max(numpairs, v+1), max(numfree, -v))
    yield from go((), 0, 0)


def patterns():
    # Case A to D (1 to 4), H1 pairs, H3 pair besides y and its mate,
    # s1, s2, extra H3 side mode. Modes are 0 none, 1 mate of y,
    # 2 or 3 unpaired of positive or negative sign.
    yield 1, 3, False, 2, 0, 0
    yield 2, 3, True, 1, 0, 0
    yield 3, 3, True, 1, 0, 0
    for s1, s2, mode in product(range(1, 3), range(2), range(4)):
        if s1+s2+(mode != 0) <= 2:
            yield 3, 3, False, s1, s2, mode
    for s1, s2, mode in product(range(1, 4), range(1, 4), range(4)):
        if s1+s2+(mode != 0) <= 6:
            yield 4, 2, False, s1, s2, mode


def skeletons(kind, pair, other, s1, s2, mode):
    for first in slots(s1, pair):
        if sum(i == 0 for i, v in first)*2 < s1:
            continue
        for second in slots(s2, 0):
            axes = {'x': 1}
            if kind == 4:
                axes['a'] = 2
            if kind >= 2:
                axes['h'] = 3
            normal = {'y': 3}
            fixed = []
            sides = []
            for j in range(pair):
                normal[f'P{j}'] = 1
                normal[f'N{j}'] = -1
                fixed.append(('x', f'P{j}', f'N{j}'))
            if other:
                normal['u'], normal['v'] = 3, -3
                fixed.append(('h', 'u', 'v'))
            if kind >= 3:
                normal['b'] = -3
                fixed.append(('h', 'y', 'b'))
            if kind == 4:
                fixed.append(('x', 'a', 'h'))
            ys = 3 if kind <= 2 else 2
            sides.extend([('y', '03')]*ys)
            for i, channel in enumerate((first, second), 1):
                for sign, v in channel:
                    if v >= 0:
                        tag = ('P', 'N')[sign]+str(v)
                    else:
                        tag = f'w{i}_{v}'
                        normal[tag] = (-1 if sign else 1)*i
                    sides.append((tag, SIGNS[i][sign]))
            if mode == 1:
                sides.append(('b', '12'))
            if mode >= 2:
                normal['z'] = 3 if mode == 2 else -3
                sides.append(('z', SIGNS[3][mode-2]))
            g = 12-len(fixed)-len(sides)
            for interior in combinations_with_replacement(WORDS, g):
                if kind <= 3:
                    if len(set(interior)) != 4:
                        continue
                else:
                    if any(all(u in w for w in interior) and
                           any(all(u in w for tag, w in sides if abs(normal[tag]) == i)
                               for i in range(1, 4))
                           for u in '0123'):
                        continue
                yield axes, normal, fixed, sides+[(None, w) for w in interior]


def repeat(slots, p):
    # All coincidences of interiors are disjoint pairs here.
    if not p:
        yield {}
        return
    occ = [(j, d) for j, (_, w) in enumerate(slots) for d in w]
    candidates = [((j, d), (k, d)) for j, d in occ for k in range(j+1, len(slots))
                  if d in slots[k][1] and (slots[j][0] is None or slots[j][0] != slots[k][0])]
    for subset in combinations(candidates, p):
        if len(set(sum(subset, ()))) != 2*p:
            continue
        if len(set((x[0], y[0]) for x, y in subset)) != p:
            continue
        use = Counter(j for j, d in sum(subset, ()))
        if any(slots[j] == slots[j+1] and use[j] < use[j+1] for j in range(len(slots)-1)):
            continue
        yield {y: x for x, y in subset}


def cases(kind, N, axi, norm, fix, sides):
    n = N-len(axi)-len(norm)
    p = sum(len(w) for tag, w in sides)-n
    if n < 15 or p < 0:
        return
    assert n <= 22 and p <= 3
    border = n+len(norm)
    ix = {tag: n+j for j, tag in enumerate(list(norm)+list(axi))}
    xy = (ix['x'], ix['y'])
    assert ix['y'] == n
    r0 = Counter(x for B in fix for x in B)+Counter(tag for tag, w in sides if tag is not None)
    nx = sum(r0[v] > 1 for B in fix if 'x' in B for v in B if v != 'x')
    for links in repeat(sides, p):
        if kind <= 2:
            # Put the star with more shared mates at x.
            ny = sum(sides[i][0] == 'y' for i, d in links.values())
            if ny > nx:
                continue
        obj = [(j, d) for j, (_, w) in enumerate(sides) for d in w if (j, d) not in links]
        assert len(obj) == n
        colour = ''.join(d for j, d in obj)
        bases = [tuple(ix[v] for v in B) for B in fix]+[
            tuple(obj.index(links.get((j, d), (j, d))) for d in w)+((ix[tag],) if tag else ())
            for j, (tag, w) in enumerate(sides)]
        r = Counter(sum(bases, ()))
        assert len(r) == N and {x for x in r if r[x] > 2} == set(xy)
        adj = [set() for _ in range(N)]
        edges = []
        for B in bases:
            edges.extend(combinations(B, 2))
        if len(set(tuple(sorted(e)) for e in edges)) != 36:
            continue
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        for tag, i in axi.items():
            a = ix[tag]
            for w in [*axi, *norm]:
                b = ix[w]
                if a == b or (w in norm and abs(norm[w]) != i) or b in adj[a]:
                    continue
                adj[a].add(b)
                adj[b].add(a)
                edges.append((a, b))
        if any(len(adj[u] & adj[v]) > 1 for u, v in combinations(range(N), 2)):
            continue
        if sum(bool(adj[u] & adj[v]) for u, v in edges) != 36:
            continue
        line = (N, kind, n, border, colour, *norm.values(), *axi.values(), *sum(bases, ()))
        yield ' '.join(map(str, line))+'\n'


def instances():
    data = {}
    for params in patterns():
        kind = params[0]
        for skel in skeletons(*params):
            for N in (29, 30):
                data.setdefault((kind, N), set()).update(cases(kind, N, *skel))
    return {tag: sorted(lines) for tag, lines in data.items() if lines}


def compile_check(work):
    # Use up to 22 interiors. Signed orders use one bit per signed
    # logarithm, so 44 bits suffice in each coordinate.
    h = (INTERIOR/'log_order.hpp').read_text()
    h = replace_once(h, 'static_assert(Limit<=14);', 'static_assert(Limit<=22);')
    h = replace_once(h, '0x55555555', '0x5555555555555555ULL')
    h = replace_once(h, '0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL')
    h = replace_once(h, 'MaxEdges=45', 'MaxEdges=80')
    (work/'log_order.hpp').write_text(h)
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                    '-I', work, HERE/'double_pole.cpp', '-o', work/'double'], check=True)

def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    data = instances()
    count = {tag: len(lines) for tag, lines in data.items()}
    print(count, flush=True)
    assert count == {(1, 29): 3529, (1, 30): 579, (2, 29): 521, (2, 30): 140,
                     (3, 29): 41032, (3, 30): 4828, (4, 29): 7589, (4, 30): 642}
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        compile_check(work)
        for tag in sorted(data):
            print(tag, flush=True)
            out = subprocess.check_output([work/'double'], input=''.join(data[tag]).encode('ascii'))
            if out:
                print(out[:2000].decode('ascii'))
                raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__ == '__main__':
    main()
