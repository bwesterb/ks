"""057zi. Generate and check frames around a fourfold ray at T = 13."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
WORDS = ('012', '013', '023', '123')
SIGNS = (None, ('01', '23'), ('02', '13'), ('03', '12'))


def label(word):
    return int(word[0]) ^ int(word[1]) if len(word) == 2 else 0


def put(s, n):
    """Place s sides at n existing pairs or additional unpaired normals."""
    def go(t, nxt, fresh):
        if len(t) == s:
            yield t
            return
        for sign in range(t[-1][0] if t else 0, 2):
            for v in range(-fresh-1, min(nxt+1, n)):
                if v < 0 and (1-sign, v) in t:
                    continue
                yield from go(t+((sign, v),), max(nxt, v+1), max(fresh, -v))
    yield from go((), 0, 0)


def repeats(words, ns, p, b, triples):
    """Identify p excess interior occurrences by pairs and possibly threes."""
    L = len(words)
    side = tuple(label(w) for w in words)
    link = [0]*L
    for j, k in combinations(range(L), 2):
        if side[j] and words[j] == words[k] and ns[j] == ns[k]:
            link[j] |= 1 << k
            link[k] |= 1 << j
    pos = []
    for m in ((3, 2) if triples else (2,)):
        if p < m-1:
            continue
        for js in combinations(range(L), m):
            planes = [side[j] for j in js if side[j]]
            if m == 3 and b == 3 and 1 not in planes:
                continue
            if len(set(planes)) < len(planes):
                continue
            for c in words[js[0]]:
                if all(c in words[j] for j in js):
                    pos.append((int(c), js))
    used = [0]*L

    def add(rem, ix, rep):
        if rem == 0:
            yield rep
            return
        for w in range(ix, len(pos)):
            c, js = pos[w]
            if len(js) > rem+1:
                continue
            if any(used[j] >> c & 1 for j in js):
                continue
            # A previous path of length 1, 2 or 3 gives two intersections
            # or a forbidden short cycle after this identification.
            if any(link[j] >> k & 1 or link[j] & link[k] or
                   any(link[a] & link[k] for a in range(L) if link[j] >> a & 1)
                   for j, k in combinations(js, 2)):
                continue
            for j, k in permutations(js, 2):
                link[j] |= 1 << k
            for j in js:
                used[j] |= 1 << c
            yield from add(rem+1-len(js), w+1, rep+((c, js),))
            for j, k in permutations(js, 2):
                link[j] ^= 1 << k
            for j in js:
                used[j] ^= 1 << c
    yield from add(p, 0, ())


def record(N, kind, axes, normal, fixed, tail, rep):
    # Number interiors first, then signed normals, then present axes.
    dup = {(j, i): min(a) for i, a in rep for j in a}
    occ = [[(int(c), dup.get((j, int(c)), j)) for c in w] for j, (_, w) in enumerate(tail)]
    allv = sorted(set(sum(occ, [])))
    colour = ''.join(str(c) for c, _ in allv)
    n = len(allv)
    assert n+len(normal)+len(axes) == N
    ix = {tag: n+j for j, tag in enumerate(list(normal)+list(axes))}
    bs = [tuple(ix[tag] for tag in B) for B in fixed]+[
        tuple(allv.index(a) for a in v)+((ix[tag],) if tag else ())
        for (tag, w), v in zip(tail, occ)]
    assert len(bs) == 13
    edges = {tuple(sorted(e)) for B in bs for e in combinations(B, 2)}
    if len(edges) != 39:
        return
    for tag, i in axes.items():
        for w in [*axes, *normal]:
            if w == tag or (w in normal and abs(normal[w]) != i):
                continue
            edges.add(tuple(sorted((ix[tag], ix[w]))))
    adj = [0]*N
    for a, d in edges:
        adj[a] |= 1 << d
        adj[d] |= 1 << a
    if any((adj[a] & adj[d]).bit_count() > 1 for a, d in combinations(range(N), 2)):
        return
    if sum(bool(adj[a] & adj[d]) for a, d in edges) != 39:
        return
    rec = (N, kind, n, n+len(normal), colour, *normal.values(), *axes.values(), *sum(bs, ()))
    return ' '.join(map(str, rec))+'\n'


def stars(N, kind):
    """Cases C and D. X is axis 1, W is the positive normal in plane 3."""
    pairs = 4 if kind == 3 else 3
    for first in put(2, pairs):
        # After fixing W to use 03, we may still reflect axis 3.
        if not any(sign == 0 for sign, v in first):
            continue
        H = (kind == 4)+len(set(it for it in first if it[1] >= 0))
        E = (kind == 3)+len(set(it for it in first if it[1] < 0))
        if H < 31-N or H+E < 2:
            continue
        for s2 in ((0,) if kind == 3 else (1, 2)):
            for second in put(s2, 0):
                axes = {'x': 1, 'h': 3} if kind == 3 else {'x': 1, 'a': 2, 'h': 3}
                normal = {'w': 3, 'd': -3}
                fixed = []
                for j in range(pairs):
                    normal[f'P{j}'] = 1
                    normal[f'N{j}'] = -1
                    fixed.append(('x', f'P{j}', f'N{j}'))
                if kind == 4:
                    fixed.append(('x', 'a', 'h'))
                fixed.append(('h', 'w', 'd'))
                sides = [('w', '03')]*2
                for i, channel in enumerate((first, second), 1):
                    for sign, v in channel:
                        if v >= 0:
                            tag = ('P', 'N')[sign]+str(v)
                        else:
                            tag = f'w{i}_{v}'
                            normal[tag] = (-1 if sign else 1)*i
                        sides.append((tag, SIGNS[i][sign]))
                g = 4-s2
                if kind == 4 and g < (3 if min(len(set(first)), len(set(second))) == 1 else 2):
                    continue
                for pure in combinations_with_replacement(WORDS, g):
                    if kind == 3:
                        if len(set(pure)) != 4:
                            continue
                    elif any(all(u in w for w in pure) and
                             any(all(u in w for tag, w in sides if abs(normal[tag]) == i)
                                 for i in range(1, 4)) for u in '0123'):
                        continue
                    tail = sides+[(None, w) for w in pure]
                    m = N-len(axes)-len(normal)
                    p = sum(len(w) for tag, w in tail)-m
                    if m < 15 or p < 0:
                        continue
                    assert p <= 3
                    yield axes, normal, fixed, tail, p


def double(N, kind):
    for axes, norm, fix, tail, p in stars(N, kind):
        ns, words = zip(*tail)
        for rep in repeats(words, ns, p, 3, True):
            used = Counter(j for c, a in rep for j in a)
            if any(tail[j] == tail[j+1] and used[j] < used[j+1] for j in range(len(tail)-1)):
                continue
            rec = record(N, kind, axes, norm, fix, tail, rep)
            if rec:
                yield rec


def skeletons(r):
    """Cases E, F and G. All three pair contexts use mates of X."""
    q, y, z = r
    L = 11-y-z
    for s in product(range(L-5), repeat=3):
        g = L-sum(s)
        if s[0]+y+z-2 != 3:
            continue
        if (not s[1] or not s[2]) and z == 1:
            continue
        for channels in product(*(put(u, k-1) for u, k in zip(s, r))):
            widths = [len(set(t)) for t in channels]
            first = channels[0]
            if any(v < 0 for sign, v in first):
                continue
            if any(v >= 0 and channel.count((sign, v)) > 1
                   for channel in channels[1:] for sign, v in channel):
                continue
            if any(sum(v == j for sign, v in first) > y+z-2 for j in range(q-1)):
                continue
            if g < (4 if min(widths) == 0 else 3 if widths.count(1) >= 2 else
                    2 if widths.count(1) else 0):
                continue
            sides = tuple(SIGNS[i][t] for i, group in enumerate(channels, 1) for t, v in group)
            ns = (None,)*g+tuple(v for group in channels for _, v in group)
            free = sum(len(set(v for _, v in group if v < 0)) for group in channels)
            m = 30-3-2*(sum(r)-3)-free
            p = 3*L-sum(s)-m
            if m < 15 or p < 0:
                continue
            assert p <= 3
            for interior in combinations_with_replacement(WORDS, g):
                if any(all(u in v for v in interior) and
                       any(all(u in SIGNS[i][t] for t, _ in group)
                           for i, group in enumerate(channels, 1)) for u in '0123'):
                    continue
                yield interior+sides, ns, p


def orbit(words, ns, swap):
    """As in 056ad, quotient words and normal identifications first."""
    L = len(words)

    def code(shift, perm):
        f = [perm[i] ^ shift for i in range(4)]
        image = [''.join(sorted(str(f[int(c)]) for c in w)) for w in words]
        marked = tuple((w, 0 if ns[j] is None else (-1 if ns[j] < 0 else 1))
                       for j, w in enumerate(image))
        target = tuple(sorted(marked))
        slots = [tuple(j for j, w in enumerate(marked) if w == v)
                 for v in sorted(set(target))]
        same = [(j, l) for j, l in combinations(range(L), 2)
                if ns[j] is not None and ns[j] == ns[l] and label(words[j]) == label(words[l])]
        for parts in product(*(permutations(a) for a in slots)):
            order = sum(parts, ())
            tau = tuple(order.index(j) for j in range(L))
            sig = target, tuple(sorted(tuple(sorted((tau[a], tau[b]))) for a, b in same))
            yield sig, (f, tau)
    perms = [(0, 1, 2, 3)]
    if swap:
        perms.append((0, 1, 3, 2))
    images = [rec for perm in perms for d in range(4) for rec in code(d, perm)]
    least = min(v for v, t in images)
    return least, [t for v, t in images if v == least]


def single(kind):
    r = {5: (4, 3, 1), 6: (4, 2, 2), 7: (4, 2, 1)}[kind]
    seen = set()
    for words, ns, p in skeletons(r):
        key, maps = orbit(words, ns, kind == 6)
        if key in seen:
            continue
        seen.add(key)
        axes = {1: 1, 2: 2, 3: 3}
        norm = {}
        fix = [(1, 2, 3)]
        for i, k in enumerate(r, 1):
            for v in range(k-1):
                norm[i, v, -1] = -i
                norm[i, v, 1] = i
                fix.append((i, (i, v, -1), (i, v, 1)))
        tail = []
        for w, v in zip(words, ns):
            if v is None:
                tail.append((None, w))
            else:
                i = label(w)
                sign = 1 if w == SIGNS[i][0] else -1
                name = i, v, sign
                norm[name] = i*sign
                tail.append((name, w))
        sub = set()
        for rep in repeats(words, ns, p, 3, False):
            if kind == 7:
                # The ordinary mate of X on the frame has a maximal
                # number of active ordinary mates.
                a = sum(label(w) == 2 and v >= 0 for w, v in zip(words, ns))
                if any(label(w) == 1 and sum(j in js for _, js in rep) > a
                       for j, w in enumerate(words)):
                    continue
            least = min(tuple(sorted((f[i], tuple(sorted(tau[j] for j in js)))
                                      for i, js in rep)) for f, tau in maps)
            if least in sub:
                continue
            sub.add(least)
            rec = record(30, kind, axes, norm, fix, tail, rep)
            if rec:
                yield rec


def build(work):
    # The signed order needs two bits per interior and a 64-bit mask.
    model = HERE.parent
    h = (model/'interior/log_order.hpp').read_text()
    for before, after in [('Limit<=14', 'Limit<=22'),
                          ('0x55555555', '0x5555555555555555ULL'),
                          ('0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL'),
                          ('MaxEdges=45', 'MaxEdges=80')]:
        assert h.count(before) == 1
        h = h.replace(before, after)
    (work/'log_order.hpp').write_text(h)
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-march=native',
                    '-I', work, '-I', model, HERE/'star_contacts.cpp', '-o', work/'star'],
                   check=True)


def blocks():
    for N in range(28, 31):
        for kind in (3, 4):
            yield f'{chr(64+kind)}{N}', double(N, kind)
    for kind in (5, 6, 7):
        yield chr(64+kind), single(kind)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    want = sys.argv[1:] or list('CDEFG')
    assert all(t in 'CDEFG' and len(t) == 1 for t in want)
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        build(work)
        for tag, gen in blocks():
            if tag[0] not in want:
                continue
            lines = sorted(set(gen))
            if not lines:
                continue
            print(tag, len(lines), flush=True)
            out = subprocess.check_output([work/'star'], input=''.join(lines).encode('ascii'))
            if out:
                raise RuntimeError(out[:2000].decode('ascii'))


if __name__ == '__main__':
    main()
