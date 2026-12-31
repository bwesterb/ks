"""Projection search at a frame of multiplicities (3,3,1) for 056n."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
import os
from pathlib import Path
import subprocess
import tempfile

from last import SIDES, TRIPLES
from six import INTERIOR, replace_once

HERE = Path(__file__).resolve().parent


def label(word):
    return int(word[0]) ^ int(word[1]) if len(word) == 2 else 0


def bases(k):
    # k records the numbers of further bases at the three axes.
    for s in product((0, 1, 2) if k == (2, 1, 1) else (1, 2), repeat=3):
        g = 7-sum(s)
        if any(s[i] > s[j] for i, j in combinations(range(3), 2) if k[i] == k[j]):
            continue
        for t in combinations_with_replacement(TRIPLES, g):
            for sides in product(*(combinations_with_replacement(r, a)
                                   for r, a in zip(SIDES, s))):
                if any(all(u in v for v in t) and
                       any(all(u in v for v in ls) for ls in sides)
                       for u in '0123'):
                    continue
                yield t+sum(sides, ()), s, g


def normals(k, words):
    # Negative numbers mark distinct unpaired normals. A nonnegative
    # number identifies a perpendicular pair. The sign of the octant
    # word then identifies the individual member.
    if not words:
        yield ()
        return
    if len(words) == 1:
        yield (-1,)
        if k:
            yield (0,)
        return
    a, b = words
    yield (-1, -2)
    if a == b:
        yield (-1, -1)
    if k:
        yield (-1, 0)
        yield (0, -1)
        yield (0, 0)
    if k == 2:
        yield (0, 1)


def normal_sets(k, words, s):
    for ns in product(*(normals(k[i], tuple(w for w in words if label(w) == i+1))
                        for i in range(3))):
        delta = sum(len(a)-len(set(y for y in a if y < 0)) for a in ns)
        yield (None,)*(7-sum(s)) + sum(ns, ()), delta


def repeated_interiors(k, words, s, ns, cost):
    side = tuple(label(w) for w in words)

    def valid(a):
        for i in range(1, 4):
            own = [j for j in a if side[j] == i]
            if len(own) > 1:
                return False
            t = len(a)-len(own)
            if t > 4-s[i-1]:
                return False
            if own and ns[own[0]] < 0:
                h = ns[own[0]]
                shared = sum(side[j] == i and ns[j] == h for j in range(7)) > 1
                demand = not shared and (k != (2, 1, 1) or i != 1)
                if t + int(demand) > 3-s[i-1]:
                    return False
            elif not k[i-1] and t > 3-s[i-1]:
                return False
        return True

    candidates = [(int(c), a) for length in range(2, min(2 if 0 in s else 3, cost+1)+1) for c in '0123'
                  for a in combinations([j for j, w in enumerate(words) if c in w], length)
                  if valid(a)]

    def step(rem, head, seen, start):
        if not rem:
            yield head
            return
        for z in range(start, len(candidates)):
            i, a = candidates[z]
            if len(a) > rem+1:
                continue
            add = {(j, i) for j in a}
            if add & seen:
                continue
            if any(len(set(a) & set(b)) > 1 for l, b in head):
                continue
            yield from step(rem-len(a)+1, head+((i, a),), seen|add, z+1)

    yield from step(cost, (), set(), 0)


def orbit(k, words, ns):
    """Canonical code before interior identifications, and all maps attaining it."""
    def code(switch, shift):
        perm = (1, 2) if k == (2, 2, 0) else (2, 3)
        f = [(sum(perm)-i if switch and i in perm else i) ^ shift for i in range(4)]
        image = [''.join(sorted(str(f[int(c)]) for c in w)) for w in words]
        marked = tuple((w, 0 if ns[j] is None else (-1 if ns[j] < 0 else 1))
                       for j, w in enumerate(image))
        target = tuple(sorted(marked))
        slots = [tuple(j for j, w in enumerate(marked) if w == v)
                 for v in sorted(set(target))]
        same = [(j, l) for j, l in combinations(range(7), 2)
                if ns[j] is not None and ns[j] == ns[l] and label(words[j]) == label(words[l])]
        for parts in product(*(permutations(a) for a in slots)):
            order = sum(parts, ())
            tau = tuple(order.index(j) for j in range(7))
            sig = target, tuple(sorted(tuple(sorted((tau[a], tau[b]))) for a, b in same))
            yield sig, (f, tau)

    images = [rec for s, d in product((False, True), range(4)) for rec in code(s, d)]
    least = min(v for v, t in images)
    return least, [t for v, t in images if v == least]


def forms(k, orders):
    seen = set()
    for words, s, g in bases(k):
        for ns, delta in normal_sets(k, words, s):
            if 0 in s:
                # The remaining eleven bases forbid a non-axis
                # normal occurring in three of them.
                hits = [(w, h) for w, h in zip(words, ns) if h is not None and h >= 0]
                if len(hits) > len(set(hits)):
                    continue
            key, maps = orbit(k, words, ns)
            if key in seen:
                continue
            seen.add(key)
            sub = set()
            for n in orders:
                p = 32-n-delta
                if p < 0 or 14+g-p < 14:
                    continue
                for rep in repeated_interiors(k, words, s, ns, p):
                    least = min(tuple(sorted((f[i], tuple(sorted(tau[j] for j in a)))
                                             for i, a in rep)) for f, tau in maps)
                    if least not in sub:
                        sub.add(least)
                        yield (n, g, p), (k, words, ns, rep)


def encode_form(form):
    k, words, ns, rep = form
    duplicates = {(j, i): min(a) for i, a in rep for j in a}
    occurrences = [[(int(c), duplicates.get((j, int(c)), j)) for c in w]
                   for j, w in enumerate(words)]
    allv = sorted(set(sum(occurrences, [])))
    colour = ''.join(str(c) for c, _ in allv)
    m = len(allv)
    unpaired = {}
    tail = []
    for j, w in enumerate(words):
        b = [allv.index(a) for a in occurrences[j]]
        i = label(w)
        if i:
            if ns[j] >= 0:
                y = m + 2*(sum(k[:i-1])+ns[j]) + (int(w[0]) in (0, i))
            else:
                y = unpaired.setdefault((i, ns[j]), m+8+len(unpaired))
            b.append(y)
        tail.append(tuple(b))
    n = m + 11 + len(unpaired)
    axes = (n-3, n-2, n-1)
    wings = [(axes[i], m+2*(sum(k[:i])+j), m+2*(sum(k[:i])+j)+1)
             for i in range(3) for j in range(k[i])]
    bs = [axes]+wings+tail
    edges = {tuple(sorted(e)) for b in bs for e in combinations(b, 2)}
    edges.update((h, axes[i-1]) for (i, s), h in unpaired.items())
    adj = [set() for _ in range(n)]
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    for x, y in combinations(range(n), 2):
        if len(adj[x] & adj[y]) > 1:
            return None
    if sum(bool(adj[x] & adj[y]) for x, y in edges) != 36:
        return None
    return ' '.join(map(str, (n, m, colour, *sum(bs, ()))))+'\n'


def instances(k, orders):
    result = {}
    for tag, form in forms(k, orders):
        line = encode_form(form)
        if line:
            result.setdefault(tag, []).append(line)
    return result


def compile_check(work):
    # Use up to 19 interiors. Signed orders use one bit per signed
    # logarithm, so 38 bits suffice in each coordinate.
    h = (INTERIOR/'log_order.hpp').read_text()
    h = replace_once(h, 'static_assert(Limit<=14);', 'static_assert(Limit<=19);')
    h = replace_once(h, '0x55555555', '0x5555555555555555ULL')
    h = replace_once(h, '0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL')
    h = replace_once(h, 'MaxEdges=45', 'MaxEdges=60')
    (work/'log_order.hpp').write_text(h)
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                    '-I', work, HERE/'high_frame.cpp', '-o', work/'high'], check=True)


def check(k, orders, expected=None):
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    data = instances(k, orders)
    count = Counter()
    for (n, g, p), lines in data.items():
        count[n] += len(lines)
    print(sorted(count.items()), flush=True)
    if expected is not None:
        assert count == expected
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        compile_check(work)
        for tag, lines in sorted(data.items()):
            print(tag, len(lines), flush=True)
            out = subprocess.check_output([work/'high'], input=''.join(lines).encode('ascii'))
            if out:
                print(out[:2000].decode('ascii'))
                raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__ == '__main__':
    check((2, 2, 0), range(26, 31),
          {26: 19468, 27: 42237, 28: 29603, 29: 7822, 30: 1266})
