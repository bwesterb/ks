"""Minimum odd cycle transversals, closure and field test in 070a."""
from collections import deque
from itertools import combinations
from reduce_gram import examples, patterns, read, dot


def odd_cycle(g, vertices):
    paths = {}
    for i in sorted(vertices):
        if i in paths:
            continue
        queue = deque([i])
        paths[i] = [i]
        while queue:
            x = queue.popleft()
            for y in sorted(g[x] & vertices):
                if y not in paths:
                    paths[y] = paths[x]+[y]
                    queue.append(y)
                elif len(paths[x]) % 2 == len(paths[y]) % 2:
                    v = next(v for v in reversed(paths[x]) if v in paths[y])
                    return (set(paths[x]) ^ set(paths[y])) | {v}
    return set()


def smallest(g, bases):
    def visit(s, forbidden, remaining, k):
        if len(s) > k:
            return
        if remaining:
            # One more vertex per disjoint set of remaining options.
            choices = [f-forbidden for f in remaining]
            candidates = min(choices, key=len)
            if not candidates:
                return
            packing = set()
            need = len(s)
            for f in choices:
                if not f & packing:
                    packing |= f
                    need += 1
            if need > k:
                return
        else:
            c = odd_cycle(g, set(g)-s)
            if not c:
                solutions.append(frozenset(s))
                return
            candidates = c-forbidden
        for x in sorted(candidates, key=lambda x: (-len(g[x]), x)):
            visit(s | {x}, forbidden, [f for f in remaining if x not in f], k)
            forbidden = forbidden | {x}

    solutions = []
    for k in range(len(g)+1):
        visit(set(), set(), list(bases), k)
        if solutions:
            assert len(solutions) == len(set(solutions))
            assert all(len(s) == k for s in solutions)
            return k, solutions
    raise AssertionError


def peres(g):
    v = read('peres33', 2)

    def rational(i, j):
        q = dot(v[i], v[j])
        r, s = dot([q], [q])
        a, b = dot([dot(v[i], v[i])], [dot(v[j], v[j])])
        return r*b == s*a

    compatible = {i: {j for j in g if rational(i, j)} for i in g}

    def possible(s, available):
        c = odd_cycle(g, set(g)-s)
        if not c:
            return True
        for i in sorted(c & available):
            if possible(s | {i}, available & compatible[i]):
                return True
            available = available-{i}
        return False

    assert not possible(set(), set(g))
    return compatible


def report(name, v):
    g, bases, *_ = patterns(v)
    k, solutions = smallest(g, bases)
    both = easy = 0
    for s in solutions:
        reached = set(s)
        while True:
            new = {x for x in g if x not in reached and len(g[x] & reached) >= 2}
            if not new:
                break
            reached |= new
        assert reached == set(g) and not odd_cycle(g, set(g)-s)
        if not odd_cycle(g, s):
            both += 1
            high = [x for x in s if len(g[x] & s) >= 2]
            if any(x not in g[y] for x, y in combinations(high, 2)):
                easy += 1
    print(name, k, len(solutions), both, easy)
    if name == 'peres33':
        allowed = peres(g)
        print('minimum irrational pair count among smallest',
              min(sum(i not in allowed[j] for i, j in combinations(s, 2)) for s in solutions))


if __name__ == '__main__':
    for name, val in examples():
        report(name, val)
