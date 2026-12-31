"""057zzbm. Generate rank-four cuts using the flat basis graph."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'flat-data'))
from check import bits, graphs


def realise(components):
    # Number each edge once, then add distinct private slots.
    bases = []
    pos = 0
    for g in components:
        slots = [0] * len(g)
        for i, mask in enumerate(g):
            for j in bits(mask & ((1 << i) - 1)):
                slots[i] |= 1 << pos
                slots[j] |= 1 << pos
                pos += 1
        for word in slots:
            while word.bit_count() < 3:
                word |= 1 << pos
                pos += 1
            bases.append(word)
    assert len(bases) == 12 and pos in (29, 30)
    return bases, pos


def markings(bases, n):
    # Work in the quotient of binary ray space by the basis rows.
    labels = [1 << i for i in range(n)]
    for block in bases:
        rel = 0
        for i in bits(block):
            rel ^= labels[i]
        assert rel
        pivot = rel & -rel
        labels = [v ^ rel if v & pivot else v for v in labels]
    lookup = {v: i for i, v in enumerate(labels)}
    assert 0 not in lookup and len(lookup) == n
    seen = set()
    for roots in combinations(labels, 4):
        span = [0]
        for x in roots:
            span += [v ^ x for v in span]
        if len(set(span)) < 16:
            continue
        closure = sum(1 << lookup[v] for v in span if v in lookup)
        if closure in seen:
            continue
        seen.add(closure)
        for r in range(5, min(36 - n, closure.bit_count()) + 1):
            for subset in combinations(bits(closure), r):
                marks = sum(1 << x for x in subset)
                if allowed(bases, marks):
                    yield marks


def allowed(bases, marks):
    return marks.bit_count() - sum(not b & ~marks for b in bases) >= 5


def parts(bases, full, marks):
    groups = []
    for block in bases:
        group = block & ~marks
        if not group:
            continue
        for h in groups.copy():
            if h & group:
                groups.remove(h)
                group |= h
        groups.append(group)
    # Choose the last group on the second side up to exchange.
    for mask in range(1 << (len(groups) - 1)):
        a = sum(groups[i] for i in bits(mask))
        b = full ^ (a | marks)
        if max(a.bit_count(), b.bit_count()) + marks.bit_count() <= 18:
            yield (a, b) if a.bit_count() <= b.bit_count() else (b, a)


def promote(bases, a, b, marks):
    # Make the third member of a basis common when the other two
    # already are. Every new common set must obey 057zzbl.
    pending = [(a, b, marks)]
    for x, y, m in pending:
        if not allowed(bases, m):
            return False
        for t in bases:
            if (t & m).bit_count() != 2:
                continue
            v = t & ~m
            if (v & x) and (y | m).bit_count() < 18:
                pending.append((x ^ v, y, m | v))
            if (v & y) and (x | m).bit_count() < 18:
                pending.append((x, y ^ v, m | v))
    return True


def canon(bases):
    components = []
    for w in bases:
        c = w
        for z in components.copy():
            if c & z:
                components.remove(z)
                c |= z
        components.append(c)

    @lru_cache(None)
    def local(c, marks, first):
        # The vertex data give the side, number of common rays and
        # degree. Nonzero edge colours are 1 for exclusive, 2 for common.
        w = [t for t in bases if t & c]
        v = [(bool(t & first), (t & marks).bit_count(),
              sum(bool(t & s) for s in w) - 1) for t in w]
        groups = [[i for i, z in enumerate(v) if z == label]
                  for label in sorted(set(v))]

        def code(parts):
            order = sum(parts, ())
            return tuple(0 if not w[i] & w[j] else
                         2 if w[i] & w[j] & marks else 1
                         for i, j in combinations(order, 2))

        return tuple(sorted(v)), min(map(code, product(*(permutations(g) for g in groups))))

    def key(marks, first):
        return tuple(sorted(local(c, c & marks, c & first) for c in components))

    return key


def run(n):
    count = Counter()
    total = 0
    for j, g in enumerate(sorted(graphs(12, 36 - n)), 1):
        bases, size = realise(g)
        assert size == n
        total += 1
        key = canon(bases)
        seen = set()
        for marks in markings(bases, n):
            for a, b in parts(bases, (1 << n) - 1, marks):
                if not promote(bases, a, b, marks):
                    continue
                tag = key(marks, a)
                if a.bit_count() == b.bit_count():
                    tag = min(tag, key(marks, b))
                if tag in seen:
                    continue
                seen.add(tag)
                count[marks.bit_count()] += 1
                print(j, n, *bases, marks, a, b)
    print(n, total, sorted(count.items()), file=sys.stderr)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for n in (29, 30):
        run(n)
