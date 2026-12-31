"""One-failure caps and which ones touch. Exact inequalities over square roots."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'base-types'))
from profiles import bits, example, graph, rows


def root(n):
    k = isqrt(n)
    while n % (k*k):
        k -= 1
    return n//(k*k), k


SCALE = 10**30


class Real:
    """Integral linear combination of square roots of squarefree integers."""
    def __init__(self, items):
        a = Counter()
        for d, c in items:
            a[d] += c
        self.a = {d:c for d, c in a.items() if c}

    def __neg__(self):
        return Real((d, -x) for d, x in self.a.items())

    def __add__(self, other):
        return Real([*self.a.items(), *other.a.items()])

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return Real((d*e//g**2, c*f*g) for d, c in self.a.items()
                    for e, f in other.a.items() for g in [gcd(d, e)])

    def sign(self):
        if not self.a:
            return 0
        v = sum(c*isqrt(d*SCALE**2) for d, c in self.a.items())
        assert abs(v) > sum(abs(c) for c in self.a.values())
        return 1 if v > 0 else -1


class Caps:
    def __init__(self, name):
        self.name = name
        rays = sorted(example(name))
        self.g, self.bases, _ = graph(name)
        norm = [sum(2**(abs(t)-1) for t in x if t) for x in rays]
        m = lcm(*norm)
        self.m = Real([(1, m)])
        self.dp = {}
        for i, j in combinations(range(len(rays)), 2):
            v = Counter()
            for a, b in zip(rays[i], rays[j]):
                if a*b:
                    d, c = root((m//norm[i])*(m//norm[j]) * 2**(abs(a)+abs(b)-2))
                    v[d] += c if a*b > 0 else -c
            x, y = 1 << i, 1 << j
            self.dp[x, y] = self.dp[y, x] = Real(v.items())
            assert (self.dp[x, y].sign() == 0) == bool(self.g[x] & y)
        for x in self.g:
            self.dp[x, x] = self.m

    @lru_cache(None)
    def triple(self, x, y, z):
        a, b, c = self.dp[x, y], self.dp[x, z], self.dp[y, z]
        if a.sign() < 0:
            a, c = -a, -c
        if b.sign() < 0:
            b, c = -b, -c
        if c.sign() < 0:
            return 'negative'
        q = self.m - a - b - c
        if q.sign() <= 0:
            return 'open'
        p = a*b*c
        val = ((p+p)+(p+p) - self.m*q*q).sign()
        return {0: 'point', 1: 'open', -1: 'empty'}[val]

    def status(self, s):
        assert s.bit_count() >= 3
        tags = {self.triple(*r) for r in combinations(bits(s), 3)}
        return next(t for t in ('negative', 'empty', 'point', 'open') if t in tags)

    def cap_sign(self, x, y, sig, z):
        a, b = self.dp[x, z], self.dp[y, z]
        v = a+b if sig == 1 else a-b
        direction = v.sign()
        return direction, ((v if direction >= 0 else -v) - self.m).sign()

    def touch(self, s, t):
        x = next(bits(s & ~t))
        y = next(bits(t & self.g[x]))
        for sig in (1, -1):
            for z in bits(s | t):
                if self.cap_sign(x, y, sig, z)[1] < 0:
                    break
            else:
                yield (min(x,y), max(x,y), sig)

    def islands(self):
        g, bs = self.g, self.bases
        assert not any(rows(g, bs))
        singles = {s:f for f in bs for s in rows(g, [b for b in bs if f != b])}
        tags = Counter(self.status(s) for s in singles)
        islands = {s:f for s,f in singles.items() if self.status(s) == 'open'}
        print('singles', len(singles), tags, 'bases', len(set(islands.values())))
        assert (len(islands), len(singles), len(set(islands.values()))) == {
            'ck31': (52, 66, 17), 'peres33': (64, 200, 13)}[self.name]
        assert set(tags) == {'open', 'negative'}
        return islands

    def analyse(self):
        g, bs = self.g, self.bases
        orders = {x: sum(bool(b & x) for b in bs) for x in g}
        islands = self.islands()
        degrees = Counter({s: 0 for s in islands})
        counts = Counter()
        hits = defaultdict(set)
        links = {s: set() for s in islands}
        for s, t in combinations(islands, 2):
            changed = s ^ t
            valences = [(g[x] & changed).bit_count() for x in bits(changed)]
            same = islands[s] == islands[t]
            assert min(valences) >= 1
            if max(valences) != 1:
                assert not list(self.touch(s, t))
                counts[same, 'branch'] += 1
                continue
            switches = changed.bit_count()//2
            p = list(self.touch(s, t))
            if not p:
                counts[same, 'miss'] += 1
                continue
            assert len(p) == 1
            x, y, sig = p[0]
            # Canonicalise the site using its least perpendicular pair of ties.
            sides = {z: self.cap_sign(x, y, sig, z) for z in g}
            mask = sum(z for z in g if sides[z][1] == 0)
            a = next(z for z in bits(mask) if g[z] & mask)
            b = next(bits(g[a] & mask))
            hits[a, b, sides[a][0]*sides[b][0]].update((s, t))
            assert not same and switches == 1
            links[s].add(t)
            links[t].add(s)
            degrees[s] += 1
            degrees[t] += 1
            counts[same, switches, max(orders[z] for z in bits(changed))] += 1
        components = Counter()
        while links:
            root = next(iter(links))
            stack, seen = [root], {root}
            while stack:
                for s in links[stack.pop()]:
                    if s not in seen:
                        seen.add(s)
                        stack.append(s)
            assert len({islands[s] for s in seen}) == len(seen)
            assert sum(len(links[s]) for s in seen) == 2*(len(seen)-1)
            assert max(len(links[s]) for s in seen) <= 2
            components[len(seen)] += 1
            for s in seen:
                del links[s]
        print('paths by number of islands', components)
        assert components == {'ck31': {1:30, 2:4, 7:2},
                              'peres33': {1:4, 5:12}}[self.name]
        print('pairs', counts)
        print('sites', Counter((len(s),len({islands[t] for t in s})) for s in hits.values()))
        print('degrees', Counter(degrees.values()))
        assert all(len(site) == 2 for site in hits.values())
        assert (len(hits), counts[False, 1, 1], counts[False, 1, 2],
                counts[False, 'miss'], Counter(degrees.values())) == {
            'ck31': (16, 8, 8, 16, {0:30, 1:12, 2:10}),
            'peres33': (48, 48, 0, 0, {0:4, 1:24, 2:36})}[self.name]


if __name__ == '__main__':
    for name in ('ck31','peres33'):
        print(name)
        Caps(name).analyse()
