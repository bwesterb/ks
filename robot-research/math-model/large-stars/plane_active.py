"""057zy. A small contradiction at Y and one direction X outside the system.

Run with the complete order-17 log(s) of 030c. All graph indices are
zero-based. Old active vertices precede X (an auxiliary vertex), then
new active vertices, formal horizontal normals, and Y.
"""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import eleven_active as extend
from eleven_active import example, sixteen, seventeen, eighteen


def marks(g, n, m):
    """Mark n-m old active neighbours of X. A pair among them cannot
    have a common active neighbour since its only possible one is X.
    """
    for group in combinations(range(n), n-m):
        leaves = sum(1 << i for i in group)
        if any((u & leaves).bit_count() > 1 for u in g[:n]):
            continue
        q = extend.insert_active(g, n, 1)
        for i in group:
            sixteen.join(q, n, i)
        yield q


class Witness(seventeen.Extension):
    """The auxiliary vertex X supplies only geometric tests. In
    particular, discard any potential triple containing X.
    """
    def __init__(self, q, exe, k, n):
        super().__init__(q, exe, k)
        self.active = [i for i in range(k) if i != n]
        self.triples = [t for t in self.triples if n not in t]
        self.hit = self.triples.copy()
        self.x = n
        self.k = k

    def choices(self, chosen=frozenset()):
        def extra(c, first):
            yield c
            for z in range(first, self.k):
                if z != self.x and all(not self.g[z] >> y & 1 for y in c):
                    yield from extra(c | {z}, z+1)

        for t in self.hit:
            if chosen.isdisjoint(t):
                for i in t:
                    if all(not self.g[i] >> j & 1 for j in chosen):
                        yield from self.choices(chosen | {i})
                return
        yield from extra(chosen, 0)

    def candidates(self):
        """Further possible active triples. Every old triple is
        already present. A triangle cannot use two X-leaves.
        """
        def eligible(a, b, tri):
            if (a,b) in self.known or self.g[a] & self.g[b] & ~tri:
                return False
            if self.g[a] >> b & 1:
                return True
            return not any(self.g[a] >> i & 1 and self.g[b] & self.g[i]
                           for i in range(len(self.g)))

        tests = {}
        for t in combinations(self.active, 3):
            if max(t) <= self.x or t in self.triples:
                continue
            mask = sum(1 << i for i in t)
            if (self.g[self.x] & mask).bit_count() > 1:
                continue
            if all(eligible(a,b,mask) for a,b in combinations(t,2)):
                q = self.g.copy()
                extend.triangle(q, *t)
                tests[t] = q
        return tests


class OldWitness(Witness):
    """Only a choice meeting the old triples is needed for the
    final-pair extension.
    """
    choices = seventeen.Extension.choices


def check_trial(state, counts):
    queries = state.candidates()
    if queries:
        state.hit.extend(sorted(state.test(queries, 1)))
    for depth in (1, 8):
        if state.witness(depth) is not None:
            counts['choice',depth] += 1
            return
    assert not sixteen.survivors(state.exe, [state.g], 8)
    counts['refuted',8] += 1


def last_pair(state, counts):
    """The final active pair z,l spans Y, where z is the additional
    ray off the two planes and l is a new X-leaf. Give priority to
    cases with l supported by old active vertices alone.
    """
    q, n, exe = state.g, state.x, state.exe
    z = state.k-2
    leaf = z+1
    h = state.h[(z,leaf)]
    tests = {t:g for t,g in state.candidates().items()
             if z in t and leaf not in t and all(not q[n] >> i & 1 for i in t)}
    for t in state.test(tests, 1):
        counts['last pair with additional triple'] += 1
        check_trial(Witness(tests[t], exe, state.k, n), counts)

    # Now neither member of the pair belongs to any other context.
    # All other active triples are represented. Remove the pair and
    # its formal horizontal completion without changing old indices.
    old = [i for i in range(len(q)) if i not in (z,leaf,h)]
    r = [sum(1 << j for j,y in enumerate(old) if q[x] >> y & 1) for x in old]
    base = OldWitness(r, exe, z, n)
    picked = base.witness(1)
    if picked is None:
        picked = base.witness(8)
    assert picked is not None
    blockers = list(picked)
    blockers.extend(p for p in base.possible_pairs(1) if set(p).isdisjoint(picked))

    # If all three extensions fail, h conflicts with a chosen old
    # ray or a forced horizontal one. Each of z and leaf conflicts
    # with a chosen old active ray. Test the three facts together.
    probes = []
    for p in blockers:
        s = state.query(h, p)
        for i in picked:
            if i == p or q[n] >> i & 1:
                continue
            for j in picked:
                if i == j or j == p or q[n] & q[j] or q[i] >> j & 1:
                    continue
                g = s.copy()
                sixteen.join(g, z, i)
                sixteen.join(g, leaf, j)
                probes.append(g)
    counts['joint probes'] += len(probes)
    remain = sixteen.survivors(exe, probes, 1)
    if remain:
        assert not sixteen.survivors(exe, remain, 8)


def augment(q, n, extra, events, free):
    """One old event per new leaf where possible. If there is a
    further leaf, its context includes the single additional ray z.
    """
    for k in range(max(0, 19-n-2*extra), len(events)+1):
        for take in combinations(sorted(events), k):
            used = set().union(*take)
            if sum(map(len,take)) != len(used):
                continue
            r = extend.add_leaves(q, n+1, n, take)
            size = n+1+k
            if not extra:
                yield 'leaves', size, r
                continue
            if n+k+1 >= 19:
                yield 'z', size+1, extend.insert_active(r, size, 1)
            for tag in [('D',)] + [('B',i) for i in free if i not in used]:
                g, a = extend.drawing(r, size, n, [tag])
                yield tag[0], a, g


def check(exe, rows, n, m):
    trials = [q for g in rows for q in marks(g,n,m)]
    survive = sixteen.survivors(exe, trials, 1)
    print(n, m, 'trials', len(trials), 'survivors', len(survive), flush=True)
    if n == 15 or m == 12:
        assert not survive
        return

    counts = Counter()
    for q in survive:
        base = Witness(q, exe, n+1, n)
        free = [i for i in range(n) if not q[n] >> i & 1 and not q[n] & q[i]]
        events = extend.possible_leaves(base, q, n+1, n, free)
        counts['events',len(events)] += 1
        assert m != 13 or len(events) <= 1
        for extra in range(15-m):
            if n+2*extra+len(events) < 19:
                continue
            graphs = {(tag,k,tuple(g)):g for tag,k,g in augment(q,n,extra,events,free)}
            for tag,k,g in sorted(base.test(graphs, 1)):
                counts[tag] += 1
                state = Witness(list(g), exe, k, n)
                if tag == 'D':
                    last_pair(state, counts)
                else:
                    check_trial(state, counts)
    print(n, m, counts, flush=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d)/'check'
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20',
                        '-march=native', '-DKS_WIDE_INTERVALS',
                        sixteen.HERE/'filter.cpp', '-o', exe], check=True)
        check(exe, [example.verify()], 15, 11)
        for n, rows in [(16,[sixteen.target()]),(17,eighteen.order17(exe,sys.argv[1:]))]:
            for m in (12,13,14):
                check(exe, rows, n, m)


if __name__ == '__main__':
    main()
