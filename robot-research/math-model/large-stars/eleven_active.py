"""057zt. Eleven common rays and a contradiction at X on at most 17
active rays. Supply the complete order-17 log(s) from 030c.
"""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import common_active as old
from common_active import example, sixteen, seventeen, eighteen


class State(seventeen.Extension):
    """Try to select Y with X zero. Optionally require particular
    active vertices and hits on further sets of active vertices.
    """

    def witness(self, y, hits=(), extra=()):
        pairs = self.possible_pairs(1)
        failed = set()
        for S in self.choices({y, *extra}):
            if any(S.isdisjoint(group) for group in hits):
                continue
            rules = set(self.conflicts(S, pairs))
            if not failed.isdisjoint(rules):
                continue
            tests = {k:self.query(*k) for k in rules-self.proved}
            left = self.test(tests, 1)
            self.proved.update(tests.keys()-left)
            failed.update(left)
            if not left:
                assert rules <= self.proved
                assert all(len(S.intersection(t)) == 1 for t in self.triples)
                return sorted(S)
        return None


def role_outside(g, n):
    """Y outside the old active rays. Mark n-11 of its neighbours."""
    mask = (1 << n)-1
    for marks in combinations(range(n), n-11):
        leaves = sum(1 << x for x in marks)
        if any((w & leaves).bit_count() > 1 for w in g[:n]):
            continue
        if any((g[x] >> z & 1) and (g[x] & g[z] & mask)
               for x, z in combinations(marks, 2)):
            continue
        q = g+[0]
        for x in marks:
            sixteen.join(q, len(g), x)
        yield q


def role_inside(exe, g, n):
    """All possible sets of old neighbours at Y."""
    mask = (1 << n)-1
    for y in range(n):
        free = []
        if n > 15:
            for x in range(n):
                if x == y or g[x] >> y & 1 or g[x] & g[y] & mask:
                    continue
                if any(g[x] >> z & 1 and g[z] & g[y] & mask for z in range(n)):
                    continue
                free.append(x)
        known = (g[y] & mask).bit_count()
        trials = []
        for k in range(max(0, n-12-known), len(free)+1):
            for extra in combinations(free, k):
                q = g.copy()
                for x in extra:
                    sixteen.join(q, x, y)
                if extra:
                    trials.append(q)
                else:
                    yield y, q
        if trials:
            for q in sixteen.survivors(exe, trials, 1):
                yield y, q


def insert_active(g, n, k):
    """Insert k active vertices before the formal horizontal labels."""
    q = [0]*(len(g)+k)

    def label(i):
        return i if i < n else i+k

    for i, j in combinations(range(len(g)), 2):
        if g[i] >> j & 1:
            sixteen.join(q, label(i), label(j))
    return q


def pair(g, x, z):
    """Add a pair spanning X, with a formal normal just before X."""
    q = g.copy()
    sixteen.join(q, x, z)
    k = len(q)-1
    q.insert(k, 0)
    for i in range(k):
        if q[i] >> k & 1:
            q[i] ^= 3 << k
    for i in (x, z, k+1):
        sixteen.join(q, k, i)
    return q


def triangle(q, x, y, z):
    for i, j in combinations((x,y,z), 2):
        sixteen.join(q, i, j)


def add_leaves(g, n, y, events):
    q = insert_active(g, n, len(events))
    for j, event in enumerate(events):
        u = n+j
        sixteen.join(q, u, y)
        if len(event) == 1:
            q = pair(q, u, event[0])
        else:
            triangle(q, u, *event)
    return q


def possible_leaves(state, g, n, y, F):
    """Potential new leaves in contexts with represented members of F."""
    possible = [(x,) for x in F if x not in state.matched]
    for x, z in combinations(F, 2):
        if g[x] & g[z] & ((1 << n)-1) or (x,z) in state.known:
            continue
        possible.append((x,z))
    tests = {e:add_leaves(g, n, y, [e]) for e in possible}
    return state.test(tests, 1)


def all_old(exe, g, n, y, F, counts):
    """All members of F are old. Try one simultaneous choice
    first, then all subsets of the extra leaf contexts.
    """
    state = State(g, exe, n)
    live = possible_leaves(state, g, n, y, F)
    if state.witness(y, live):
        counts['uniform'] += 1
        return
    counts['split'] += 1
    assert state.witness(y)
    for k in range(1, len(live)+1):
        for events in combinations(sorted(live), k):
            q = add_leaves(g, n, y, events)
            if sixteen.survivors(exe, [q], 1):
                counts['individual'] += 1
                assert State(q, exe, n+k).witness(y)


def incidence(state, y, F):
    """An additional member z of F is not among the n old active
    vertices. List events A, B and C involving z and an old vertex.
    """
    g, n = state.g, len(state.active)
    for u, v in combinations([i for i in range(n) if i != y], 2):
        if (u,v) in state.known or g[u] & g[v] & ((1 << n)-1):
            continue
        if {u,v}.intersection(F):
            yield ('A', u, v)
    for x in F:
        yield ('B', x)
    for x in range(n):
        if x != y and x not in state.matched:
            yield ('C', x)


def drawing(g, n, y, events):
    """Add z as vertex n and the possible new leaf as n+1."""
    types = {e[0] for e in events}
    add = 1+int(bool(types & {'B','D'}))
    q = insert_active(g, n, add)
    z, u = n, n+1
    if add == 2:
        sixteen.join(q, u, y)
    for tag, *items in events:
        if tag == 'A':
            triangle(q, z, *items)
        elif tag == 'B':
            triangle(q, z, u, items[0])
        elif tag == 'C':
            q = pair(q, z, items[0])
        else:
            assert tag == 'D'
            q = pair(q, z, u)
    return q, n+add


def last_pair(exe, state, y, counts):
    """Only D, the pair of z with a new Y-leaf, remains possible.
    A first choice works unless its horizontal completion H meets
    a selected active ray or a selected horizontal direction.
    """
    g, n = state.g, len(state.active)
    S = state.witness(y)
    assert S
    candidates = [(x,) for x in S if x != y]
    candidates += [p for p in state.possible_pairs(1)
                   if set(p).isdisjoint(S)]
    for c in candidates:
        counts['D tests'] += 1
        b = g
        if len(c) == 2 and c not in state.known:
            b = pair(g, *c)
        q, k = drawing(b, n, y, [('D',)])
        trial = State(q, exe, k)
        H = len(q)-2
        w = c[0] if len(c) == 1 else trial.h[c]
        # The extra edge belongs to no required context. Record it
        # after constructing the pair data for this placement.
        sixteen.join(q, H, w)
        assert trial.g is q
        if not sixteen.survivors(exe, [q], 1):
            continue
        if trial.witness(y):
            counts['D first'] += 1
        else:
            counts['D with z'] += 1
            assert trial.witness(y, extra=[n])


def one_new(exe, g, n, y, F, counts):
    state = State(g, exe, n)
    # No new Y-leaf in a context with old members of F alone.
    assert not sixteen.survivors(exe, old.outside(g, n, y, state), 1)
    place_last(exe, g, n, y, F, counts, state)


def place_last(exe, g, n, y, F, counts, state):
    """All active contexts avoiding Y and z are represented."""
    tests = {e:drawing(g, n, y, [e])[0] for e in incidence(state, y, F)}
    live = state.test(tests, 1)
    for event in sorted(live):
        counts[event[0]] += 1
        q, k = drawing(g, n, y, [event])
        trial = State(q, exe, k)
        other = {}
        for r in live | {('D',)}:
            # Additional old-active pairs are already tested by
            # possible_pairs. A new leaf at z is unique.
            if r == event or r[0] == 'C':
                continue
            if r[0] == 'D' and event[0] in ('B','C'):
                continue
            if r[0] == event[0] == 'B':
                continue
            other[r] = drawing(g, n, y, [event, r])[0]
        further = trial.test(other, 1)
        hits = [(n, *r[1:]) for r in further]
        assert trial.witness(y, hits)
    last_pair(exe, state, y, counts)


def verify(exe, graphs, n):
    counts = Counter()
    for g in graphs:
        out = list(role_outside(g, n))
        counts['Y outside'] += len(out)
        assert not sixteen.survivors(exe, out, 1)
        for y, q in role_inside(exe, g, n):
            F = [i for i in range(n) if i != y and not q[y] >> i & 1]
            counts[len(F)] += 1
            if len(F) == 11:
                all_old(exe, q, n, y, F, counts)
            else:
                assert len(F) == 10
                one_new(exe, q, n, y, F, counts)
    print(n, counts, flush=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d)/'check'
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20',
                        '-march=native', sixteen.HERE/'filter.cpp', '-o', exe],
                       check=True)
        verify(exe, [example.verify()], 15)
        verify(exe, [sixteen.target()], 16)
        verify(exe, eighteen.order17(exe, sys.argv[1:]), 17)


if __name__ == '__main__':
    main()
