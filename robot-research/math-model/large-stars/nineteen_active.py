"""057zzd. A contradiction at Y on at most 17 of 19 active rays.

Give the order-17 log of 030c or all parts in the original order.
The rigid and excluded cases are checked by projection_gram.py
and projection_closure.py. No order-18 log is needed.
"""
from collections import Counter
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import eleven_active as extend
from eleven_active import sixteen, seventeen, eighteen
from projection_gram import PATTERNS

A = 19
MASK = (1 << A)-1
ACTIVE = range(A)


def valid(g, old, size):
    for i,j in combinations(ACTIVE,2):
        c = g[i] & g[j]
        if c & MASK and c & (c-1):
            return False
        # Every active triangle among the first size vertices is known.
        if (j < size and c & ((1 << size)-1)
                and g[i] >> j & 1 and not old[i] >> j & 1):
            return False
    return True


def generate(old, exe):
    start = extend.insert_active(old,17,2)
    packs = []
    for q in eighteen.extend17(old,exe):
        rep = eighteen.Extension(q,exe)
        packs.append([tuple(x for x in t if x != 17)
                      for t in rep.triples+rep.known if 17 in t])
    # Whenever a context uses both new vertices, a single vertex
    # can also complete zero or more pairs of old vertices to triples.
    arms = [[]] + [p for p in packs if len(p[0]) == 2]
    choices = [(packs,(),'-'), (arms,(17,18),'pair')]
    choices.extend((arms,(i,17,18),'triple') for i in range(17))
    for options, shared, tag in choices:
        for i,p in enumerate(options):
            for r in options[i:]:
                if len(shared) == 3 and any(shared[0] in t for t in p+r):
                    continue
                if any(set(t) == set(u) for t in p for u in r):
                    continue
                steps = [t+(17,) for t in p]+[t+(18,) for t in r]
                if shared:
                    steps.append(shared)
                g = start
                for t in steps:
                    g = eighteen.pair(g,t) if len(t) == 2 else eighteen.clique(g,t)
                if valid(g,old,17):
                    final = 'alone' if tag == 'pair' and not p and not r else tag
                    yield final,g


class Previous:
    """Reusable exclusions and an old selection."""
    def __init__(self, g, exe):
        old = seventeen.Extension(g,exe)
        selected = old.witness(1)
        if selected is None:
            selected = old.witness(8)
        assert selected is not None
        self.choice = sorted(selected)
        self.pairs = old.possible_pairs(1)
        self.omit = set(combinations(old.active,2))-set(self.pairs)
        self.proved = old.proved


class Trial(seventeen.Extension):
    def __init__(self, g, exe, old):
        super().__init__(g, exe, A)
        self.old = old
        self.proved.update(old.proved)
        self.omit = old.omit.copy()
        self.nodes = 0
        self.longest = 0

    def choices(self, chosen=frozenset()):
        def extra(c, first):
            yield c
            for z in range(first,A):
                if z not in c and all(not self.g[z] >> y & 1 for y in c):
                    yield from extra(c | {z}, z+1)

        for t in self.triples:
            if chosen.isdisjoint(t):
                for i in t:
                    if all(not self.g[i] >> j & 1 for j in chosen):
                        yield from self.choices(chosen | {i})
                return
        yield from extra(chosen,0)

    def test(self, queries, depth):
        keep = {k:g for k,g in queries.items() if valid(g,self.g,A)}
        return super().test(keep,depth)

    def possible_pairs(self,depth):
        free = [x for x in ACTIVE if x not in self.matched]
        cand = {p:self.query(p) for p in combinations(free,2) if p not in self.omit
                and not any(set(p) <= set(t) for t in self.triples)}
        left = self.test(cand,depth)
        self.omit.update(cand.keys()-left)
        return self.known + sorted(left)

    def rows(self):
        opts = self.possible_pairs(1)
        rows = set()
        for s in self.choices():
            rules = frozenset(self.conflicts(s,opts))-self.proved
            if not rules:
                return []
            rows.add(rules)
        assert rows
        return sorted(rows,key=lambda r:(len(r),sorted(map(repr,r))))

    def make(self, constraints):
        """Impose simultaneous conflicts. A tuple denotes the common
        horizontal normal of one active ray or a pair spanning Y.
        """
        pairs = {}
        for u,w in constraints:
            for x in (u,w):
                if isinstance(x,tuple) and len(x) == 2:
                    for z in x:
                        if z in pairs and pairs[z] != x:
                            return None
                        pairs[z] = x
        g = self.g.copy()
        labels = self.h.copy()

        def tag(x):
            if type(x) is int:
                return x
            if x in labels:
                return labels[x]
            h = len(g)
            g.append(0)
            sixteen.join(g,self.v,h)
            for u in x:
                sixteen.join(g,h,u)
                labels[(u,)] = h
            if len(x) == 2:
                sixteen.join(g,*x)
            labels[x] = h
            return h

        for x in sorted(set(pairs.values())):
            tag(x)
        for a,b in sorted(constraints,key=repr):
            x,y = tag(a),tag(b)
            if x == y:
                return None
            sixteen.join(g,x,y)
        return g if valid(g,self.g,A) else None

    def close(self, rows, state=frozenset(), depth=0):
        self.nodes += 1
        self.longest = max(self.longest,depth)
        if self.nodes > 250:
            return False
        pending = sorted((r for r in rows if r.isdisjoint(state)),key=len)
        if not pending:
            return False
        rejected = set()
        pick = None
        for i,row in enumerate(pending):
            if pick is not None and (len(pick) <= 1 or i >= 2):
                break
            if pick and not row.isdisjoint(pick):
                continue
            opts = row-rejected
            cand = {x:self.make(state | {x}) for x in opts}
            keep = {x:g for x,g in cand.items() if g is not None}
            if not keep:
                return True
            left = self.test(keep,1)
            if not left:
                return True
            rejected.update(opts-left)
            if pick is None or len(left) < len(pick):
                pick = left
        assert pick
        new = [r-rejected for r in pending]
        for x in sorted(pick,key=repr):
            if not self.close(new,state | {x},depth+1):
                g = self.make(state | {x})
                if g and sixteen.survivors(self.exe,[g],8):
                    return False
        return True

    def isolated_pair(self):
        s = self.old.choice
        blockers = s+[p for p in self.old.pairs if set(s).isdisjoint(p)]
        probes = {}
        for p in blockers:
            for i,j in combinations([z for z in s if z != p],2):
                k = frozenset({(p,(17,18)),(i,17),(j,18)})
                g = self.make(k)
                if g:
                    probes[k] = g
        return self.resolve(probes)

    def single_shared(self):
        """The two new rays meet a single triple together. Treat
        any further pair through one of them separately."""
        z,w = 17,18
        shared, = [t for t in self.triples if max(t) >= z]
        i,one,two = shared
        assert (one,two) == (z,w) and not self.matched.intersection((z,w))
        for p in self.possible_pairs(1):
            if z in p:
                g = eighteen.pair(self.g,p)
                trial = Trial(g,self.exe,self.old)
                if not trial.run('pair'):
                    return False

        # No additional pair through either new vertex.
        s = self.old.choice
        if i in s:
            return True
        self.omit.update((a,b) for a,b in combinations(ACTIVE,2) if b >= z)
        ones = [p for p in self.old.pairs if set(s).isdisjoint(p)]

        def blockers(v):
            return [(x,v) for x in s] + [((x,),(v,)) for x in s] + [(v,p) for p in ones]

        first,second = blockers(z),blockers(w)
        probes = {}
        for a,b in combinations(range(len(first)),2):
            k = frozenset({first[a],second[b]})
            g = self.make(k)
            if g:
                probes[k] = g
        return self.resolve(probes)

    def resolve(self,probes):
        for depth in (1,8):
            left = self.test(probes,depth)
            if not left:
                return True
            probes = {k:g for k,g in probes.items() if k in left}
        rows = self.rows()
        return not rows or all(self.close(rows,k) for k in probes)

    def run(self,tag):
        if tag == 'alone':
            return self.isolated_pair()
        rows = self.rows()
        return not rows or self.close(rows)


def solve(rows,exe):
    initial = Counter()
    kept = Counter()
    solved = Counter()
    nodes = hard = 0
    reject = 0
    for i,old in enumerate(rows,1):
        if i in PATTERNS:
            continue
        tests = list(generate(old,exe))
        initial.update(tag for tag,g in tests)
        left = set(map(tuple,sixteen.survivors(exe,[g for _,g in tests],1)))
        parent = Previous(old,exe)
        for tag,g in tests:
            if tuple(g) not in left:
                continue
            kept[tag] += 1
            state = Trial(g,exe,parent)
            if state.run(tag):
                solved[tag,state.longest > 0] += 1
            elif state.witness(1) is not None:
                solved[tag,'uniform'] += 1
            elif (tag == 'triple' and sum(max(t) >= 17 for t in state.triples) == 1
                  and Trial(g,exe,parent).single_shared()):
                solved[tag,'blockers'] += 1
            else:
                print('unresolved',i,tag,g,flush=True)
                reject += 1
            nodes += state.nodes
            hard = max(hard,state.longest)
        print('at',i,'kept',sum(kept.values()),'nodes',nodes,'unresolved',reject,flush=True)
    print(initial,kept,solved,'nodes',nodes,'depth',hard,flush=True)
    assert not reject


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d)/'check'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native',
                        '-std=c++20','-DKS_WIDE_INTERVALS',
                        sixteen.HERE/'filter.cpp','-o',exe],check=True)
        solve(eighteen.order17(exe,sys.argv[1:]),exe)


if __name__ == '__main__':
    main()
