"""057zzbb. Enumerate necessary partial graphs for an uncolourable extension."""
import sys
from binary_pair import graph


def indices(mask):
    while mask:
        yield (mask & -mask).bit_length()-1
        mask &= mask-1


def encode(g):
    line = [chr(63+len(g))]
    u = k = 0
    for i, t in enumerate(g):
        for j in range(i):
            u = 2*u + ((t >> j) & 1)
            k += 1
            if k == 6:
                line.append(chr(u+63))
                u = k = 0
    if k:
        line.append(chr((u << (6-k))+63))
    return ''.join(line)


def colours(g, bases):
    constraints = [sum(1 << j for j in b) for b in bases]

    def visit(selected, forbidden):
        need = [t & ~forbidden for t in constraints if not t & selected]
        if not need:
            yield selected
            return
        for i in indices(min(need, key=int.bit_count)):
            yield from visit(selected | (1 << i), forbidden | g[i])

    yield from visit(0, 0)


def add(g, edges):
    # Reject duplicate edges and four-cycles at insertion.
    h = g.copy()
    for i, j in edges:
        if h[i] >> j & 1 or any(h[x] & h[j] for x in indices(h[i])):
            return None
        h[i] |= 1 << j
        h[j] |= 1 << i
    return h


class Extension:
    def __init__(self, line):
        s, *pairs = line.split()
        g, bases = graph(s)
        self.n = len(g)
        self.initial = [sum(1 << j for j in u) for u in g] + [0]
        self.pairs = [tuple(map(int, t.split(','))) for t in pairs]
        self.old = list(colours(self.initial, bases))
        self.visited = set()
        # For each old colouring, record the sets of new old-old edges
        # that violate it by a selected pair or an all-zero triangle.
        self.block = {q: [] for q in self.old}
        labels = {(i,j): 0 for i,u in enumerate(g) for j in u}
        for k, (i,j) in enumerate(self.pairs):
            assert j not in g[i]
            g[i].add(j)
            g[j].add(i)
            labels[i,j] = labels[j,i] = 1 << k
            for q in self.old:
                if q >> i & 1 and q >> j & 1:
                    self.block[q].append(1 << k)
        for i, u in enumerate(g):
            for j in u:
                if j <= i:
                    continue
                for v in u & g[j]:
                    if v <= j:
                        continue
                    needed = labels[i,j] | labels[v,j] | labels[v,i]
                    if needed:
                        vertices = (1 << i) | (1 << j) | (1 << v)
                        for q in self.old:
                            if not q & vertices:
                                self.block[q].append(needed)

    def block_all(self, h, candidates, present, matched):
        key = present, matched
        if key in self.visited:
            return
        self.visited.add(key)
        left = [q for q in candidates if not any(
            z & present == z for z in self.block[q])]
        if not left:
            yield encode(h if matched else h[:-1])
            return
        # Branch on all ways to eliminate one remaining colouring.
        memo = {}
        best = None
        for q in sorted(left, key=lambda x: len(self.block[x])):
            opts = {}
            for z in self.block[q]:
                extra = z & ~present
                if extra not in memo:
                    memo[extra] = add(h, (self.pairs[k] for k in indices(extra)))
                if memo[extra] is not None:
                    opts[extra] = memo[extra]
            if not opts:
                return
            if best is None or len(opts) < len(best):
                best = opts
            if len(best) == 1:
                break
        for z, g in best.items():
            yield from self.block_all(g, left, present | z, matched)

    def match(self, h, candidates, matched, start):
        # Set the thirtieth ray to zero. A basis through it requires
        # choosing exactly one endpoint of the corresponding pair.
        yield from self.block_all(h, candidates, matched, matched)
        for k in range(start,len(self.pairs)):
            i,j = self.pairs[k]
            g = add(h, [(i,j), (i,self.n), (j,self.n)])
            if g is not None:
                mask = (1 << i) | (1 << j)
                left = [q for q in candidates if (q & mask).bit_count() == 1]
                yield from self.match(g, left, matched | (1 << k), k+1)

    def two_matchings(self, h, candidates, a, b, start):
        # 057zzbc. Two further rays, without a basis through both.
        # Fix both bits to zero. A missing matching is covered by 057zzbb.
        if b:
            tag = a | (b << len(self.pairs))
            yield from self.block_all(h, candidates, a | b, tag)
        for k in range(start,len(self.pairs)):
            i,j = self.pairs[k]
            for v in ([self.n,self.n+1] if a else [self.n]):
                g = add(h, [(i,j), (i,v), (j,v)])
                if g is None:
                    continue
                mask = (1 << i) | (1 << j)
                left = [q for q in candidates if (q & mask).bit_count() == 1]
                x = a | (1 << k) if v == self.n else a
                y = b | (1 << k) if v != self.n else b
                yield from self.two_matchings(g, left, x, y, k+1)

    def graphs(self, dual=False):
        if dual:
            assert self.n == 29
            yield from self.two_matchings(self.initial+[0],self.old,0,0,0)
        elif self.n == 31:
            yield from self.block_all(self.initial, self.old, 0, 0)
        else:
            yield from self.match(self.initial, self.old, 0, 0)


if __name__ == '__main__':
    seen = set()
    total = 0
    for line in sys.stdin:
        e = Extension(line)
        for g in e.graphs(sys.argv[1:] == ['dual']):
            if g not in seen:
                seen.add(g)
                print(g)
        total += len(e.visited)
    print('states', total, 'partial graphs', len(seen), file=sys.stderr)
