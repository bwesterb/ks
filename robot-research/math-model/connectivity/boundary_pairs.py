"""Small-side pair counts for 051c. Needs nauty geng as in 051b."""
from itertools import combinations
import smaller_components as sc


def assignments(side, k, paired):
    """As Side.labels, ordering fresh axes and their ends by first appearance."""
    H = [set() for _ in range(k)]
    atoms = side.atoms

    def visit(i):
        if i == len(atoms):
            yield tuple(map(frozenset,H))
            return
        atom = atoms[i]
        if len(atom) == 1 and len(side.a[next(iter(atom))]) >= 3:
            yield from visit(i+1)
        for j in range(k):
            if not side.fits(H[j],atom):
                continue
            if j < 2*paired:
                if not side.flip(H[j^1],atom):
                    continue
                if not H[j]:
                    if j%2 and not H[j-1]:
                        continue
                    if j%2 == 0 and j >= 2 and not H[j-2]:
                        continue
            elif j > 2*paired and not H[j] and not H[j-1]:
                continue
            H[j].update(atom)
            yield from visit(i+1)
            H[j] -= atom
    yield from visit(0)


def bounds(n, k, p):
    masks = [m for m in range(1 << k)
             if all((m >> (2*i) & 3) in (1,2) for i in range(p))]
    pairs = [(1<<i)|(1<<j) for i,j in combinations(range(k),2)
             if i >= 2*p or i^1 != j]
    total = used = max_bad = 0
    min_pairs = len(pairs)+1
    for a in sc.graphs(n):
        t = sc.triangles(a)
        if not t:
            continue
        for P in sc.matchings(a,t):
            side = sc.Side(a,t,P)
            for H in assignments(side,k,p):
                total += 1
                bad = []
                common = (1 << k)-1
                for m in masks:
                    blocked = set().union(*(s for i,s in enumerate(H) if m>>i&1))
                    if side.fails(blocked):
                        bad.append(m)
                        common &= m
                if common:
                    continue
                used += 1
                max_bad = max(max_bad,len(bad))
                min_pairs = min(min_pairs,sum(all(m & q for m in bad) for q in pairs))
    print(n,k,p,total,used,max_bad,min_pairs if used else '-',flush=True)
    return max_bad,min_pairs


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for n in range(6,9):
        for k in range(5,16-n):
            for p in range(1,k//2+1):
                bad,pairs = bounds(n,k,p)
                if n < 8 or k == 5 or (k,p) == (6,1):
                    assert pairs >= 2
                if n == 8 and (k,p) == (6,2):
                    assert pairs >= 1
                if n == 8 and k == 7:
                    assert pairs >= 1 or (p == 3 and bad <= 12)


if __name__ == '__main__':
    main()
