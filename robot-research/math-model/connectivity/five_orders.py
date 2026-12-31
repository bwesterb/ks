"""Fifteen occurrences in five bases, with the height comparisons of 051o."""
from itertools import combinations


def orders(unused=frozenset(range(15))):
    if not unused:
        yield ()
        return
    x = min(unused)
    for y,z in combinations(sorted(unused-{x}), 2):
        if min(y-x,z-y,x+15-z) < 4:
            continue
        for others in orders(unused-{x,y,z}):
            yield ((x,y,z),) + others


def canonical(bases):
    def relabel(s,k):
        return tuple(sorted(tuple(sorted((s*x+k)%15 for x in b)) for b in bases))
    return min(relabel(s,k) for k in range(15) for s in (-1,1))


def word(bases):
    name = {x: 'ABCDE'[i] for i,b in enumerate(bases) for x in b}
    return ''.join(name[4*i%15] for i in range(15))


def places(w, lengths, free=frozenset(range(15))):
    if not lengths:
        yield ()
        return
    d = lengths[0]
    for i in range(15):
        block = {(i+j)%15 for j in range(d)}
        if not block <= free or len(set((w+w)[i:i+d])) != d:
            continue
        for rest in places(w,lengths[1:],free-block):
            if len(lengths)>1 and lengths[1] == d and rest[0] <= i:
                continue
            yield (i,)+rest


def acyclic(groups, omitted):
    reach = [0]*15
    for i,edges in enumerate(groups):
        if i not in omitted:
            for a,b in edges:
                reach[a] |= 1<<b
    for a,r in enumerate(reach):
        if r>>a & 1:
            return False
        for k,t in enumerate(reach):
            if t>>a & 1:
                reach[k] |= r
    return True


def lower(bases, w, repeats):
    succ = {x:b[(j+1)%3] for b in bases for j,x in enumerate(b)}
    pred = {y:x for x,y in succ.items()}
    lower_bounds = []
    for starts in places(w,(5,)*repeats):
        if repeats == 2:
            a,b = starts
            if set((w+w)[a:a+5:4]) == set((w+w)[b:b+5:4]):
                continue  # Two bases would have two common rays.
        ray = list(range(15))
        for i in starts:
            ray[4*(i+4)%15] = 4*i%15
        groups = []
        for x in range(15):
            y = (x+4)%15
            edges = [(ray[a],ray[b]) for a,b in ((y,succ[x]), (x,pred[y]))
                     if ray[a] != ray[b]]
            if edges:
                groups.append(edges)
        for k in range(len(groups)+1):
            if any(acyclic(groups,skip) for skip in combinations(range(len(groups)),k)):
                lower_bounds.append(k)
                break
    return min(lower_bounds, default='-')


def main():
    all_orders = list(orders())
    unique = sorted(set(map(canonical,all_orders)))
    assert (len(all_orders),len(unique)) == (174,13)
    for i,bases in enumerate(unique,1):
        w = word(bases)
        counts = tuple(lower(bases,w,b) for b in range(3))
        one = any(places(w,(4,4,4,3)))
        assert one == (i == 13)
        print(i, w, *counts, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
