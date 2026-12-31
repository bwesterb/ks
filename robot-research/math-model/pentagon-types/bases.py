"""Generate graphs with a covered pentagon and at most six bases, 055."""
from itertools import combinations, product


def valid(rows,n):
    g = [(1<<((i-1)%5))|(1<<((i+1)%5)) for i in range(5)]+[0]*(n-5)
    for i,b in enumerate(rows):
        if any(len(set(b)&set(c))>=2 for c in rows[:i]):
            return False
        group = sum(1<<j for j in b)
        for j in b:
            g[j] |= group^(1<<j)
    if any((u&v).bit_count()>1 for u,v in combinations(g,2)):
        return False
    # Every triangle must be among the listed bases.
    count = sum((g[i]&g[j]).bit_count() for i in range(n) for j in range(i)
                if (g[i]>>j)&1)
    return count==3*len(rows)


def extend(rows,n,d):
    if not d:
        if valid(rows,n):
            yield rows
        return
    for q in range(4):
        for slots in combinations(range(5,n),q):
            base = slots+tuple(range(n,n+3-q))
            yield from extend(rows+[base],n+3-q,d-1)


def families(b):
    for e in product(range(2),repeat=5):
        h = [e[i-1]+e[i] for i in range(5)]
        for r in product(*(range(max(1,a),b) for a in h)):
            d = b-sum(r)+sum(e)
            if d<0:
                continue
            # Reversal of orientation also reverses the endpoints of an edge.
            if any((e,r)>(tuple(e[(i+j*step-(step<0))%5] for j in range(5)),
                          tuple(r[(i+j*step)%5] for j in range(5)))
                   for i in range(5) for step in (1,-1)):
                continue
            rows = []
            n = 5
            for i,edge in enumerate(e):
                if edge:
                    rows.append((i,(i+1)%5,n))
                    n += 1
                for _ in range(r[i]-h[i]):
                    rows.append((i,n,n+1))
                    n += 2
            yield from extend(rows,n,d)


if __name__ == '__main__':
    for b in (3,4,5,6):
        for rows in families(b):
            print(' '.join(str(x) for base in rows for x in base))
