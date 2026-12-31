"""Count structures and extra pair candidates from an external cover31 archive."""
import os
from pathlib import Path


LISTS = Path(os.environ.get('KS_RESULTS', '~/ks-results')).expanduser()/'agents/cover31/A1/lists'


def extra_counts(triples, r, n, t):
    """Eligible new contacts create neither a triangle nor a four-cycle."""
    adj = [0]*n
    for a, b, c in triples:
        q = (1 << a) | (1 << b) | (1 << c)
        for i in (a, b, c):
            adj[i] |= q
    balls = adj.copy()
    for a, b, c in triples:
        union = adj[a] | adj[b] | adj[c]
        for i in (a, b, c):
            balls[i] |= union
    losses = 0
    for i, d in enumerate(r):
        # Equality r(i)+r(j)=T-6 needs both at least 3 by 027c.
        if d < 3:
            continue
        for j in range(i):
            if r[j]+d == t-6 and not adj[i] & balls[j]:
                losses += 1
    return losses


def run(n, t):
    counts = [0]*8
    for line in (LISTS/f's{n}.{t}').open():
        tag, m, size, *edges = line.split()
        assert (tag, int(m), int(size), len(edges)) == ('S', n, t, t)
        triples = [tuple(map(int, e.split(','))) for e in edges]
        r = [0]*n
        for a, b, c in triples:
            r[a] += 1
            r[b] += 1
            r[c] += 1
        counts[0] += 1
        assert len(triples) == t and min(r) > 0
        if max(r) > t-9:
            continue
        counts[1] += 1
        tight = []
        for a, b, c in triples:
            if r[a]+r[b]+r[c] > t-4:
                break
            if r[a]+r[b]+r[c] == t-4:
                tight.append(min(r[a], r[b], r[c]))
        else:
            counts[2] += 1
            if len(tight) > 1 or 1 in tight:
                continue
            counts[3] += 1
            if tight:
                continue
            counts[4] += 1
            new = extra_counts(triples, r, n, t)
            counts[5] += new > 0
            counts[6] += new
            counts[7] = max(counts[7], new)
    print(n, t, *counts, flush=True)


if __name__ == '__main__':
    print('n T all 027c 056 056d 056e affected removed maximum')
    for t in (12, 13, 14):
        for n in (29, 30):
            run(n, t)
