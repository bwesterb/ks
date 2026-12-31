"""056bp32. Count distinct contacts in candidates with four missing pairs."""
from collections import Counter
from itertools import combinations
import sys


def count(line):
    # Old five, four incoming columns, then the six new transitions.
    pairs=list(combinations(range(5),2))
    pairs.extend((i,j) for j in range(5,9) for i in range(5))
    pairs.extend((i,j) for j in range(5,9) for i in range(5,j))
    values=list(map(int,line.split()))
    assert len(values)==len(pairs)==36
    forms=dict(zip(pairs,values))
    labels=list(range(27))
    for (i,j),m in forms.items():
        assert 0<=m<624
        if 288<=m<432:
            p=labels[3*i+(m-288)//48]
            q=labels[3*j+(m-288)//16%3]
            labels=[p if k==q else k for k in labels]
    edges=[tuple(sorted((labels[3*i+m//96],labels[3*j+m//32%3])))
           for (i,j),m in forms.items() if m<288]
    assert len(edges)==32
    return len(set(edges))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    counts=Counter(count(line) for line in sys.stdin)
    assert counts=={20:2,21:1,22:3,23:1,25:3,28:3,29:2}
    print(sorted(counts.items()))
