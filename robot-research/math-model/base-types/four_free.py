"""056bp36. Count bases with an unused slot in a transition signature."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys


def free(row):
    seen=[0]*8
    for (i,j),m in zip(combinations(range(8),2),row,strict=True):
        if m<288:
            seen[i]|=1<<(m//96)
            seen[j]|=1<<(m//32%3)
    return sum(x!=7 for x in seen)


def main():
    for path in sys.argv[1:]:
        c=Counter(free(map(int,line.split())) for line in Path(path).read_text().splitlines())
        print(sorted(c.items()))
        assert max(c)<=3


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
