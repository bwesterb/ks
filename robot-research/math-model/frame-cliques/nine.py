"""Last exact log and extension checks for 057i. Read matching.cpp output."""
import sys
from extend import possible,extensions


EIGHT = (
    '-0001.120-11002001-200.2012-20010121-02..0122-1101.220-20112.01-',
    (0,10,4,121,599,127,212,129,128,42,0,243,43,256,82,43,619,254,
     254,93,72,161,80,284,479,115,111,241),
)


def run():
    count,left = 0,[]
    for line in sys.stdin:
        s,*digits = line.split()
        M = tuple(map(int,digits))
        count += 1
        if possible(s,M):
            left.append((s,M))
    print('Eight frames',count,'inputs and',len(left),'survivors',flush=True)
    assert count==2282 and left==[EIGHT]
    for m in (1,2):
        tested = 0
        patterns = set()
        for s,M in extensions(*EIGHT,m):
            tested += 1
            patterns.add(s)
            assert not possible(s,M)
        print('Missing',m,'new contacts',tested,'extensions',len(patterns),'slots')
        assert (tested,len(patterns))==((10,10) if m==1 else (165,83))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    run()
