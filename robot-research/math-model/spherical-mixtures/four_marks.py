"""Check the four-mark assertion in 084d on the exceptions of 073 and 073c."""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

from small_hulls import constraints, bits
from boundary import triangles, choices
THREE = Path(__file__).resolve().parents[1]/'three-colours'
sys.path.insert(0,str(THREE))
from seventeen import graph, Y, extra


def exceptions():
    for s in ('0000','0001','0011','0012','0022','0120'):
        yield s,graph(Y+extra(tuple(map(int,s))))
    for i,line in enumerate((THREE/'colourings18.txt').read_text().splitlines()):
        masks,words=line.split('|')
        if words.strip():
            yield i,list(map(int,masks.split()))


def check(label,g):
    n=len(g)
    rows=tuple(choices(g))
    once=set()
    for x,y,z in combinations_with_replacement(rows,3):
        twice=(x&y)|(y&z)|(x&z)
        once.add((x|y|z)&~twice)
    best=[]
    for mask in sorted(once,key=lambda s:-s.bit_count()):
        if all(mask&~p for p in best):
            best.append(mask)
    failed=[]
    for f in combinations(range(n),4):
        t=sum(1<<j for j in f)
        if all(t&~p for p in best):
            failed.append(f)
    if not failed:
        # How many marks can be treated on the four obstruction
        # graphs with no Yu–Oh subgraph?
        limit,expected={6:(7,45),59:(7,56),71:(6,5),73:(7,12)}[label]
        for k in range(5,limit+1):
            count=0
            for f in combinations(range(n),k):
                t=sum(1<<j for j in f)
                count+=all(t&~p for p in best)
            assert count==(expected if k==limit else 0)
        return 0
    f,=failed
    # Certify the Yu–Oh obstruction using the criterion of 016.
    bases=[bits(t) for t in triangles(g)]
    gadgets={tuple(sorted(indices)) for indices,_,tag in constraints(g,bases)
             if tag=='clifton'}
    assert set(combinations(f,2))<=gadgets
    t=sum(1<<j for j in f)
    assert all((s&t).bit_count()<=1 for s in rows)
    # Any three of the four marks can each be selected once.
    assert all(any(not ((t^(1<<j))&~p) for p in best) for j in f)
    return 1


def main():
    stats={17:[0,0],18:[0,0]}
    for label,g in exceptions():
        a=stats[len(g)]
        a[0]+=1
        a[1]+=check(label,g)
    print(stats)
    assert stats=={17:[6,6],18:[35,31]}


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
