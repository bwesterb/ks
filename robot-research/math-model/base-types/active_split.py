"""056bd, 056bf. Generate and verify the disconnected shapes in the active problem."""
from collections import Counter
from pathlib import Path
import runpy
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
flat = runpy.run_path(str(root/'flat-data'/'check.py'))

ONE=((0,1,2),)
TWO=((0,1,2),(0,3,4))
THREE=((0,2,3),(1,4,5),(0,1,6))
FOUR=((0,3,4),(1,5,6),(0,2,7),(1,2,8))
STAR=((0,3,4),(1,5,6),(2,7,8),(0,1,2))
FIVE=((0,4,5),(0,1,6),(1,2,7),(2,3,8),(3,9,10))
FORK=((0,1,2),(0,3,4),(1,5,6),(2,7,8),(3,9,10))
HALVES=((THREE,TWO),(STAR,ONE),(FOUR,ONE),(FIVE,),(FORK,),(TWO,TWO,ONE),(THREE,ONE,ONE),
        (TWO,TWO),(THREE,ONE),(TWO,ONE,ONE),(ONE,ONE,ONE,ONE))
PAIRS={29:((0,7),(1,7),(2,7),(0,8),(3,9),(4,9),(1,8),(2,8)),
       30:((5,7),(0,9),(1,9),(2,9),(6,8)),
       'four':((4,10),(3,10),(1,9),(0,9),(2,9),(6,8))}


def shape(k):
    pieces = HALVES[k]
    weights = Counter((i,v) for i,B in enumerate(pieces) for row in B for v in row)
    order = sorted(weights,key=lambda p:(-weights[p],p))
    c = sum(v==2 for v in weights.values())
    bases = [tuple(order.index((i,v)) for v in row) for i,B in enumerate(pieces)
             for row in B]
    return c,bases


def verify():
    for n,pairs in PAIRS.items():
        if n=='four':
            expected = {tuple(sorted(g)) for g in flat['graphs'](9,4)
                        if sum(len(c)==1 for c in g)>=2}
        else:
            expected = {tuple(sorted(g)) for g in flat['graphs'](9,34-n)
                        if sum(len(c)>1 for c in g)>1}
        seen = set()
        for a,b in pairs:
            graph = []
            for B in HALVES[a]+HALVES[b]:
                masks = tuple(sum(1<<j for j,R in enumerate(B) if i!=j and set(Q)&set(R))
                              for i,Q in enumerate(B))
                graph.append(flat['canon'](masks))
            seen.add(tuple(sorted(graph)))
        assert seen==expected and len(pairs)==len(seen)


def stream():
    for k in range(len(HALVES)):
        c,bases = shape(k)
        yield ' '.join(map(str,(k,c,len(bases),*(v for t in bases for v in t))))+'\n'


if __name__ == '__main__':
    if not __debug__ or len(sys.argv)!=3 or sys.argv[2] not in ('29','30','four'):
        raise SystemExit('Run python3 -B active_split.py /tmp/split 29')
    verify()
    data = ''.join(stream())
    mode = 'four' if sys.argv[2]=='four' else int(sys.argv[2])
    for a,b in PAIRS[mode]:
        for p in ((4,) if mode=='four' else (2,3)):
            subprocess.run([sys.argv[1],str(a),str(b),str(p)],
                           input=data,text=True,check=True)
