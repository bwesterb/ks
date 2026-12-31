"""Incidences for the three proposed predecessor sets of 056bx."""
from itertools import permutations
from pathlib import Path
import os
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent


def forms():
    # The first column says whether one target occurs on a removed basis.
    # Each tuple is the list of exterior bases through one exterior ray.
    for coincident,slots in [
            (0,[(0,1),(0,),(0,),(1,),(1,),(2,),(2,),(2,)]),
            (1,[(0,1),(0,),(0,),(1,),(1,),(2,3),(2,),(2,),(3,),(3,)]),
            (1,[(0,1),(0,),(0,),(1,),(1,2),(2,),(2,),(3,),(3,),(3,)]),
            (1,[(0,1,2),(0,),(0,),(1,),(1,),(2,),(2,),(3,),(3,),(3,)])]:
        fixed=[]
        start=3
        for i,k in enumerate((2-coincident,2,2)):
            for _ in range(k):
                fixed.append((i,start,start+1))
                start+=2
        e=3+coincident
        assert start+len(slots)==23
        exterior=[tuple(start+j for j,S in enumerate(slots) if k in S)
                  for k in range(e)]
        assert all(len(F)==3 for F in exterior)
        # Permute the exterior bases while preserving the multiset of
        # incidence lists. Equal incidence lists admit all slot permutations.
        maps=[]
        for p in permutations(range(e)):
            permuted=[tuple(sorted(p[k] for k in S)) for S in slots]
            if sorted(permuted)==sorted(slots):
                maps.append(permuted)
        seen=set()
        for P in permutations(range(len(slots)),3-coincident):
            multiplicities=[len(S)+int(j in P) for j,S in enumerate(slots)]
            if max(multiplicities)>3 or multiplicities.count(3)>1:
                continue
            key=min(tuple(sorted(M[j] for j in P)) for M in maps)
            if key in seen:
                continue
            seen.add(key)
            choices=[0]*coincident+[start+j for j in P]
            source=[(x,23+2*i,24+2*i) for i,x in enumerate(choices)]
            yield coincident,fixed+exterior+source


def check():
    jobs=list(forms())
    assert len(jobs)==28
    data=''.join(' '.join(map(str,[j,*[i for F in rows for i in F]]))+'\n'
                 for j,(_,rows) in enumerate(jobs))
    with tempfile.TemporaryDirectory() as work:
        exe=Path(work)/'triangle'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native',
                        '-std=c++17',HERE/'predecessor_triangle.cpp','-o',exe],check=True)
        result=subprocess.run([exe],input=data,text=True,stdout=subprocess.PIPE,check=True)
    records=result.stdout.splitlines()
    assert len(records)==len(jobs)
    totals=[[0,0],[0,0]]
    for j,line in enumerate(records):
        i,nodes,left=map(int,line.split())
        assert i==j and left==0
        row=totals[jobs[i][0]]
        row[0]+=1
        row[1]+=nodes
    for j,(count,nodes) in enumerate(totals):
        print(j,count,nodes)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
