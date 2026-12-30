"""Directed bounds for two disjoint three-base stars and five loose bases."""
from pathlib import Path
import runpy

bounds=runpy.run_path(str(Path(__file__).resolve().parents[1]/'four-bases/check.py'))
C,P=bounds['shared'],bounds['private']
threshold=10**8
cases={}
for kind,dx,dy,limit in [('neither',0,0,5),('centres',1,1,0),('leaf',1,0,4)]:
    scores=[]
    for m in range(6):
        for t in range(6):
            for j in range(limit+1):
                v=15-3*m+j
                w=15-3*t+j+(kind=='leaf')
                score=C(3,m+dx)+C(3,t+dy)+P(6,v)+P(6,w)+P(15,50-2*(m+t))
                scores.append(score)
                if score>=threshold:
                    cap=40-2*(m+t)+j+(kind!='neither')
                    floor=cap-(score-threshold)//(2*bounds['B'])
                    cases[kind,m,t,j]=(score,floor,cap)
    print(kind,'max',max(scores),'best below threshold',max(s for s in scores if s<threshold))
print(cases)
assert not any(k[0]!='leaf' for k in cases)
assert len(cases)==3 and min(row[1] for row in cases.values())==36
