# split.py mode drop seed < bases.txt : split whole bases into units of the given mode, drop `drop` random units
import sys, random
mode=int(sys.argv[1]); drop=int(sys.argv[2]); random.seed(int(sys.argv[3]))
# frames (rows as signed permutations of e1,e2,e3) whose unit pieces together make the base
F={3:[[(1,0),(1,1),(1,2)],[(-1,0),(1,1),(-1,2)]],
   4:[[(1,0),(1,1),(1,2)],[(1,0),(-1,2),(1,1)]],
   2:[[(1,0),(1,1),(1,2)],[(1,1),(-1,0),(1,2)],[(-1,0),(-1,1),(1,2)],[(-1,1),(1,0),(1,2)]],
   5:[[(1,0),(1,1),(1,2)],[(1,1),(1,0),(-1,2)],[(1,2),(-1,1),(1,0)],[(-1,0),(1,2),(1,1)]]}[mode]
out=[]
for line in sys.stdin:
    v=[float(x) for x in line.split()]
    if len(v)!=9: continue
    e=[v[0:3],v[3:6],v[6:9]]
    for f in F: out.append([s*x for (s,j) in f for x in e[j]])
random.shuffle(out)
for r in out[drop:]: print(" ".join("%.17g"%x for x in r))
