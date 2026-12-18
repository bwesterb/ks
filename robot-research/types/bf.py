# brute force: for all squarefree graphs of order n, all (k, adj, type) that occur.
import sys, subprocess, itertools, pickle
from kslib import *
NMAX = int(sys.argv[1])
occ = {}   # (k, adj, type) -> min n
for n in range(1, NMAX+1):
    out = subprocess.run('geng -f %d 2>/dev/null || nauty-geng -f %d 2>/dev/null' % (n,n), shell=True, capture_output=True, text=True).stdout.split()
    for g in out:
        _, edges = g6dec(g)
        a = adjm(n, edges)
        cols = colourings(n, edges)
        for k in (1,2,3):
            for b in itertools.permutations(range(n), k):
                adj = 0
                for i in range(k):
                    for j in range(i+1,k):
                        if a[b[i]]>>b[j]&1: adj |= 1 << (0 if (i,j)==(0,1) else 1 if (i,j)==(0,2) else 2)
                t = 0
                for T in cols:
                    t |= 1 << sum(((T>>v)&1)<<i for i,v in enumerate(b))
                occ.setdefault((k,adj,t), n)
    print(n, len(out), len(occ), file=sys.stderr)
pickle.dump(occ, open('bf%d.pkl' % NMAX, 'wb'))
