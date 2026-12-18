import sys,collections
d=collections.defaultdict(float); c=collections.defaultdict(int); T=0
for f in sys.argv[1:]:
    for l in open(f):
        x=l.split()
        if len(x)!=15: continue
        m=int(x[0]); o=int(x[10]); t=float(x[8])/1e6
        d[m,o]+=t; c[m,o]+=1; T+=t
ms=sorted({k[0] for k in d})
print("time(s) [count] by bases x outcome (1 precheck, 2 unsat at first call, 3 libdead, 4 unsat after models); total %.1fs"%T)
for m in ms:
    print(f"{m:3d} "+" ".join(f"{d[m,o]:9.2f} [{c[m,o]:7d}]" for o in (1,2,3,4,5)))
