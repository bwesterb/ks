import sys,glob,collections
for n,files in ((22,['out/c22.txt']),(23,glob.glob('out/c23/part*.txt')),(24,glob.glob('out/c24/part*.txt'))):
    d=collections.defaultdict(lambda:[0,0.0,0,0.0]); T=0
    for f in files:
        for l in open(f):
            x=l.split()
            if len(x)!=15: continue
            k=3*int(x[0])-n; t=float(x[8])/1e6; a=d[k]; a[0]+=1; a[1]+=t; a[2]+=int(x[6])>0; a[3]=max(a[3],t); T+=t
    print(f"n={n} total {T:.1f}s;  d=3m-n: count, time_s, %time, ms/structure, #with model, max single (s)")
    for k in sorted(d):
        a=d[k]; print(f"  d={k:2d} m={(k+n)//3:2d} {a[0]:8d} {a[1]:9.2f} {100*a[1]/T:6.2f}% {1000*a[1]/a[0]:10.3f} {a[2]:7d} {a[3]:8.2f}")
