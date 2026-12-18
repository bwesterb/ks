import sys,collections
# columns: m pend nvars pre aut calls models obs time_us libgb outcome ntrans K topK maxc
def load(files):
    for f in files:
        for l in open(f):
            x=l.split()
            if len(x)==15: yield [float(v) for v in x]
rows=list(load(sys.argv[2:]))
key=int(sys.argv[1]); N=0
T=sum(r[8] for r in rows)/1e6
print(f"structures={len(rows)} time={T:.1f}s")
def table(kf,name):
    d=collections.defaultdict(lambda:[0]*9)
    for r in rows:
        a=d[kf(r)]
        a[0]+=1; a[1]+=r[3]; a[2]+=(r[10]==2); a[3]+=(r[6]>0); a[4]+=(r[10]==3); a[5]+=r[8]/1e6; a[6]+=r[5]; a[7]+=r[6]; a[8]+=(r[9]==1)
    print(f"{name:>6} {'count':>8} {'%cnt':>6} {'precheck':>8} {'unsat0':>8} {'hasmodel':>8} {'libdead':>8} {'GBlib':>8} {'calls':>8} {'models':>8} {'time_s':>9} {'%time':>6} {'ms/str':>8}")
    for k in sorted(d):
        a=d[k]
        print(f"{k:>6} {a[0]:8d} {100*a[0]/len(rows):6.2f} {int(a[1]):8d} {a[2]:8d} {a[3]:8d} {a[4]:8d} {a[8]:8d} {int(a[6]):8d} {int(a[7]):8d} {a[5]:9.2f} {100*a[5]/T:6.2f} {1000*a[5]/a[0]:8.2f}")
if key==0: table(lambda r:int(r[0]),"bases")
elif key==1: table(lambda r:int(r[1]),"pend")
elif key==2: table(lambda r:(int(r[9])),"GBlib")
elif key==3:
    import math
    table(lambda r:int(math.log2(r[4])) if r[4]>0 else -1,"lg|Aut|")
elif key==4: table(lambda r:int(r[10]),"outc")
elif key==5: table(lambda r:int(r[0])*3-int({22:22,23:23,24:24,25:25}[N]) ,"3m-n")
