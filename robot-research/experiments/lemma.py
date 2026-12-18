import sys,glob
# counting bound: dead if (sum of the K largest per-edge transversal counts) < #transversals, K = ex(n;C4) - 3m
for n,files in ((22,['out/c22.txt']),(23,glob.glob('out/c23/part*.txt')),(24,glob.glob('out/c24/part*.txt'))):
    tot=kill=killmodel=0; best=0; bestrow=None; k2=0;k2m=0
    for f in files:
        for l in open(f):
            x=l.split()
            if len(x)!=15 or x[3]=='1': continue
            m=int(x[0]); nt,K,top,maxc=map(int,x[11:15]); models=int(x[6])
            tot+=1
            if top<nt: kill+=1; killmodel+= models>0
            # weaker variant: K edges each killing at most maxc
            r=nt/top if top else 0
            if r>best: best=r; bestrow=l.strip()
    print(n,"non-precheck structures",tot,"killed by bound",kill,"of which with model",killmodel,"max ntrans/topK=%.3f"%best,"|",bestrow)
