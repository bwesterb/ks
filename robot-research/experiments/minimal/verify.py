from full import *
import glob
seen={};
for f in sorted(glob.glob('loop.*.pkl')):
    for k,n,F,W,r,D in pickle.load(open(f,'rb')):
        if r=='closed' and D['mina']>.02 and (k,len(F)) not in seen: seen[k,len(F)]=(n,F,W)
p=int(sys.argv[1]);S=collections.Counter()
for (k,m),(n,F,W) in sorted(seen.items())[p::6]:
    r,D=trace2(W,F,h0=.015,tmax=12)
    # generic point: is its own orthogonality graph exactly F, uncolourable, vertex-critical?
    U=vcrit(W,1);S[r]+=1
    print(k,n,m,r,'min angle %.3f length %.2f closing error %.0e largest change %.2f new %d'%(D['mina'],D['L'],D.get('cl',9),D['emax'],len(D['new'])),'graph=F',sorted(orth(W))==sorted(F),'critical',U is not None and len(U)==n,flush=True)
print('SUM',dict(S))
