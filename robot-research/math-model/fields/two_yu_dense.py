"""Run the small-closure checks and export the two-copy data for 049zzf."""
import sys
import itertools as I
from two_yu_oh import Geometry, Solve, bits, stable


def geometry():
    z=(0,0)
    a=(0,1)
    b=(0,-1)
    e=(1,0)
    m=(-1,0)
    g=Geometry(((1,2),(b,e,m,b,m,e,z,a,a)))
    g.reduce()
    assert len(g.old)==23 and len(g.S)==len(g.uncovered_old)==4
    return g


class Robust(Solve):
    def test(self,D,r=1):
        self.n[r,len(D)]+=1
        k=len(D)
        assert not self.old.intersection(D) and len(set(D))==k
        S=[self.support(x) for x in D]
        H=self.g.graph(D)
        T=[]
        for i,j in I.combinations(range(k),2):
            if H[i]>>j&1:
                if H[i]&H[j]:
                    T.append(((1<<i)|(1<<j)|(H[i]&H[j]),0))
                for p in bits(S[i]&S[j]):
                    T.append(((1<<i)|(1<<j),self.ones[p]))
        masks=[0]*(1<<k)
        for R in range(1<<k):
            K=self.all
            for i in bits(R):
                if H[i]&R:
                    K=0
                    break
                K&=self.avoid[D[i]]
            if not K:continue
            for t,old in T:
                if not t&R:K&=old
            masks[R]=K
        A=0
        omit=[0]*k
        for R,K in enumerate(masks):
            A|=K
            for j in range(k):
                if not R>>j&1:omit[j]|=K
        assert A and all(omit) and all(A&~z for z in self.ones)
        if r==2:
            assert all(A&~(v|w) for v,w in I.combinations(self.ones,2))
            assert all(u&~v for u in omit for v in self.ones)
            if k==2:assert masks[0]

    def inspect(self,U):
        self.test((),2)
        A=[self.pairs(p,False) for p in U]
        assert all(not self.pairs(p,True) for p in U)
        for p in self.Q:
            for P in self.pairs(p,False):self.test(P)
        for a,b in I.combinations(range(len(A)),2):
            for P,R in I.product(A[a],A[b]):
                if not set(P)&set(R):self.test(P+R)
        for i,a in enumerate(A):
            for P in a:
                self.test(P,2)
                for x,y in (P,P[::-1]):
                    for j in bits(self.support(x)):
                        z=self.g.cross(x,self.Q[j])
                        if z!=y:self.test((*P,z))
                    for p in U:
                        if p==U[i]:continue
                        z=self.g.cross(p,x)
                        h=self.g.cross(p,z)
                        if not set(P)&{z,h} and z not in self.old:self.test((*P,z,h))
        print(len(self.Q),len(self.options),dict(self.n),file=sys.stderr)


def export(g,J):
    Q=stable(g,g.old+J)
    sol=Robust(g,Q)
    U=g.uncovered_old
    sol.inspect(U)
    D=sorted({g.cross(p,q) for p,q in I.combinations(Q,2)}-set(Q))
    print(len(Q),len(sol.options),len(D),4-len(J))
    print(*(Q.index(p) for p in U))
    for x in Q+D:print(*(s for y in x for s in y))
    print(*sol.options)


if __name__=="__main__":
    g=geometry()
    export(g,[])
    for x in g.S:export(g,[x])
