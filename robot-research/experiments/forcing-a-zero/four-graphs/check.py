# check.py [k ...] : independent check of chart<k>.json and cert<k>.json.  Python standard library only (fractions); own polynomial arithmetic; no sympy.
# What is checked, exactly (polynomial identities with rational coefficients, not at sample points, except (1a)):
#  (1) the chart: (1a) the "given" vectors are the hand formulas (at 25 random rational points; they contain divisions);
#      (1b) every cross-product step: cross(V_i, V_j) * den = g * V_k as polynomials;  "lin" steps: V_k = V_i + f V_j;
#      (1c) V_i . V_j = 0 identically for every right angle of the graph (read from graphs.txt) except the final one, where V_i . V_j = P.
#  (2) the factorisation of P (or, mode "quadratic", of C and of B^2 - 4AC where P = A f^2 + B f + C);
#  (3) every factor with more than one term has a certificate of sign, and the signs combine to: P != 0 (direct), or C != 0 and B^2 - 4AC < 0 (quadratic).
#  Control (4): at 25 random rational points all rays of the chart are pairwise different (so the graph minus its final right angle does embed).
import sys, json, random, itertools
from fractions import Fraction as Fr
class Pol:
    """Laurent polynomial: dict exponent-tuple -> Fraction"""
    __slots__=('d',)
    def __init__(s,d): s.d={m:c for m,c in d.items() if c!=0}
    @staticmethod
    def c(x): return x if isinstance(x,Pol) else Pol({ZERO:Fr(x)})
    def __add__(s,o):
        o=Pol.c(o); d=dict(s.d)
        for m,c in o.d.items(): d[m]=d.get(m,0)+c
        return Pol(d)
    __radd__=__add__
    def __neg__(s): return Pol({m:-c for m,c in s.d.items()})
    def __sub__(s,o): return s+(-Pol.c(o))
    def __rsub__(s,o): return Pol.c(o)+(-s)
    def __mul__(s,o):
        o=Pol.c(o); d={}
        for m,c in s.d.items():
            for n,e in o.d.items():
                k=tuple(map(sum,zip(m,n))); d[k]=d.get(k,0)+c*e
        return Pol(d)
    __rmul__=__mul__
    def __pow__(s,n):
        assert isinstance(n,int) and n>=0; r=Pol.c(1)
        for _ in range(n): r=r*s
        return r
    def __eq__(s,o): return s.d==Pol.c(o).d
NAMES=[]; ZERO=()
def setup(names):
    global NAMES, ZERO, ENV
    NAMES=list(names); ZERO=tuple([0]*len(NAMES)); ENV={n:Pol({tuple(int(i==j) for j in range(len(NAMES))):Fr(1)}) for i,n in enumerate(NAMES)}
    ENV['tinv']=Pol({tuple(-int(n=='t') for n in NAMES):Fr(1)})
def P_(s,env=None): return Pol.c(eval(s,{'__builtins__':{}},dict(env or ENV)))
def mono(exps,vars_): 
    e=[0]*len(NAMES)
    for n,x in zip(vars_,exps):
        if x: e[NAMES.index(n)]+=x
    return tuple(e)
dot=lambda u,v: u[0]*v[0]+u[1]*v[1]+u[2]*v[2]
cross=lambda u,v: [u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]]
def check_claim(cl,params):
    Q=P_(cl['poly'])*cl['sign']
    def minus_terms(H,terms,vars_,glob):
        for T in terms:
            lam,rho=Fr(T['lam']),Fr(T['rho']); assert lam>0 and rho>0
            s1,s2=T['s1'],T['s2']; assert all((a+b)%2==0 for a,b in zip(s1,s2)); m=[(a+b)//2 for a,b in zip(s1,s2)]
            if glob: assert all(a%2==0 for a in s1+s2) and T['sg'] in (1,-1)
            else: assert T['sg']==1
            H=H-Pol({mono(s1,vars_):lam*rho})-Pol({mono(s2,vars_):lam/rho})+Pol({mono(m,vars_):2*T['sg']*lam})
        return H
    if cl['kind']=='global':
        R=minus_terms(Q,cl['terms'],cl['vars'],True)
        assert R.d and all(c>0 and all(e%2==0 for e in m) for m,c in R.d.items()), 'remainder'
        return '%d squares, remainder %d even monomials with positive coefficients'%(len(cl['terms']),len(R.d))
    flips=[]; n=0; other=0
    for ca in cl['cases']:
        env=dict(ENV)
        for v,e in ca['subs'].items(): env[v]=P_(e)
        H=minus_terms(P_(cl['poly'],env)*cl['sign'],ca['terms'],ca['vars'],False); n+=len(ca['terms'])
        assert H.d and all(c>0 for c in H.d.values()), 'remainder in case '+ca['region']
        wk=[NAMES.index(v) for v in ca['weak']]; assert any(all(m[i]==0 for i in wk) for m in H.d), 'no monomial free of the weak variables'
        if all(e=='-'+v for v,e in ca['subs'].items()): flips.append(frozenset(ca['subs']))
        else:
            other+=1   # a variable that is not replaced may be negative: it must occur with even exponents only
            assert all(m[i]%2==0 for m in H.d for i,v in enumerate(NAMES) if v in params and v not in ca['subs']), 'odd exponent of a free variable'
    if not other:      # pure sign cases: all sign patterns of the variables with odd exponents must be present
        odd={NAMES[i] for m in Q.d for i,e in enumerate(m) if e%2}; assert set(flips)=={frozenset(x) for r in range(len(odd)+1) for x in itertools.combinations(sorted(odd),r)}, 'orthants'
        return '%d orthants (all sign patterns of %s), %d inequalities'%(len(flips),sorted(odd),n)
    return '%d cases, after substitution only positive coefficients (%d inequalities); regions: %s'%(len(cl['cases']),n,' | '.join(c['region'] for c in cl['cases']))
def main(k):
    J=json.load(open('chart%d.json'%k)); C=json.load(open('cert%d.json'%k)); params=J['params']; setup(params+['x','y','w'])
    base={0:0,10:0,20:0}.get(k,k)
    L=[l.split() for l in open('graphs.txt') if l.strip()][base]; n=int(L[0]); E=[tuple(map(int,x.split('-'))) for x in L[2:]]
    V={int(i):[P_(x) for x in v] for i,v in J['vec'].items()}; assert sorted(V)==list(range(n)), 'rays'
    P=P_(J['P']); fin=set(J['final']); rnd=random.Random(k)
    # (1a), (4)
    pts=0; distinct=0
    while pts<25:
        val={p:Fr(rnd.choice((-1,1))*rnd.randint(1,9973),rnd.randint(1,9973)) for p in params}
        ev=lambda s: eval(s,{'__builtins__':{}},dict(val))
        for r in J['rec']:
            if r['kind']=='given':
                src=[ev(x) for x in r['src']]; vv=[ev(x) for x in J['vec'][str(r['k'])]]; assert [x*ev(r['den']) for x in src]==[ev(r['g'])*x for x in vv] and ev(r['g'])!=0 and ev(r['den'])!=0
        W={i:[ev(x) for x in J['vec'][str(i)]] for i in range(n)}
        distinct+=all(any(c!=0 for c in cross(W[i],W[j])) for i in range(n) for j in range(i))
        pts+=1
    # (1b)
    for r in J['rec']:
        if r['kind']=='x': assert [c*P_(r['den']) for c in cross(V[r['i']],V[r['j']])]==[P_(r['g'])*c for c in V[r['k']]], ('step',r['k'])
        if r['kind']=='lin': assert [a+ENV['f']*b for a,b in zip(V[r['i']],V[r['j']])]==V[r['k']]
    # (1c)
    for i,j in E:
        d=dot(V[i],V[j])
        if {i,j}==fin: assert d==P, 'final'
        else: assert d==0, ('edge',i,j)
    assert any({i,j}==fin for i,j in E)
    # (2), (3)
    claims={}; rep=[]
    for cl in C['claims']: rep.append('     %-18s %s'%(cl['name'],check_claim(cl,params))); claims[frozenset(P_(cl['poly']).d.items())]=cl['sign']
    def sign_of(fac):
        tot=Pol.c(Fr(fac['const'])); sg=1 if Fr(fac['const'])>0 else -1
        for f,e in fac['factors']:
            q=P_(f); tot=tot*q**e
            if len(q.d)>1: s=claims[frozenset(q.d.items())]; sg*=s**e      # KeyError = a factor without certificate
            elif e%2: sg=None if sg is None else sg                           # a single monomial: not 0 where the parameters are not 0; its sign is not needed below
        return tot,sg
    if C['mode']=='direct':
        tot,sg=sign_of(C['fac']['P']); assert tot==P; concl='P = (monomial) x (factors of one sign): P != 0 where all parameters are non-zero'
    else:
        fi=NAMES.index('f'); co={}
        for m,c in P.d.items(): co.setdefault(m[fi],{})[m[:fi]+(0,)+m[fi+1:]]=c
        assert set(co)<={0,1,2}; A,B,Cc=[Pol(co.get(i,{})) for i in (2,1,0)]
        tc,sc=sign_of(C['fac']['C']); td,sd=sign_of(C['fac']['disc']); assert tc==Cc and td==B*B-4*A*Cc
        assert all(len(P_(f).d)>1 or e%2==0 for f,e in C['fac']['disc']['factors']+C['fac']['C']['factors']) and sd==-1 and sc in (1,-1)
        concl='P = A f^2 + B f + C with C != 0 and B^2 - 4AC < 0 everywhere (parameters non-zero): no real f with P = 0'
    print('graph %d (chart %d): %d rays, %d right angles; chart identities exact; given rays at %d rational points; rays pairwise different at %d of them'%(base,k,n,len(E),pts,distinct))
    print('\n'.join(rep)); print('   ->',concl)
if __name__=='__main__':
    for k in map(int,sys.argv[1:] or ['0','1','2','3']): main(k)
