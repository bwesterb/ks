"""056bp42. Small extensions of the shared J = 31 configurations."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import subprocess
import sys
import tempfile
import complete_seven
from repeated_nine import moving, records, closed, roots
from shared_contacts import automorphisms
from thirty_one_additions import palette
from thirty_one_graphs import bits, canonical, dot, normal, triples


@lru_cache(None)
def modulus(f):
    for p in (16007,16111,16127,16139,8191,127,101,47,37,29,23,19,17,13,11,7):
        if len(f)==2:
            return p,-f[0]%p
        for a in range(p):
            x=0
            for b in reversed(f):
                x=(a*x+b)%p
            if not x:
                return p,a
    raise AssertionError(f)


def emit(i,g,z,out):
    # As in shared_contacts.py, sending the modulus just after the
    # five counts. Every realised old geometry is a conjugate of
    # this computation over the same abstract field.
    G,A,f=z
    q=len(g)
    p,a=modulus(f)
    assert sum(v*a**k for k,v in enumerate(f))%p==0

    def val(x):
        assert all(isinstance(c,int) for v in x for c in v)
        return tuple(sum(c*a**j for j,c in enumerate(v))%p for v in x)

    M=val(G)
    V=list(map(val,A))

    def per(m,n,u,v):
        d=M[0]*m[0]*n[0]+M[1]*m[1]*n[1]+M[2]*m[2]*n[2]
        return d%p==0 and not dot(G,u,v)

    D={}
    for u,v in combinations(range(q),2):
        if g[u]&g[v]:
            continue
        w=normal(G,A[u],A[v])
        r=val(w)
        s=1<<u|1<<v
        for j in range(q):
            if j not in (u,v) and per(r,V[j],w,A[j]):
                s|=1<<j
        D[s]=(w,r)
    S=list(D)
    E=[(j,k) for (j,(w,r)),(k,(z,t)) in combinations(enumerate(D.values()),2)
       if per(r,t,w,z)]
    H=[set() for _ in S]
    for j,k in E:
        H[j].add(k)
        H[k].add(j)
    anch={j for j,s in enumerate(S) if any(g[u]&s for u in bits(s))}
    assert all(2<=s.bit_count()<=9 for s in S)
    args=[31-q,
          int(any(H[j]&anch for j in anch)),
          max(map(len,H)),
          max(len(h&anch) for h in H),
          int(any(H[j]&H[k] for j,k in E))]
    for b in (False,True):
        for k in range(2,11):
            args.append(sum((j in anch)==b and s.bit_count()>=k for j,s in enumerate(S)))

    C=palette(g)
    if len(C)>64:
        C=[C[(len(C)*j)//64] for j in range(64)]
    aut=automorphisms(g)
    assert C and aut
    print(i,q,len(C),len(S),len(E),p,file=out)
    print(*g,file=out)
    print(*C,file=out)
    print(*S,file=out)
    for j,k in E:
        print(j+q+1,k+q+1,file=out)
    print(*M,file=out)
    for v in V:
        print(*v,file=out)
    for w,r in D.values():
        print(*r,file=out)
    masks=[1<<j for j in range(q)]+[0]+S

    def representative(k,s):
        return int(all(masks.index(sum(1<<p[j] for j in bits(s)))>=k for p in aut))

    print(*(representative(k,s) for k,s in enumerate(masks)),file=out)
    out.flush()
    return args



def emit_free(i,g,z,out):
    # At most one rotating old neighbour. First find every
    # common normal determined by two fixed old vertices.
    G,A,f=z
    q=len(g)
    free=[j for j in range(q) if A[j] is None]
    fixed=[j for j in range(q) if A[j] is not None]
    pivot=next(j for j in fixed if g[j]>>free[0]&1)
    oblique=[j for j in fixed if j!=pivot and not g[pivot]>>j&1]
    D={}
    for j,k in combinations(fixed,2):
        if g[j]&g[k]:
            continue
        w=normal(G,A[j],A[k])
        s=sum(1<<l for l in fixed if not dot(G,w,A[l]))
        D[s]=w
    # Such a normal may have one rotating supporter only
    # when it forces a valid additional pair about the pole.
    H={}
    for k,w in D.items():
        if k>>pivot&1:
            continue
        h=normal(G,A[pivot],w)
        r=normal(G,A[pivot],h)
        if all(dot(G,x,A[j]) for x in (h,r) for j in fixed if j!=pivot):
            for j in free:
                H[k|1<<j]=w
    D.update(H)
    # A two-element support with one rotating member and
    # one oblique fixed member may still vary in position.
    for j in free:
        for k in oblique:
            D[1<<j|1<<k]=None
    S=list(D)
    p,a=modulus(f)
    assert sum(v*a**k for k,v in enumerate(f))%p==0
    def val(x):
        if x is None:
            return (0,0,0)
        assert all(isinstance(c,int) for v in x for c in v)
        return tuple(sum(c*a**j for j,c in enumerate(v))%p for v in x)
    M=val(G)
    V=list(map(val,A))
    E=[(j,k) for (j,w),(k,v) in combinations(enumerate(D.values()),2)
       if w is not None and v is not None and not dot(G,w,v)]
    anch={j for j,s in enumerate(S) if any(g[u]&s for u in bits(s))}
    assert all(2<=s.bit_count()<=9 for s in S)
    args=[31-q,int(any(j in anch and k in anch for j,k in E)),10,10,1]
    for b in (False,True):
        for k in range(2,11):
            args.append(sum((j in anch)==b and s.bit_count()>=k for j,s in enumerate(S)))
    C=palette(g)
    aut=[t for t in automorphisms(g) if all(t[j] in free for j in free)]
    assert C and aut
    assert 0<len(C)<=192
    print(i,q,len(C),len(S),len(E),p,sum(1<<j for j in free),file=out)
    print(*g,file=out)
    print(*C,file=out)
    print(*S,file=out)
    for j,k in E:
        print(j+q+1,k+q+1,file=out)
    print(*M,file=out)
    for v in V:
        print(*v,file=out)
    for w in D.values():
        print(*val(w),file=out)
    masks=[1<<j for j in range(q)]+[0]+S
    def representative(k,s):
        return int(all(masks.index(sum(1<<t[j] for j in bits(s)))>=k for t in aut))
    print(*(representative(k,s) for k,s in enumerate(masks)),file=out)
    print(len(aut),file=out)
    for t in aut:
        print(*(masks.index(sum(1<<t[j] for j in bits(s))) for s in masks),file=out)
    out.flush()
    return args



def ck_graph():
    # The 25 old rays include the 19 fixed positions of 049q.
    ck=Path(complete_seven.__file__).resolve().parents[2]/'experiments/local-minimality/ck31.txt'
    rows=ck.read_text().splitlines()
    V=[list(map(int,r.split())) for r in rows[1:]]
    assert len(V)==31 and all(len(v)==6 and not any(v[1::2]) for v in V)
    g=[sum(1<<j for j,y in enumerate(V) if not sum(a*b for a,b in zip(x,y)))
       for x in V]
    seed={0,2,3,4,9,10,11,14,15,16,19,20,21,23,24,25,26,27,28}
    bases=triples(g)
    old=sorted({j for i in (2,3,5,10,11,12,13,14,15) for j in bases[i]})
    assert seed.issubset(old) and len(old)==25
    return canonical(tuple(sum(1<<j for j,v in enumerate(old) if g[u]>>v&1)
                           for u in old))


def main(first,second,gen,test,*which):
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    free="--moving" in which
    which=[v for v in which if v!="--moving"]
    d=records((first,second))
    ck=ck_graph()
    counts=Counter()
    for i,g in enumerate(sorted(d)):
        if which and str(i) not in which:
            continue
        if free and any(closed(g,u)[0]==len(g) for u in roots(g)):
            continue
        a=moving(g)
        if not a:
            continue
        assert len(a)==1
        z=a[0]
        if (None in z[1])!=free:
            continue
        if g==ck:
            print(i,len(g),'CK',flush=True)
            counts['CK']+=1
            continue
        with tempfile.TemporaryFile(mode='w+') as out:
            args=(emit_free if free else emit)(i,g,z,out)
            p=subprocess.run([gen,*map(str,args)],stdout=out,stderr=subprocess.PIPE,
                             check=True,text=True)
            shapes=sum(int(l.split()[-1]) for l in p.stderr.splitlines())
            out.seek(0)
            r=subprocess.run([test],stdin=out,stderr=subprocess.PIPE,text=True)
            msg=r.stderr.splitlines()[-1]
            print(i,len(g),msg,flush=True)
            r.check_returncode()
            assert shapes==int(msg.split()[0])
            counts[len(g)]+=1
    print(counts)


if __name__=='__main__':
    main(*sys.argv[1:])
