"""092g. Nine bases off an actual basis on 29 rays."""
from collections import Counter
from itertools import permutations, product, combinations_with_replacement
from pathlib import Path
import os
import subprocess
import sys
import eight as e
import residual


def possibilities(plane, old, r, cap, free_max):
    # Sign, old pair number or negative name for a new normal.
    opts = [(a,b) for a in range(2) for b in (*range(1,old+1), *range(-1,-free_max-1,-1))]
    seen=set()
    for n in range(1 if r==1 else 0,cap+1):
        for ch in combinations_with_replacement(opts,n):
            groups=Counter(ch)
            if any(k<0 and (1-a,k) in groups for a,k in ch):
                continue
            if any(groups[0,k]+groups[1,k]+2+r>7 for k in range(1,old+1)):
                continue
            if r==3 and sum(a<0 for a in set(b for t,b in ch))>2:
                continue
            if r and any(r+groups[t,k]>5 for t,k in ch if k<0):
                continue
            ident=signature(ch,plane,(0,1,2,3))
            if ident in seen:continue
            seen.add(ident)
            yield ch

def signature(ch, i, f):
    # Preserve the pairing of the used mates in old pairs.
    old,extra=[],[]
    for k in set(v for _,v in ch):
        words=tuple(sorted(int(all(f[int(c)] for c in e.SIGNS[i][t]))
                       for t,v in ch if v==k))
        (old if k>0 else extra).append(words)
    return tuple(sorted(old)),tuple(sorted(extra))

def sig(channels,pi,f):
    out=[None]*3
    for i,c in enumerate(channels,1): out[pi[i]-1]=signature(c,i,f)
    return tuple(out)

def maps(ws, ns, keep):
    labels=[int(w[0])^int(w[1]) if len(w)==2 else 0 for w in ws]
    rank=[(int(x>0),i,abs(x)) for i,x in zip(labels,ns)]
    mates=[(i,j)for j,b in enumerate(rank) for i,a in enumerate(rank[:j]) if a==b and a[1]]
    tags=tuple((w,int(z>0))for w,z in zip(ws,ns))
    for f,new in keep:
        tr=tuple(zip(new,(int(z>0)for z in ns)))
        assert sorted(tags)==sorted(tr)
        groups=[(tuple(j for j,x in enumerate(tr) if x==key),
                 tuple(j for j,x in enumerate(tags) if x==key)) for key in sorted(set(tags))]
        for a in product(*(permutations(dst) for src,dst in groups)):
            tau=[0]*9
            for (src,_),dst in zip(groups,a):
                for i,j in zip(src,dst):tau[i]=j
            if all(rank[tau[i]]==rank[tau[j]] for i,j in mates):
                yield f,tuple(tau)

def records(r, n, low, high):
    assert sum(r)==7 and min(r)>0 and n==29
    geom=e.geometry(r)
    options=[list(possibilities(i,b-1,b,3,3))for i,b in enumerate(r,1)]
    for channels in product(*options):
        sides=tuple(map(len,channels))
        g=9-sum(sides)
        if not low<=g<=high:continue
        free=sum(len(set(k for t,k in ch if k<0))for ch in channels)
        m=n-11-free
        p=3*9-sum(sides)-m
        if m<15:continue
        canon=sig(channels,(0,1,2,3),(0,1,2,3))
        if any(sig(channels,*z)<canon for z in geom):continue
        actions=[f for pi,f in geom if sig(channels,pi,f)==canon]
        side=tuple(e.SIGNS[i][t]for i,ch in enumerate(channels,1)for t,k in ch)
        ns=(0,)*g+tuple(v for ch in channels for _,v in ch)
        required=''.join(c for c in '0123' if any(all(c in e.SIGNS[i][t] for t,v in ch)
                               for i,ch in enumerate(channels,1)))
        if g<len(required):continue
        for t in combinations_with_replacement(e.TRIPLES,g):
            if any(all(c in w for w in t) for c in required):continue
            ws=t+side
            keep=[]
            for f in actions:
                new=tuple(''.join(sorted(str(f[int(c)])for c in w))for w in ws)
                v=tuple(sorted(new[:g]))
                if v<t:break
                if v==t:keep.append((f,new))
            else:
                images=list(maps(ws, ns, keep))
                assert ((0,1,2,3),tuple(range(9)))in images
                yield sides,p,ws,ns,images


def emit(r,lo,hi):
    c=Counter()
    for s,p,ws,ns,images in records(r,29,lo,hi):
        c[9-sum(s),p]+=1
        print(*s,p,*ws,*ns,len(images))
        for a,b in images:print(*a,*b)
    print(r,sum(c.values()),sorted(c.items()),file=sys.stderr)


def source():
    s = Path(__file__).with_name('eight.cpp').read_text()

    def rep(a, b):
        nonlocal s
        assert s.count(a) == 1, a
        s = s.replace(a, b)

    rep('constexpr int R=8;', 'constexpr int R=9;')
    # Up to three rows can now have the same normal.
    rep('assert(!adj[i] && !adj[j]);', '')
    rep('weight(v)>min(T-10,T-6-r[1])', 'weight(v)>4')
    rep('weight(v)>5-s[i]', 'weight(v)>6-s[i]')
    rep('if(d[x]+d[y]+d[w]>T-6)return;', 'if(d[x]+d[y]+d[w]>7)return;')
    rep('id[4][3]', 'id[4][4]')
    rep('v>=-2', 'v>=-3')
    rep('            if(i>=AX && weight(extra[i])<need)return;', '''            if(d[i]>=3 && 2*d[i]+max(need,weight(extra[i]))>N-21)return;
            if(d[i]==4 && shared<32-N)return;
            if(i>=AX && weight(extra[i])<need)return;''')
    return s


def build(work):
    work.mkdir(parents=True, exist_ok=True)
    file = work/'nine.cpp'
    file.write_text(source())
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-march=native',
                    file, '-o', work/'nine'], check=True)
    residual.build(work, 14, False)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    if sys.argv[1] == 'build':
        build(Path(sys.argv[2]).resolve())
    else:
        assert sys.argv[1] in ('331', '322', '421')
        emit(tuple(map(int, sys.argv[1])), int(sys.argv[2]), int(sys.argv[3]))
