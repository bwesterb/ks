"""Thirteen bases with multiplicities four and three, at k(X)=2."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import tempfile
import os
import subprocess

from last import TRIPLES
from high_frame import label
from double_pole import SIGNS
from six import INTERIOR, replace_once
from row_priority import order_rows


def patterns(N,e):
    # 0 absent, 1 private X mate and extra neighbour of W,
    # 2 mate of both X and W.
    # 3 mate of W and extra neighbour of X.
    for case in range(3+e):
        L = 8 if case >= 2 else 9
        n1, n3 = (1, 2) if case >= 2 else (2, 3)
        for t in ((1, 2) if case in (1,2) else (0,1) if case==3 else (0,)):
            g = L-n1-n3-t
            for sign in combinations_with_replacement((0, 1), n1):
                for same in ([False, True] if len(set(sign)) == 2 else [False]):
                    first = tuple((v,0 if same else i) for i,v in enumerate(sign))
                    for other in combinations_with_replacement((0, 1), t):
                        for repeat in ([False, True] if t == 2 and other[0] == other[1] else [False]):
                            mid = tuple((v,0 if repeat else i) for i,v in enumerate(other))
                            final = ((0,0),)*n3
                            groups = (first, mid, final)
                            # Number of distinct normals used by sides.
                            count = sum(len(set(u)) == 1 for u in groups)
                            if g < (3 if count >= 2 else 2 if count else 0):
                                continue
                            for interior in combinations_with_replacement(TRIPLES,g):
                                if any(all(u in v for v in interior) and
                                       any(all(u in SIGNS[i][d] for d,_ in group)
                                           for i,group in enumerate(groups,1))
                                       for u in '0123'):
                                    continue
                                side=tuple(SIGNS[i][d] for i,group in enumerate(groups,1) for d,_ in group)
                                ns=(None,)*g+tuple(v for group in groups for _,v in group)
                                if e and case!=3:
                                    if same: continue
                                    for j in range(n1):
                                        yield case, interior+side, ns[:g+j]+(-1,)+ns[g+j+1:], 3-int(repeat)
                                else:
                                    yield case, interior+side, ns, 32-N+e-int(repeat)


def orbit(words,ns):
    def code(shift):
        f = [i ^ shift for i in range(4)]
        image = [''.join(sorted(str(f[int(c)]) for c in w)) for w in words]
        image = [(u,ns[j]==-1) for j,u in enumerate(image)]
        target = tuple(sorted(image))
        slots = [tuple(j for j,w in enumerate(image) if w == v)
                 for v in sorted(set(target))]
        same = [(j,l) for j,l in combinations(range(len(words)),2)
                if ns[j] is not None and ns[j] == ns[l] and label(words[j]) == label(words[l])]
        for parts in product(*(permutations(a) for a in slots)):
            order = sum(parts,())
            tau = tuple(order.index(j) for j in range(len(words)))
            sig = target, tuple(sorted(tuple(sorted((tau[a], tau[b]))) for a,b in same))
            yield sig, (f, tau)
    images = [rec for d in (0,3) for rec in code(d)]
    least = min(v for v,t in images)
    return least, [t for v,t in images if v == least]


def repeats(words,p):
    choices=[]
    for c in "0123":
        pos = [j for j,w in enumerate(words) if c in w]
        for k in range(2,p+2):
            for a in combinations(pos,k):
                side=[label(words[j]) for j in a if label(words[j])]
                if len(side)==len(set(side)):
                    choices.append((int(c),a))
    def step(rem,head,start):
        if not rem:
            yield head
            return
        for j in range(start,len(choices)):
            c,a=choices[j]
            if len(a)>min(3,rem+1):continue
            if any(len(set(a)&set(b))>int(c!=z) for z,b in head):continue
            yield from step(rem-len(a)+1,head+((c,a),),j+1)
    yield from step(p,(),0)


def forms(N,e):
    seen=set()
    for c,words,ns,p in patterns(N,e):
        key,maps=orbit(words,ns)
        if (c,key) in seen:continue
        seen.add((c,key))
        sub=set()
        for rep in repeats(words,p):
            least=min(tuple(sorted((f[i],tuple(sorted(tau[j] for j in a)))
                                  for i,a in rep)) for f,tau in maps)
            if least in sub:continue
            sub.add(least)
            yield (c,sum(not label(w) for w in words),p), (words,ns,rep)


def encode(order,c,words,ns,rep):
    duplicates={(j,i): min(a) for i,a in rep for j in a}
    occurrences=[[(int(v),duplicates.get((j,int(v)),j)) for v in w] for j,w in enumerate(words)]
    allv=sorted(set(sum(occurrences,[])))
    colour=''.join(str(a) for a,_ in allv)
    n=len(allv)
    normals=[-1,1]*(3 if c in (1,2) else 4)+([3,-3] if c>=2 else [3])
    unpaired={}
    tail=[]
    for j,w in enumerate(words):
        b=[allv.index(a) for a in occurrences[j]]
        i=label(w)
        if i==1 and ns[j]==-1:
            h=n+len(normals)
            normals.append(1 if w[0]=='0' else -1)
        elif i==1:
            h=n+2*ns[j]+int(w[0]=='0')
        elif i==3:
            h=n+2*(3 if c in (1,2) else 4)
        elif i==2:
            if ns[j] not in unpaired:
                unpaired[ns[j]]=n+len(normals)
                normals.append(2 if w[0]=='0' else -2)
            h=unpaired[ns[j]]
        if i:b.append(h)
        tail.append(tuple(b))
    x=n+len(normals)
    axes=(1,3) if c==3 else (1,2,3) if c else (1,)
    N=x+len(axes)
    assert N==order
    wings=[(x,n+2*i,n+2*i+1) for i in range(3 if c in (1,2) else 4)]
    if c in (1,2):wings.append((x,x+1,x+2))
    if c==2:wings.append((x+2,n+6,n+7))
    if c==3:wings.append((x+1,n+8,n+9))
    bases=wings+tail
    edges={tuple(sorted(e)) for b in bases for e in combinations(b,2)}
    for j,a in enumerate(normals,n):
        if abs(a) in axes:edges.add((j,x+axes.index(abs(a))))
    if c==3: edges.add((x,x+1))
    adj=[set() for _ in range(N)]
    for i,j in edges:
        adj[i].add(j);adj[j].add(i)
    for i,j in combinations(range(N),2):
        if len(adj[i]&adj[j])>1:return
    if sum(bool(adj[i]&adj[j]) for i,j in edges)!=39:return
    return ' '.join(map(str,(N,c,n,x,colour,*normals,*axes,*sum(bases,()))))+'\n'


def instances(N,e):
    data=defaultdict(list)
    for tag,f in forms(N,e):
        rec=encode(N,tag[0],*f)
        if rec:data[tag].append(rec)
    return data


def source():
    s=(Path(__file__).with_name('double_pole.cpp')).read_text()
    for before,after in [
        ('array<RaySet,12> bases','array<RaySet,13> bases'),
        ('Base context[12]','Base context[13]'),
        ('j<12;j++','j<13;j++'),
        ('C.missing=11;','C.missing=12;'),
        ('rbit(12)-1','rbit(13)-1'),
        ('assert(1<=kind&&kind<=4','assert(0<=kind&&kind<=3'),
        ('a+b>8','a+b>9'),('a+1+b<=8','a+1+b<=9'),('8-a);','9-a);'),
        ('r[x]<=3','r[x]<=4'),
        ('if(r[x]==3)high','if(r[x]==4)high'),
        ('if(r[x]==3)need','if(r[x]==4)need'),
        ('if(kind<=2 && r[x]==3)cap[x]=2;',''),
        ('assert(popcount(high)==2 && r[axis[1]]==3 && r[n]==3);',
         'assert(popcount(high)==1 && r[axis[1]]==4 && r[n+(kind==1||kind==2?6:8)]==3);'),
        ('if(u[i]<(axis[i]<0 ? 4 : 5))','if(u[i]<6)'),
        ('int bound[9][9][9];', 'int bound[9][9][9];RaySet slots,horizontal,activeextra,pairslots;'),
    ]:
        assert before in s
        s=s.replace(before,after)
    i=s.index('        // In case C only')
    j=s.index('        logs.fill();', i)
    s=s[:i]+"""
        horizontal=adj[axis[1]];
        slots=(rbit(N)-1)&~(horizontal|high);
        pairslots=0;activeextra=0;
        for(auto b:bases)if((b&slots)&&(b&horizontal)){
            RaySet q=b&slots;assert(popcount(q)==2);
            pairslots|=q;
            int x=countr_zero(q),y=countr_zero(q&(q-1));
            if(r[x]+r[y]>4)return false;
            if(r[x]+r[y]==4)for(int z:{x,y})cap[z]=min<int>(cap[z],6-r[z]);
        }
        for(RaySet t=slots;t;t&=t-1){
            int x=countr_zero(t);
            if(!(pairslots&rbit(x)))cap[x]=min<int>(cap[x],6-r[x]);
            if(k[x]>cap[x])return false;
            if(added[x]&slots)continue;
            for(auto b:bases)if(b&rbit(x)){
                bool sep=false;
                for(RaySet m=adj[x]&slots&~added[x]&~b;m;m&=m-1)
                    if(r[countr_zero(m)]>=2)sep=true;
                if(!sep){activeextra|=rbit(x);break;}
            }
        }
""" + s[j:]
    s=replace_once(s,'    for(int x=0;x<N;x++)if(need[x]>h.m[x]){',"""
    for(RaySet t=activeextra;t;t&=t-1){
        int x=countr_zero(t);
        Row q;
        for(RaySet u=slots;u;u&=u-1){
            int e=idx[x][countr_zero(u)];if(e>=0)q.add(e);
        }
        rows.push_back(q);
    }
    for(int x=0;x<N;x++)if(need[x]>h.m[x]){""")

    s=replace_once(s,'        for(const auto& B:context){',"""
        int kActive[30];
        for(RaySet t=slots;t;t&=t-1){
            int x=countr_zero(t);
            int c=k[x]-max<int>(0,need[x]-m[x]);
            for(RaySet q=adj[x]&horizontal;q;q&=q-1){
                int y=countr_zero(q);c-=r[y]-!(added[x]&rbit(y));
            }
            kActive[x]=c;
            if(r[x]+c>5+!!(pairslots&rbit(x)))return false;
        }
        for(RaySet t=slots;t;t&=t-1){
            int x=countr_zero(t);
            for(RaySet q=added[x]&slots;q;q&=q-1)
                if(kActive[x]+kActive[countr_zero(q)]>8)return false;
        }
        for(const auto& B:context){""")
    return order_rows(s)


def build(work):
    h = (INTERIOR/'log_order.hpp').read_text()
    h = replace_once(h, 'static_assert(Limit<=14);', 'static_assert(Limit<=22);')
    h = replace_once(h, '0x55555555', '0x5555555555555555ULL')
    h = replace_once(h, '0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL')
    h = replace_once(h, 'MaxEdges=45', 'MaxEdges=80')
    (work/'log_order.hpp').write_text(h)
    (work/'mate.cpp').write_text(source())
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                    '-I', work, work/'mate.cpp', '-o', work/'mate'], check=True)



def run():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    with tempfile.TemporaryDirectory() as t:
        work=Path(t)
        build(work)
        for N,e in ((29,0),(30,0),(30,1)):
            data=instances(N,e)
            for tag,li in sorted(data.items()):
                print((N,e),tag,len(li),flush=True)
                output=subprocess.check_output([work/'mate'],input=''.join(li).encode('ascii'))
                if output:
                    print(output[:2000].decode('ascii'))
                    raise RuntimeError('Unresolved record')


if __name__=='__main__':
    run()
