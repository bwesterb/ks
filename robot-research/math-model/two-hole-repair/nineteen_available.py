"""107zy. Rebuild the nineteen-available-ray search and check its graph list."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

from weight23_low import source as base_solver

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'three-colours'))


def source(high):
    src = base_solver()
    changes = [
        ('r+mass[s]<=2*q+1', 'r+mass[s]<=2*q'),
        ('r+p+mass[s]<=2*q+1||r+q+mass[pick[i-1]]<=2*p+1',
         'r+p+mass[s]<=2*q||r+q+mass[pick[i-1]]<=2*p'),
        ('need[i]=2*w[i]+2', 'need[i]=2*w[i]+1'),
        ('n-1-i+2*r+2', 'n-1-i+max(5,18-n)'),
        ('    for(Mask u=1;u<=all;u++){\n        int v=first(u);\n'
         '        Mask b=u&(u-1);\n        mass[u]',
         '''    if(rem>2*(18-n))return;
    for(Mask u=1;u<=all;u++){
        int v=first(u);
        Mask b=u&(u-1);
        mass[u]'''),
        ('for(d=(rem+r-1)/r;d<=min(9,rem);d++)', 'for(d=18-n;d<=18-n;d++)'),
        ('weights(0,23-r);', 'weights(0,22-r);'),
        ('tau[v]=c/2;', 'tau[v]=c/2;if(tau[v]>2)return;'),
        ('assert(3<=n&&n<=15);', 'assert(11<=n&&n<=15);'),
        ('assert(2<=minr&&minr<=maxr&&maxr<=5);', 'assert(minr==2&&maxr==2);'),
        ('void verify(){', (HERE/'list_pairs.inc').read_text()+
         'long long approved=0;\nvoid verify(){'),
        ('    if(!Linear().reduce(g,N))return;',
         '    if(!lists(g))return;\n    ++approved;\n    if(!Linear().reduce(g,N))return;'),
        ('    cerr<<"inputs "<<count<<endl;',
         '    cerr<<"inputs "<<count<<" listed "<<approved<<endl;'),
        ('Mask all,low','int triangles;\nMask all,low'),
        ('void search(int i,Mask left,Mask must,int budget){',
         '''void search(int i,Mask left,Mask must,int budget,int have){
    if(have>6||have+budget-max(0,2*a-i)<4)return;'''),
        ('search(i+1,left^s,must&~s,budget-q);',
         'search(i+1,left^s,must&~s,budget-q,have+popcount(hood[s]&s)/2);'),
        ('search(0,free0,low,budget);', 'search(0,free0,low,budget,triangles+a);'),
        ('    if(!Linear().reduce(A,n))return;', '''    triangles=0;
    for(int i=0;i<n;i++)triangles+=tau[i];
    triangles/=3;
    if(triangles>6||!Linear().reduce(A,n))return;'''),
    ]
    if high:
        changes += [
            ('int slotsLeft=(d-1-i)*2-pairsLeft;', 'int slotsLeft=d-1-i;'),
            ('int minSize=max(2-int(paired),', 'int minSize=max(1,'),
            ('if(popcount(A[i])==2||need[i]>0)', 'if(popcount(A[i])==1||need[i]>0)'),
            ('if(sizeS[s]<2-p||', 'if(sizeS[s]<1||'),
            ('popcount(free0)<2*(d-a)','popcount(free0)<d'),
            ('n-1-i+max(5,18-n)','n-1-i+max(2*r+1,18-n)'),
            ('if(2*(d-min(d/2,r))>n)continue;','if(d>n)continue;'),
            ('assert(11<=n&&n<=15);','assert(9<=n&&n<=12);'),
            ('assert(minr==2&&maxr==2);','assert(minr==3&&maxr==4);'),
        ]
    for a,b in changes:
        assert src.count(a) == 1, a
        src = src.replace(a,b)
    return src


def petersen(A):
    nn = [[next(iter(u&v),-1) for v in A] for u in A]
    for a,b,c,d in permutations(range(len(A)),4):
        i = nn[a][b]
        if i < 0:
            continue
        j = nn[c][d]
        if j not in A[i]:
            continue
        k = nn[a][c]
        if k < 0:
            continue
        l = nn[b][d]
        if l not in A[k]:
            continue
        p = nn[a][d]
        if p < 0 or p in (b,c):
            continue
        q = nn[b][c]
        if q >= 0 and q not in A[p]:
            return True
        q = nn[b][p]
        if q >= 0 and q not in A[c]:
            return True
    return False


def examples():
    from nineteen import rows
    with (HERE/'nineteen_available.txt').open() as f:
        return dict(zip('OABCDEFG',rows(f),strict=True))


def same(first,second):
    from nineteen import isos
    w,A = first
    u,B = second
    return any(all(w[i] == u[j] for i,j in enumerate(p)) for p in isos(A,B))


def lists(w,A):
    from nineteen import triples
    T = triples(A)
    tau = Counter(i for t in T for i in t)
    free = Counter({i:v-tau[i] for i,v in enumerate(w)})
    assert min(free.values()) >= 0 and 4 <= len(T) <= 6
    edges = [(i,j) for i,j in combinations(range(len(A)),2)
             if i in A[j] and not A[i]&A[j] and free[i] and free[j]]
    for P in combinations(edges,13-2*len(T)):
        rem = free.copy()
        for edge in P:
            rem.subtract(edge)
        if min(rem.values()) >= 0:
            yield T,P,list(rem.elements())


def check(paths):
    from nineteen import rows
    sys.path.insert(0,str(HERE.parent/'matching-cuts'))
    from nine_sharp import build
    reps = examples()
    assert not any(same(a,b) for a,b in combinations(reps.values(),2))
    old = (tuple(1+int(i in {15,17,18}) for i in range(19)),
           [a & set(range(19)) for a in build()[:19]])
    assert same(reps['O'],old)
    counts = Counter()
    for path in paths:
        with path.open() as f:
            for w,A in rows(f):
                assert len(w) == 19 and sum(w) == 22
                if petersen(A):
                    counts['Petersen'] += 1
                    continue
                tag, = [name for name,r in reps.items() if same((w,A),r)]
                counts[tag] += 1
    print(sorted(counts.items()))
    assert counts == Counter(O=1,A=1,B=1,C=3,D=4,E=3,F=3,G=1,Petersen=44)
    for (name,(w,A)),number in zip(reps.items(),(8,5,3,5,5,5,2,1),strict=True):
        opts = list(lists(w,A))
        assert len(opts) == number
        assert Counter(w) == {1:16,2:3}
        assert any(all(w[i] == 2 for i in t) for t in opts[0][0]) == (name != 'O')
        if name != 'F':
            assert all((len(t),len(p),len(s)) == (5,3,1) for t,p,s in opts)
        print(name,len(opts))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--solver', type=Path)
    parser.add_argument('--high', action='store_true')
    parser.add_argument('--check', type=Path, nargs='+')
    args = parser.parse_args()
    if args.solver:
        args.solver.write_text(source(args.high))
    elif args.check:
        check(args.check)
    else:
        parser.error('specify --solver or --check')
