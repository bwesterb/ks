"""107zzc. Generate and attach the last large available graphs for two choices."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

from twenty_degree import HERE, modify, sized_solver
from nineteen_available import lists, petersen, same
from nineteen import rows


def solver(n):
    return modify(sized_solver(n,False),[
        ('bool add(int t,Mask X){','''bool add(int t,Mask X,Mask left,int budget){
    int slots=d-t-1, unassigned=max(0,2*a-t-1);
    int later=budget-unassigned/2;
    int withCurrent=later-(unassigned%2)*(1+int(budget>slots));
'''),
        ('        fam[t+1][h++]=v;\n        if(t<', '''        if(alpha[v.set&~left]+v.weight+later>7)return false;
        fam[t+1][h++]=v;
        if(t<'''),
        ('if(alpha[v.set]+v.weight>7)return false;',
         '''if(alpha[v.set]+v.weight>7)return false;
        if(alpha[v.set&~left]+v.weight+withCurrent>7)return false;'''),
        ('if(!add(i,s))return;', 'if(!add(i,s,left^s,budget-q))return;'),
    ])


def larger_signs():
    return modify((HERE.parent/'large-stars/real_path_signs.hpp').read_text(),[
        ('[25][25]','[31][31]'), ('uint64_t,5','uint64_t,8'),
        ('320','512'), ('for(int z=4','for(int z=7')])


def representatives(paths,h):
    hist = Counter()
    reps = []
    for path in paths:
        with path.open() as f:
            for w,A in rows(f):
                assert len(w) == h and sum(w) == 22 and max(w) == 2
                hist['intervals'] += 1
                if petersen(A):
                    hist['Petersen'] += 1
                    continue
                if any(same((w,A),r) for r in reps):
                    continue
                hist['representatives'] += 1
                hist['lists'] += len(list(lists(w,A)))
                reps.append((w,A))
    print(h,dict(hist),file=sys.stderr)
    return reps


def first_use(labels,preceding,seq=()):
    if len(seq) == 5:
        yield seq
        return
    for i in labels:
        if all(j in seq for j in preceding.get(i,())):
            yield from first_use(labels,preceding,seq+(i,))


def patterns(h):
    for a in range(1,4):
        for name in 'ABCD':
            if h == 21 and name != 'D':
                continue
            if name in 'AD' and a < 2:
                continue
            X = [(i,i+1) for i in range(0,2*a,2)]
            Y = [(i,i+1) for i in range(2*a,8,2)]
            labels = tuple(i for i in range(8) if i != 2*a or name != 'D')
            if name in 'CD':
                Y[0] = (0,2*a+1)
            p = set().union(*map(set,X)) | ({2*a} if name in 'BC' else set())
            q = set().union(*map(set,Y))
            assert p | q == set(labels)
            rules = {}
            # Order the exchangeable pairs, and the two ends of each such pair.
            for R in [X[int(name in 'CD'):],Y[int(name != 'A'):]]:
                for j,(u,v) in enumerate(R):
                    rules[v] = (u,)
                    if j:
                        rules[u] = (R[j-1][0],)
            mates = set().union(*map(set,X+Y))
            for seq in first_use(labels,rules):
                if mates | set(seq) == set(labels):
                    yield a,name,X,Y,p,q,seq


def bits(vertices):
    return sum(1<<j for j in vertices)


def stream(work):
    for h in (20,21):
        paths = [work/f'u{h}d{n}.out' for n in range(12,16)]
        reps = representatives(paths,h)
        for a,name,X,Y,p,q,order in patterns(h):
            print('P',h,a,'ABCD'.index(name),bits(p),bits(q),*map(bits,X+Y),*order)
        for idx,(w,A) in enumerate(reps):
            for j,(T,P,S) in enumerate(lists(w,A)):
                L = list(P)+[(s,) for s in S for _ in range(2)]
                assert len(L) == 5
                print('H',h,idx,j,len(T),*map(bits,A),*map(bits,L))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('work',type=Path)
    parser.add_argument('--build',action='store_true')
    args = parser.parse_args()
    w = args.work
    if args.build:
        for h in (20,21):
            (w/f'u{h}.cpp').write_text(solver(h))
        (w/'signs31.hpp').write_text(larger_signs())
    else:
        stream(w)
