"""107zzd. Restore the prescribed choices at twelve bases."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from twenty_plus import HERE, bits, first_use, lists, representatives, modify


def patterns(h):
    total = 28-h
    labels = tuple(range(total))
    for k in range(5):
        # 0 disjoint. 1 common mate. 2 x mate, y extra.
        # 3 y mate, x extra. 4 common extra.
        X = [(0,1),(2,3)]
        Y = [(0,4)] if k == 1 else [(4,5)]
        start = 5 if k == 1 else 7 if k == 4 else 6
        for m in range(start,total+1):
            ex = set(range(start,m)) | ({4} if k == 3 else {6} if k == 4 else set())
            ey = set(range(m,total)) | ({0} if k == 2 else {6} if k == 4 else set())
            if not ey:
                continue
            p = {0,1,2,3} | ex
            q = set(Y[0]) | ey
            assert p | q == set(labels)
            rules = {}
            for R in [X[int(k in (1,2)):],Y[int(k in (1,3)):]]:
                for j,(u,v) in enumerate(R):
                    rules[v] = (u,)
                    if j:
                        rules[u] = (R[j-1][0],)
            for group in [range(start,m),range(m,total)]:
                for j in group[1:]:
                    rules[j] = (j-1,)
            occ = Counter(i for t in X+Y for i in t)
            for seq in first_use(labels,rules):
                w = occ + Counter(seq)
                if set(w) != set(labels) or max(w.values()) > 2:
                    continue
                if any(w[i] == 2 for i in ex):
                    continue
                if sum(w[i] for i in p) > 8 or sum(w[i] for i in q) > 7:
                    continue
                yield 2,k,X,Y,p,q,seq


def sources():
    s = (HERE/'attach_pair.cpp').read_text()
    a,b = s.index('bool wins('),s.index('void run(){')
    s = modify(s[:a]+s[b:],[
        ('four other','three other'),
        ('pair[4]','pair[3]'),
        ('patterns[22]','patterns[23]'),
        ('stats[22][4]','stats[23][5]'),
        ('13','12'),
        ('i<4;i','i<3;i'),
        ('h+8','28'),
        ('n=h+10;','n=30;'),
        ('h==20||h==21','h>=20&&h<=22'),
        ('h<=21','h<=22'),
        ('k<4;k','k<5;k'),
        ('robust=0,','robust=0,nodes=0,'),
        ('<<s.robust<<" "','<<s.robust<<" "<<s.nodes<<" "'),
    ])
    a,b = s.index('        if(!shape(p))'),s.index('            ++s.unresolved;')
    s = s[:a]+'''        if(!shape(p)||!mandatory())continue;
        ++s.graphs;
        if(search(s,{},0)){
'''+s[b:]
    first,rest = s.split('void run(){')
    common = first + (HERE/'limits_twelve.inc').read_text()
    return common, common+'void run(){'+rest


def print_patterns(h):
    for a,k,X,Y,p,q,order in patterns(h):
        print('P',h,a,k,bits(p),bits(q),*map(bits,X+Y),*order)


def stream(work):
    for h in (20,21):
        paths = [work/f'u{h}d{n}.out' for n in range(12,16)]
        reps = representatives(paths,h)
        print_patterns(h)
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
    if args.build:
        header,solver = sources()
        (args.work/'attach12.hpp').write_text(header)
        (args.work/'attach12.cpp').write_text(solver)
        print_patterns(22)
        print('H')
    else:
        stream(args.work)
