"""Three marked rays in 069b. Python 3.10+ and a C++20 compiler."""
from collections import defaultdict, Counter
from itertools import chain, combinations, combinations_with_replacement, product
from pathlib import Path
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LIMIT = {129:17,189:12,253:9,157:12,181:12,137:15,185:13,141:14,
         177:14,161:15,173:13,249:10,237:10,169:14,193:15}


def attachments(triple):
    """Can we set exactly one of the central three bits?"""
    return any(all(mask >> (pair + (i == a)) & 1 for i,mask in enumerate(triple))
               for pair in (0,2,4,6) for a in range(3))


def read(output):
    low, counts = {}, {}
    graphs = defaultdict(set)
    for line in output.splitlines():
        code,*row = line.split()
        if code == 'low':
            t,n = map(int,row)
            low[t] = n
        elif code == 'core':
            n,count = map(int,row)
            counts[n] = count
        else:
            assert code == 'case'
            n,t,s,i,j,k,*g = map(int,row)
            assert len(g) == n
            for a,b,h in ((j,k,t),(k,j,s)):
                order = [i,a,b]+[v for v in range(n) if v not in (i,j,k)]
                perm = tuple(sum(((g[x]>>y)&1)<<i for i,y in enumerate(order)) for x in order)
                assert all(not e&7 for e in perm[:3])
                graphs[h].add(perm)
    assert [counts[i] for i in range(3,18)] == [
        1,0,1,2,2,4,11,26,69,263,1279,7176,54227,488458,5231704]
    assert set(low) == set(range(129,254,4))
    print(sum(counts.values()), 'covered cores')
    print('Minimum sizes by mask starting with 129 in steps of four')
    print(*(low[i] for i in sorted(low)))
    return low, graphs


def assemble(gs):
    new = [6,5,3,0,0]
    for i,g in enumerate(gs):
        mapping = [i,3,4]+list(range(len(new),len(new)+len(g)-3))
        new.extend([0]*(len(g)-3))
        for j,a in enumerate(mapping):
            new[a] |= sum(1<<c for l,c in enumerate(mapping) if g[j]>>l&1)
    return tuple(new)


def endpoint(g):
    """Return whether the projection identities of section 4 are witnessed."""
    def neighbours(i,j):
        return [v for v in range(len(g)) if g[i]&g[j]&(1<<v)]
    for i,j in product(neighbours(0,1),neighbours(0,2)):
        if len(g)==10 and g[i]>>j&1:
            return True
        if len(g)==7 and any(g[a]>>b&1 for a,b in
                             product(neighbours(i,1),neighbours(j,2))):
            return True
    return False


def check(output):
    low, graphs = read(output)
    triples = {}
    needed = defaultdict(int)
    for t in combinations_with_replacement(sorted(low),3):
        if attachments(t):
            continue
        n = sum(low[h] for h in t)-4
        if n>31:
            continue
        assert n>=29
        triples[t] = n
        for h in t:
            upper = low[h]+31-n
            if upper>17:
                assert t==(129,189,253) and h==129 and upper==18
                assert (low[189],low[253])==(10,7)
                upper=17
            if upper>15:
                assert h==129
            needed[h]=max(needed[h],upper)
    assert dict(needed)==LIMIT
    print('Types and least total ray counts',triples)
    for t in LIMIT:
        assert min(map(len,graphs[t]))==low[t]
    for t in (189,253):
        assert all(endpoint(g) for g in graphs[t] if len(g)==low[t])

    seen = set()
    counts = Counter()
    for t in triples:
        for gs in product(*(graphs[h] for h in t)):
            if sum(map(len,gs))>35:
                continue
            g = assemble(gs)
            if g in seen:
                continue
            seen.add(g)
            if any((e&d).bit_count()>1 for e,d in combinations(g,2)):
                continue
            counts[len(g)] += 1
            yield ' '.join(map(str,(len(g),*g)))+'\n'
    print(len(seen),'assembled, after excluding four-cycles',dict(counts))


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    with tempfile.TemporaryDirectory() as d:
        compiler = [os.environ.get('CXX','c++'),'-O3','-std=c++20']
        test, generate = Path(d)/'test', Path(d)/'generate'
        subprocess.run([*compiler,HERE/'branches.cpp','-o',test],check=True)
        args = [test,*map(str,chain.from_iterable(LIMIT.items()))]
        if len(sys.argv)==2:
            with open(sys.argv[1]) as f:
                out = subprocess.check_output(args,stdin=f,text=True)
        else:
            src = HERE.parent/'connectivity'/'low_degree_mates.cpp'
            subprocess.run([*compiler,src,'-o',generate],check=True)
            with subprocess.Popen([generate,'--list','17'],stdout=subprocess.PIPE) as p:
                out = subprocess.check_output(args,stdin=p.stdout,text=True)
                assert p.wait()==0
        data = ''.join(check(out))
        n = int(subprocess.check_output([test,'--check'],input=data,text=True))
        assert n==data.count('\n') and n>0
        print(n,'refuted by intervals')


if __name__ == '__main__':
    main()
