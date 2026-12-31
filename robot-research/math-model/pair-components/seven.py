"""Regenerate the two small graph families for 059. No graph library needed."""
from collections import Counter
from itertools import combinations, permutations
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'small-cuts'))
from signs import contradicted


def build(src, target, *flags):
    subprocess.run([os.environ.get('CXX','c++'),'-std=c++20','-O3',*flags,
                    str(src),'-o',str(target)],check=True)


def decode(s):
    n=ord(s[0])-63
    assert n==14
    bits=''.join(f'{ord(c)-63:06b}' for c in s[1:])
    g=[set() for _ in range(n)]
    for b,(j,i) in zip(bits,combinations_reverse(n)):
        if b=='1':
            g[i].add(j)
            g[j].add(i)
    assert min(map(len,g))>=2
    return g


def combinations_reverse(n):
    for j in range(n):
        for i in range(j):
            yield j,i


def independent(g, available, k):
    if not k:
        return True
    if len(available)<k:
        return False
    x=min(available)
    rest=available-{x}
    return independent(g,rest-g[x],k-1) or independent(g,rest,k)


def components(work, save=None):
    # The generator adds a vertex of minimum degree. In addition
    # to the square test exclude a triangle through the new vertex.
    text=(ROOT/'interior'/'generate.cpp').read_text()
    for a,b in [('s&common[i]', 's&(common[i]|g[i])'),
                ('if(s && (Limit', 'if(d>=2 && (Limit')]:
        assert text.count(a)==1
        text=text.replace(a,b)
    src=work/'g.cpp'
    src.write_text(text)
    build(src,work/'gen','-DKS_INTERIORS=14')
    rows=subprocess.check_output([work/'gen'],text=True).splitlines()
    assert len(rows)==34998
    for s in rows:
        g=decode(s)
        if not independent(g,set(range(14)),6):
            if save is not None:
                save.append(s)
            yield g


def matchings(g, remaining):
    if not remaining:
        yield ()
        return
    x=min(remaining)
    for y in g[x]&remaining:
        for rest in matchings(g,remaining-{x,y}):
            yield ((x,y),)+rest


def hits(g, pairs):
    if not pairs:
        return True
    return any(hits(g,[set(pair)-g[x] for pair in pairs[1:]]) for x in pairs[0])


def canonical(allowed, contacts):
    n=len(allowed)

    def image(a,p):
        return tuple(sum(1<<j for j,y in enumerate(p) if a[x]>>y&1) for x in p)

    score=list(zip(map(int.bit_count,allowed),map(int.bit_count,contacts)))
    target=sorted(score)
    return min((image(allowed,p),image(contacts,p)) for p in permutations(range(n))
               if list(map(score.__getitem__,p))==target)


def quotients(g,m):
    ij=list(combinations(range(7),2))
    allowed={t for t in ij if not hits(g,[p for k,p in enumerate(m) if k not in t])}
    contacts={(i,j) for i,j in ij if any(x in g[y] for x in m[i] for y in m[j])}
    repeated=[(i,j) for i,j in allowed-contacts if
              all(not(g[x]&g[y]) for x in m[i] for y in m[j])]
    for k in range(len(repeated)+1):
        for merge in combinations(repeated,k):
            if len({x for t in merge for x in t})!=2*k:
                continue
            groups=[{i} for i in range(7)]
            for i,j in merge:
                groups[i].add(j)
                groups[j].clear()
            groups=list(filter(None,groups))
            n=len(groups)
            a,c=[0]*n,[0]*n
            for i,j in combinations(range(n),2):
                cross={tuple(sorted((x,y))) for x in groups[i] for y in groups[j]}
                if len(cross)==1 and cross<=allowed:
                    a[i]|=1<<j
                    a[j]|=1<<i
                if cross&contacts:
                    c[i]|=1<<j
                    c[j]|=1<<i
            yield canonical(a,c)


def patterns(work, save=None):
    counts=[]
    result=set()
    for g in components(work, save):
        ms=list(matchings(g,set(range(14))))
        counts.append(len(ms))
        for m in ms:
            result.update(quotients(g,m))
    assert sorted(counts)==[14,15,16]
    assert Counter(len(a) for a,c in result)=={5:1,6:3,7:11}
    costs=Counter()
    for a,c in sorted(result):
        logical=[q&~p for p,q in zip(a,c)]
        deg=list(map(int.bit_count,logical))
        assert min(deg)>=2
        costs[len(a),sum(deg)//2]+=1
        yield ' '.join(map(str,(len(a),*a,*c)))
    print('Matching counts',counts,'patterns by size and required edges',sorted(costs.items()))


def main():
    if not __debug__:
        raise SystemExit('Use Python with assertions enabled')
    with tempfile.TemporaryDirectory() as t:
        temp=Path(t)
        forms='\n'.join(patterns(temp))+'\n*\n'
        build(HERE/'terminals.cpp',temp/'test')
        build(ROOT/'connectivity'/'low_degree_mates.cpp',temp/'covered')
        with (temp/'input').open('wb') as f:
            f.write(forms.encode())
            f.flush()
            subprocess.run([temp/'covered','--list','16'],stdout=f,check=True)
        with (temp/'input').open('rb') as f:
            rows=subprocess.check_output([temp/'test'],stdin=f,text=True).splitlines()
        assert rows.pop()=='count 551519'
        graphs=[list(map(int,s.split())) for s in rows]
        assert Counter(map(len,graphs))=={13:1,14:10,15:22,16:51}
        assert all(map(contradicted,graphs))
        print(len(graphs),'residual graphs, all refuted by signs')


if __name__=='__main__':
    main()
