"""Sharp cost of excluding 000 at three pairwise nonorthogonal real rays."""
from itertools import combinations, permutations, product


def bits(m):
    while m:
        yield (m & -m).bit_length()-1
        m &= m-1


def adjacency(t):
    return [sum(1<<j for j in range(len(t)) if i!=j and m&t[j])
            for i,m in enumerate(t)]


def key(t,k):
    # The complete multiset of nontrivial incidence masks suffices.
    # Each basis adds enough private rays to have three members in total.
    shared=[m for m in t if m.bit_count()>1]
    signatures=[tuple(sorted(m.bit_count() for m in t if m>>i&1))
                for i in range(k)]
    cells=[[i for i in range(k) if signatures[i]==s]
           for s in sorted(set(signatures))]
    if not shared:
        return ()
    def relabel(p):
        return tuple(sorted(sum(((m>>i)&1)<<j for j,i in enumerate(p))
                            for m in shared))
    return min(relabel(sum(parts,())) for parts in
               product(*(permutations(c) for c in cells)))


def far(g,i,j,allow_triangle=False):
    # Never close a square. Under the listed convention for extra
    # pairs it is legal to create a geometric triangle.
    return (not g[i]>>j&1 and (allow_triangle or not g[i]&g[j]) and
            not any(g[v]&g[j] for v in bits(g[i])))


def extend(prev,k,limit):
    found={}
    for t in prev:
        n=len(t)
        g=adjacency(t)
        for size in range(max(0,n+3-limit),4):
            for old in combinations(range(n),size):
                if not all(far(g,i,j) for i,j in combinations(old,2)):
                    continue
                q=1<<(k-1)
                u=[m|q if i in old else m for i,m in enumerate(t)]+[q]*(3-size)
                found.setdefault(key(u,k),u)
    return list(found.values())


def impossible(t,g,terms,k):
    # Locate the five bases of the projection obstruction in the note.
    bases=[tuple(i for i,m in enumerate(t) if m>>j&1) for j in range(k)]
    def pairs(x):
        return [(a,b) for F in bases if x in F for a,b in permutations(
                [z for z in F if z!=x])]
    for F in bases:
        for x,y in permutations(terms,2):
            if x in F or y in F:
                continue
            for v,p in pairs(x):
                if v not in F:
                    continue
                for w,q in pairs(y):
                    if w not in F or w==v:
                        continue
                    for a,aa in pairs(x):
                        if not g[aa]>>q&1:
                            continue
                        for b,bb in pairs(y):
                            if (g[bb]>>p&1 and g[a]>>b&1 and
                                len(set(F)|{x,y,p,q,a,aa,b,bb})==11):
                                return True
    return False


def check(t,k,budget=None,representatives=None):
    g=adjacency(t)
    n=len(t)
    all_vars=(1<<n)-1
    edges=[(i,j) for i in range(n) for j in range(i) if far(g,i,j,budget is not None)]
    hits=[[0]*n for _ in range(n)]
    for e,(i,j) in enumerate(edges):
        hits[i][j]=hits[j][i]=1<<e
    rows=[]
    def choose(i,used,free,marks):
        # The next uncovered basis needs an available slot.
        if i==(1<<k)-1:
            rows.append((used,marks))
            return
        z=(i+1)&~i
        for a in bits(free):
            if t[a]&z:
                more=sum(hits[a][b] for b in bits(used))
                choose(i|t[a],used|1<<a,free&~g[a]&~(1<<a),marks|more)
    choose(0,0,all_vars,0)
    count=[0,0,0]
    def visit(trials,available,depth):
        count[1]+=1
        if not trials:
            assert impossible(t,g,terms,k),(t,g,terms)
            count[2]+=1
            return
        if budget is not None and depth>=budget:
            return
        choices=min((m&available for m in trials),key=int.bit_count)
        for e in bits(choices):
            available ^= 1<<e
            x,y=edges[e]
            g[x] |= 1<<y
            g[y] |= 1<<x
            keep=sum(1<<j for j in bits(available) if far(g,*edges[j],budget is not None))
            visit([m for m in trials if not m>>e&1],keep,depth+1)
            g[x] ^= 1<<y
            g[y] ^= 1<<x
    for terms in (representatives or combinations(range(n),3)):
        a,b,c=terms
        if t[a]&t[b] or t[b]&t[c] or t[c]&t[a]:
            continue
        if (t[a]|t[b]|t[c])==(1<<k)-1:
            continue  # 056bs. Excluded by the two-star theorem.
        marked=sum(1<<x for x in terms)
        count[0]+=1
        visit([m for u,m in rows if not u&marked],(1<<len(edges))-1,0)
    return count


def lower():
    prev=[[1,1,1]]
    for k in range(2,9):
        prev=extend(prev,k,13)
        if k<5:
            continue
        sums=[0,0,0]
        for t in prev:
            sums=[a+b for a,b in zip(sums,check(t,k))]
        print(k,len(prev),*sums)
    assert not prev
    # Five bases on fourteen covered rays have a single repeated ray.
    t=[3,1,1,2,2,4,4,4,8,8,8,16,16,16]
    reps=[(0,5,8),(1,3,5),(1,5,8),(5,8,11)]
    print('14 rays, repeated mark, up to 7 extras',*check(t,5,7,reps[:1]))
    print('14 rays, other repeat, up to 9 extras',*check(t,5,9,reps[1:]))
    t=[1<<(i//3) for i in range(15)]
    print('15 rays, 5 bases, up to 8 extras',*check(t,5,8,[(0,3,6)]))


def example():
    g=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(-1,1,0),
       (0,1,3),(-3,3,-1),(-10,-9,3),
       (1,0,3),(3,3,-1),(-9,10,3),
       (0,1,-1),(-2,-3,-3),(-3,1,1)]
    pairs=set()
    for i,j in combinations(range(14),2):
        a,b=g[i],g[j]
        assert any(a[x]*b[y]!=a[y]*b[x] for x,y in combinations(range(3),2))
        if not sum(x*y for x,y in zip(a,b)):
            pairs.add((i,j))
    triples=[t for t in combinations(range(14),3)
             if all(e in pairs for e in combinations(t,2))]
    assert triples==[(0,1,2),(2,3,4),(5,6,7),(8,9,10),(11,12,13)]
    extras=sorted(pairs-{e for t in triples for e in combinations(t,2)})
    assert extras==[(0,5),(0,11),(1,8),(3,6),(4,9),(5,9),(6,12),(8,13)]
    check_type(g,pairs,triples,(2,7,10))


def check_type(g,pairs,triples,marks):
    types=set()
    for a in product((0,1),repeat=len(g)):
        if all(a[i]+a[j]<=1 for i,j in pairs) and all(
                sum(a[i] for i in t)==1 for t in triples):
            types.add(''.join(str(a[i]) for i in marks))
    assert types=={f'{i:03b}' for i in range(1,8)}
    print('rays',len(g),'type',*sorted(types))


def disjoint():
    # Coordinates are A+B*t, with t^2 = 1-t.
    def mul(x,y):
        a,b=x
        c,d=y
        return a*c+b*d,a*d+b*c-b*d

    def turn(v):
        return [v[-1],*v[:-1]]

    g=[]
    for v in [(0,1,1),(1,-1,1),(2,1,-1),(1,0,0),((0,1),(-1,1),1)]:
        w=[(x,0) if isinstance(x,int) else x for x in v]
        g.extend([w,turn(w),turn(turn(w))])
    pairs=set()
    for i,j in combinations(range(15),2):
        a,b=g[i],g[j]
        assert any(mul(a[x],b[y])!=mul(a[y],b[x]) for x,y in combinations(range(3),2))
        if not any(map(sum,zip(*(mul(x,y) for x,y in zip(a,b))))):
            pairs.add((i,j))
    triples=[t for t in combinations(range(15),3)
             if all(e in pairs for e in combinations(t,2))]
    assert triples==[(0,3,6),(1,4,7),(2,5,8),(9,10,11),(12,13,14)]
    extras=sorted(pairs-{e for t in triples for e in combinations(t,2)})
    assert extras==[(0,4),(0,9),(1,5),(1,10),(2,3),(2,11),(3,13),(4,14),(5,12)]
    check_type(g,pairs,triples,(6,7,8))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    example()
    disjoint()
    lower()
