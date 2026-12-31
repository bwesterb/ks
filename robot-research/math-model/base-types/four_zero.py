"""Sharp classification for the all-zero restriction on four independent rays."""
from itertools import combinations, permutations, product
from three_zero import adjacency,bits,extend,far


def failures(t,k,terms,budget=None):
    """Cover transversals by contact edges with no square."""
    g=adjacency(t)
    n=len(t)
    marked=sum(1<<x for x in terms)
    assert not any(marked&g[i] for i in terms)
    bybase=[tuple(i for i in range(n) if t[i]>>j&1 and not marked>>i&1)
            for j in range(k)]
    edges=[(i,j) for i in range(n) for j in range(i)
           if not marked>>i&1 and not marked>>j&1 and far(g,i,j,budget is not None)]
    rows=set()
    for trial in product(*bybase):
        used=sum(1<<i for i in set(trial))
        if not any(g[i]&used for i in trial):
            rows.add(sum(1<<e for e,(i,j) in enumerate(edges)
                         if used>>i&1 and used>>j&1))
    def visit(trials,available,depth):
        if not trials:
            yield g.copy()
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
            yield from visit([m for m in trials if not m>>e&1],keep,depth+1)
            g[x] ^= 1<<y
            g[y] ^= 1<<x
    yield from visit(sorted(rows),(1<<len(edges))-1,0)


def projected(t,g,T,k):
    n=len(t)
    marked=sum(1<<x for x in T)
    def extend(used,taken,free):
        if taken==(1<<k)-1:
            yield used&marked
            return
        z=(taken+1)&~taken
        for i in bits(free):
            if t[i]&z:
                yield from extend(used|1<<i,taken|t[i],free&~g[i]&~(1<<i))
    return set(extend(0,0,(1<<n)-1))


def code(g,T):
    # Iterate the multiset of neighbouring colours, retaining the old colour.
    n=len(g)
    colour=[int(i in T) for i in range(n)]
    while True:
        signs=[(c,tuple(sorted(colour[j] for j in bits(g[i]))))
               for i,c in enumerate(colour)]
        order=sorted(set(signs))
        new=[order.index(s) for s in signs]
        if new==colour:
            break
        colour=new
    cells=[[i for i in range(n) if colour[i]==j] for j in range(len(order))]
    def relabel(p):
        return tuple((i in T,sum(((g[i]>>j)&1)<<z for z,j in enumerate(p))) for i in p)
    return min(relabel(sum(parts,())) for parts in product(*(permutations(c) for c in cells)))


def check_graph(points):
    """Integer points or pairs (a,b) denoting a + b sqrt(5)."""
    def pair(s):
        return s if isinstance(s,tuple) else (s,0)
    def mul(x,y):
        a,b=pair(x)
        c,d=pair(y)
        return a*c+5*b*d,a*d+b*c
    n=len(points)
    g=[0]*n
    for i,j in combinations(range(n),2):
        u,v=points[i],points[j]
        assert any(mul(u[a],v[b])!=mul(u[b],v[a]) for a,b in combinations(range(3),2))
        if not any(map(sum,zip(*(mul(x,y) for x,y in zip(u,v))))):
            g[i]|=1<<j
            g[j]|=1<<i
    return g


def examples():
    # In B', the added contact removes 1010.
    yield 'A',(0,4,7,11),[
        (1,1,1),(-1,2,-1),(-1,0,1),(1,0,0),(0,2,-1),(0,-1,-2),
        (0,1,0),(2,0,-1),(1,0,2),(0,1,-1),(2,-1,-1),(0,0,1)]
    yield 'B',(1,3,6,9),[
        (0,0,1),(-2,1,0),(-1,-2,0),(1,0,1),(0,1,0),(-1,0,1),
        (1,-1,-2),(1,1,0),(1,-1,1),(-1,-4,0),(4,-1,0),(-2,1,2),(-1,-4,1)]
    yield "B'",(1,3,6,9),[
        (0,0,1),(1,3,0),(-3,1,0),(1,0,1),(0,1,0),(-1,0,1),
        (1,-1,-2),(1,1,0),(1,-1,1),(-3,2,0),(-2,-3,0),(1,3,-1),(-3,2,3)]
    yield 'C',(0,4,6,9),[
        (1,0,0),(0,1,1),(0,-1,1),(0,1,0),(-2,0,1),(1,0,2),
        (-2,-5,-1),(-2,1,-1),(1,0,-2),(-2,1,-5),(-2,1,1),(1,2,0),(0,0,1)]
    axes=[(1,0,0),(0,1,0),(0,0,1)]
    yield 'D',(4,6,9,11),axes+[
        (0,1,1),(-2,-1,1),(-1,1,-1),(1,0,1),(1,1,-1),(-1,2,1),
        (0,2,1),(0,1,-2),(0,-1,1),(1,0,-1)]
    yield 'E',(0,5,7,12),axes+[
        (1,0,1),(1,2,-1),(-1,1,1),(-2,1,0),(4,8,-5),(1,2,4),
        (0,1,2),(0,-2,1),(1,0,-1),(1,2,5)]
    yield "E'",(0,5,7,12),axes+[
        (1,0,1),(1,1,-1),(-1,2,1),(-1,1,0),(1,1,-2),(1,1,1),
        (0,1,1),(0,-1,1),(1,0,-1),(1,1,2)]
    yield 'F',(2,5,6,10),axes+[
        (1,0,1),(-1,-1,1),(1,-2,-1),(10,-3,-1),(0,1,-3),(1,3,1),
        (0,1,1),(0,-1,1),(1,0,-1),(-2,1,-1)]
    yield "F'",(2,5,6,10),axes+[
        (2,0,(0,1)),((0,-2),-3,4),((0,1),-6,-2),(25,(0,-3),(0,-1)),
        (0,1,-3),((0,2),15,5),(0,4,3),(0,-3,4),((0,1),0,-2),(-25,(0,6),(0,-8))]
    yield 'G',(2,5,10,11),axes+[
        (12,0,41),(-41,-15,12),(615,-1825,-180),(0,4,-5),(41,-15,-12),
        (-3,-5,-4),(0,4,5),(0,-5,4),(41,0,-12),(-3,5,-4)]


def larger():
    # Five listed bases with fourteen or fifteen covered rays.
    yield 'H',(0,5,8,11),[
        (0,0,1),(1,0,0),(0,1,0),(1,1,0),(-1,1,0),(2,1,-1),(0,1,1),
        (1,-1,1),(-2,-5,-1),(1,0,-2),(2,-1,1),(-4,2,-1),(1,1,-2),(-1,-3,-2)]
    yield 'I',(1,3,5,8),[
        (0,0,1),(0,1,0),(1,0,0),(5,3,0),(-3,5,0),(2,-1,-5),(1,2,0),
        (2,-1,1),(6,-5,5),(0,1,1),(-5,-3,3),(1,1,0),(-1,1,3),(3,-3,2)]
    yield 'J',(0,3,6,9),[
        (-4,-1,1),(0,1,1),(-1,2,-2),(1,-2,-1),(1,1,-1),(1,0,1),
        (-4,2,-5),(-2,1,2),(1,2,0),(-3,-9,-1),(4,-1,-3),(2,-1,3),
        (1,0,0),(0,1,0),(0,0,1)]


def exceptional():
    # The two abstract cases excluded by the projection signs.
    t=[9,17,1,18,34,2,36,4,4,8,8,16,32]
    for T,edges in [
        ((0,5,6,11),[(1,7),(4,9),(8,10),(2,12)]),
        ((0,5,7,12),[(2,6),(4,9),(8,10),(7,11)])]:
        g=adjacency(t)
        for i,j in edges:
            g[i]|=1<<j
            g[j]|=1<<i
        yield code(g,T)


def analyse(name,T,points):
    g=check_graph(points)
    n=len(g)
    assert all(not g[i]>>j&1 for i,j in combinations(T,2))
    triples=[s for s in combinations(range(n),3)
             if all(g[i]>>j&1 for i,j in combinations(s,2))]
    t=[sum(1<<j for j,s in enumerate(triples) if i in s) for i in range(n)]
    assert all(t)
    extra=[(i,j) for i,j in combinations(range(n),2) if g[i]>>j&1 and not t[i]&t[j]]
    options=projected(t,g,T,len(triples))
    missing=[f'{s:04b}' for s in range(16)
             if sum(1<<T[3-i] for i in bits(s)) not in options]
    assert '0000' in missing
    print(name,n,len(triples),len(extra),T,*missing)
    if n>=14:
        assert len(triples)==5 and len(options)==15
        assert len(extra)=={'H':6,'I':7,'J':8}[name]
    return code(g,T)


def classify():
    seen=set()
    prev=[[1,1,1]]
    for k in range(2,9):
        prev=extend(prev,k,13)
        if k<5:
            continue
        tests=hits=0
        for t in prev:
            n=len(t)
            for T in combinations(range(n),4):
                if any(t[i]&t[j] for i,j in combinations(T,2)):
                    continue
                tests+=1
                def fill(g,last=-1):
                    C=code(g,T)
                    if C not in seen:
                        seen.add(C)
                        assert k in (5,6)
                        # If a five-base list covers the union, the omitted
                        # sixth triangle must be genuinely needed.
                        if k==6:
                            for q in range(k):
                                reduced=[(m&((1<<q)-1))|((m>>(q+1))<<q) for m in t]
                                if all(reduced):
                                    assert 0 in projected(reduced,g,T,k-1)
                    # Add any further contacts, including those to terminals.
                    for j in range(n):
                        for i in range(j):
                            if n*j+i<=last or (i in T and j in T) or not far(g,i,j):
                                continue
                            g[i]|=1<<j
                            g[j]|=1<<i
                            fill(g,n*j+i)
                            g[i]^=1<<j
                            g[j]^=1<<i
                for g in failures(t,k,T):
                    hits+=1
                    fill(g)
        print(k,len(prev),tests,hits,len(seen))
    assert not prev
    return seen


def listed():
    t=[3,1,1,2,2,4,4,4,8,8,8,16,16,16]
    assert not list(failures(t,5,(0,5,8,11),5))
    assert not list(failures(t,5,(1,3,5,8),6))
    assert not list(failures(t,5,(1,5,8,11),6))
    assert not list(failures([1<<(i//3) for i in range(15)],5,(0,3,6,9),7))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    known={analyse(*data) for data in examples()}
    bad=set(exceptional())
    assert len(known)==10 and len(bad)==2 and not known&bad
    assert classify()==known|bad
    for data in larger():
        analyse(*data)
    listed()
