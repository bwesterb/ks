"""Complete the uncovered-terminal cases and glue the surviving sides."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import subprocess
import sys


def bits(m):
    while m:
        yield (m&-m).bit_length()-1
        m &= m-1


def selections(g,off):
    bases = [1<<i|1<<j|1<<k for i,v in enumerate(g)
             for j in bits(v & ((1<<i)-1)) for k in bits(v & g[j] & ((1<<j)-1))]

    def visit(a,d,t):
        while t<len(bases) and a&bases[t]:
            t += 1
        if t==len(bases):
            yield a
            return
        for i in bits(bases[t]&~d):
            yield from visit(a|1<<i,d|g[i],t+1)
    yield from visit(0,off,0)


def extensions(g,p,q):
    # The new mark is in no basis. Its neighbours must be at graph
    # distance at least three from one another. Keep a minimal hitting
    # set over and above the vertices of low degree.
    n = len(g)
    marks = (1<<p)|(1<<q)
    need = sum(1<<i for i,v in enumerate(g) if v.bit_count()<3)&~marks
    valid = list(selections(g,marks))
    assert valid
    seen = set()

    def hit(t):
        if t in seen:
            return
        seen.add(t)
        if t&marks or t&g[p]&g[q]:
            return
        for i in bits(t):
            if t&g[i] or any(g[j]&g[i] for j in bits(t&((1<<i)-1))):
                return
        for v in valid:
            if not t&v:
                for i in bits(v):
                    yield from hit(t|1<<i)
                return
        adj = [a|(((t>>i)&1)<<n) for i,a in enumerate(g)]+[t]
        yield (137,(n,p,q),adj)  # 000, 011, 111

    yield from hit(need)


def read(path):
    A,B,E = [],[],[]
    for s in path.read_text().splitlines():
        t,*data = s.split()
        i,j,k,c,*g = map(int,data)
        if t=='E':
            assert len(g)<=17
            E.append((g,i,j))
        elif t=='A':
            assert (c&23)==1 and (c&128)
            A.append((c,(i,j,k),g))
        else:
            assert t=='B' and (c&151)==22
            B.append((c,(i,j,k),g))
    print('Equality pairs',sorted(Counter(len(g) for g,i,j in E).items()))
    for t,rows in [('A',A),('B',B)]:
        print(t,sorted(Counter((len(g),(c&104).bit_count()) for c,u,g in rows).items()))
    extra = [x for g,i,j in E for x in extensions(g,i,j)]
    print('Uncovered',Counter(len(g) for c,u,g in extra))
    assert all(len(g)==18 for c,u,g in extra)
    return A+extra,B


def joins(first,second):
    c,u,g = first
    d,v,h = second
    if len(g)+len(h)>34:
        return
    for f in permutations(range(3)):
        def translate(a):
            return sum(((a>>j)&1)<<f[j] for j in range(3))
        if any((c>>i)&(d>>translate(i))&1 for i in range(8)):
            continue
        idx = {v[2-f[j]]:u[2-j] for j in range(3)}
        out = list(g)+[0]*(len(h)-3)
        for i in range(len(h)):
            if i not in idx:
                idx[i] = len(g)+len(idx)-3
        for i,a in enumerate(h):
            out[idx[i]] |= sum(1<<idx[j] for j in bits(a))
        if any((a&b).bit_count()>1 for i,a in enumerate(out) for b in out[:i]):
            continue
        yield out


def main(checker,path):
    A,B = read(path)
    rows = [(len(x[2]),len(y[2]),g) for x in A for y in B for g in joins(x,y)]
    print('Glued',Counter((i,j) for i,j,g in rows))
    data = ''.join(' '.join(map(str,g))+'\n' for i,j,g in rows)
    result = subprocess.check_output([checker,'--glued'],input=data,text=True).splitlines()
    print('Eliminated',Counter(result))
    assert len(result)==len(rows) and set(result)<={'P','I'}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]))
