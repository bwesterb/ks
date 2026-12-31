"""Independent check for flat12 line 41. Read rooted.py 41 --emit."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from functools import cache
import sys

WORDS = ('012','013','023','123','01','23','02','13','03','12')
PLANE = {w:(int(w[0]) ^ int(w[1]) if len(w) == 2 else 0) for w in WORDS}


def paths():
    # Middle word and two unordered (leaf word, shared position) pairs.
    for m in WORDS:
        edges = []
        for u in WORDS:
            if PLANE[m] and PLANE[m] == PLANE[u]:
                if u == m and PLANE[m] in (2,3):
                    edges.append((u,'X'))
            else:
                edges.extend((u,c) for c in sorted(set(m)&set(u)))
        for (u,c),(v,d) in combinations(sorted(edges),2):
            if c != d:
                yield m,(u,c),(v,d)


@cache
def shift(w,k):
    return 'X' if w == 'X' else ''.join(sorted(str(int(j)^k) for j in w))


@cache
def code(p,k):
    w,(v,i),(u,j) = p
    def leaf(w,h):
        return 5*WORDS.index(shift(w,k))+'0123X'.index(shift(h,k))
    a,b = sorted((leaf(v,i),leaf(u,j)))
    return (50*WORDS.index(shift(w,k))+a)*50+b


def canonical(a,b,u,v,k=0):
    # The marked side is 01 after translation by k. Residual translation by 1.
    def encode(i):
        c,d = sorted((code(a,i),code(b,i)))
        s,t = sorted((WORDS.index(shift(u,i)),WORDS.index(shift(v,i))))
        return ((25000*c+d)*10+s)*10+t
    return min(encode(k),encode(k^1))


def plans():
    def signature(ws):
        s = tuple(sum(PLANE[w] == i for w in ws) for i in range(1,4))
        hit = 0
        for w in ws:
            for i in range(1,4):
                if PLANE[w] in (0,i):
                    for j in '0123':
                        if j not in w:
                            hit |= 1 << (4*i-4+int(j))
        return s,hit
    # Group isolated words by the numbers of sides they introduce.
    iso = [(u,v,*signature([u,v])) for u,v in combinations_with_replacement(WORDS,2)]
    @cache
    def tails(t,repair,two):
        return [(u,v) for u,v,r,h in iso if h | repair == 4095
                and all(1<=x+y<=3 for x,y in zip(r,t))
                and (not two or t[1]+r[1]==2)]
    for a,b in combinations_with_replacement(paths(),2):
        ws = ['01']
        two = False
        for w,(u,i),(v,j) in (a,b):
            ws += [w,u,v]
            if PLANE[w] == 2 and 'X' in (i,j):
                two = True
        for u,v in tails(*signature(ws),two):
            yield canonical(a,b,u,v)


def read(line):
    data = line.split()
    assert data[:2] == ['29','14']
    n,x = map(int,data[2:4])
    col = data[4]
    assert len(col) == n and x == 26 and len(data) == 5+29-n+36
    tail = list(map(int,data[5:-36]))
    assert tail[-3:] == [1,2,3] and tail[:4] == [-1,1,-2,2]
    slots = list(map(int,data[-36:]))
    bs = [frozenset(slots[j:j+3]) for j in range(0,36,3)]
    assert all(len(b)==3 for b in bs)
    assert bs[0] == {26,27,28} and bs[1] == {26,n,n+1} and bs[2] == {27,n+2,n+3}
    mult = Counter(slots)
    assert set(mult) == set(range(29)) and Counter(mult.values()) == {1:22,2:7}
    ext = bs[3:]
    assert not any(bs[0] & u or bs[2] & u for u in ext)

    def word(b):
        return ''.join(sorted(col[i] for i in b if i < n))

    for u in ext:
        w = word(u)
        assert w in WORDS
        if PLANE[w]:
            j, = [v for v in u if v >= n]
            assert tail[j-n] == (1 if w[0] == '0' else -1)*PLANE[w]
    a, = [u for u in ext if u & bs[1]]
    assert PLANE[word(a)] == 1
    k = int(word(a)[0])
    assert shift(word(a),k)=='01'
    found = []
    used = {a}
    for v in ext:
        near = [u for u in ext if u != v and u & v]
        if len(near)<2:
            continue
        assert len(near)==2 and not used.intersection(near) and v not in used
        used.update(near)
        used.add(v)
        def leaf(u):
            i, = v & u
            return word(u), (col[i] if i<n else 'X')
        found.append((word(v),leaf(near[0]),leaf(near[1])))
    b,c = found
    u,v = set(ext)-used
    return canonical(b,c,word(u),word(v),k)


if __name__ == '__main__':
    direct = set(plans())
    assert len(direct) == 575070, len(direct)
    print('From two paths',len(direct),flush=True)
    for line in sys.stdin:
        direct.remove(read(line))
    assert not direct
    print('All forms agree')
