"""Independent check of the starting forms for flat12 line 33.

Pass the output of rooted.py 33 --emit on standard input.
No import from the earlier programs is needed.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import sys

TRIPLES = ('012','013','023','123')
SIDES = ('01','23','02','13','03','12')
WORDS = TRIPLES + SIDES
PLANE = {w:(int(w[0]) ^ int(w[1]) if len(w) == 2 else 0) for w in WORDS}


def components():
    # c is the repeated interior octant, X if the shared ray is the common normal.
    for a,b in combinations_with_replacement(sorted(WORDS),2):
        if PLANE[a] and PLANE[a] == PLANE[b]:
            if a == b and PLANE[a] == 3:
                yield a,b,'X'
        else:
            for c in sorted(set(a) & set(b)):
                yield a,b,c


def plans():
    # The two outer bases have words 01 and 02. Choose three two-base
    # components and a final isolated basis. The last check is the octant repair.
    for ps in combinations_with_replacement(components(),3):
        t = ['01','02'] + [w for a,b,c in ps for w in (a,b)]
        for last in WORDS:
            ws = t + [last]
            if any(sum(PLANE[u] == i for u in ws) not in (1,2,3) for i in range(1,4)):
                continue
            if any(all(u in v for v in ws if PLANE[v] in (0,i))
                   for u in '0123' for i in range(1,4)):
                continue
            yield ps,last


def canonical(ps,last):
    table = str.maketrans('12','21')

    def tr(w):
        return ''.join(sorted(w.translate(table)))

    def pair(a,b,c):
        return (*sorted((tr(a),tr(b))),tr(c))

    return min((tuple(sorted(ps)),last),
               (tuple(sorted(pair(*t) for t in ps)),tr(last)))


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
    assert not any(bs[0] & u for u in ext)

    def word(b):
        return ''.join(sorted(col[i] for i in b if i < n))

    for u in ext:
        w = word(u)
        assert w in WORDS
        if w in SIDES:
            j, = [v for v in u if v >= n]
            assert tail[j-n] == (1 if w[0] == '0' else -1)*PLANE[w]

    (a,), (b,) = [[u for u in ext if u & g] for g in bs[1:3]]
    assert PLANE[word(a)] == 1 and PLANE[word(b)] == 2
    shift, = set(word(a)) & set(word(b))

    def tr(w):
        return ''.join(sorted(str(int(h) ^ int(shift)) for h in w))

    assert tr(word(a)) == '01' and tr(word(b)) == '02'
    pairs = []
    used = {a,b}
    for u,v in combinations(ext,2):
        if not u & v:
            continue
        assert u not in used and v not in used
        used.update((u,v))
        r, = u & v
        pairs.append((*sorted((tr(word(u)),tr(word(v)))),tr(col[r]) if r < n else 'X'))
    assert len(pairs) == 3
    last, = set(ext)-used
    return canonical(pairs,tr(word(last)))


if __name__ == '__main__':
    direct = {canonical(*q) for q in plans()}
    records = [read(l) for l in sys.stdin]
    assert len(set(records)) == len(records) == 42809
    assert direct == set(records)
    print('All',len(direct),'forms agree')
