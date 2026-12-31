"""Final unbounded integer checks and slot classes from the four ten.cpp runs."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import sys
from orders import constraints, opposite, primitive, project, quotient, signs


def check_graphs():
    """Check all missing graphs on nine vertices with six edges and Delta <= 2."""
    V = range(9)
    total = 0
    exceptional = []
    for c in range(3):
        for cycles in combinations_with_replacement(range(3,7),c):
            for paths in combinations_with_replacement(range(1,8),3):
                if sum(cycles+paths)!=9:
                    continue
                total += 1
                E = set()
                a = 0
                for i,k in enumerate(cycles+paths):
                    E.update((a+j,a+j+1) for j in range(k-1))
                    if i<c:
                        E.add((a,a+k-1))
                    a += k
                assert len(E)==6
                for i,j in combinations(V,2):
                    if (i,j) in E:
                        continue
                    left = [e for e in E if i not in e and j not in e]
                    if len(left)==2 and len(set(sum(left,())))==4:
                        break
                else:
                    exceptional.append((cycles,paths))
    assert total==15
    assert exceptional==[((),(3,3,3)), ((3,),(2,2,2)), ((4,),(1,1,3))]


def possible(s,M):
    """Repeat the log tests without coefficient bounds, in another variable order."""
    d,E,L = constraints(s,M)
    assert d==174
    contacts = []
    a = 0
    for i,j in combinations(range(9),2):
        if s[9*i+j]=='.':
            a += 9
        else:
            contacts.extend(range(a,a+4))
            a += 4
    assert a==d
    for reverse in (True,False):
        while True:
            Q = quotient(d,E,reverse)
            if Q is None or any(not row or max(row)<=0 for row in Q):
                return False
            ref = {}
            added = False
            for i,h in enumerate(contacts):
                j = ref.setdefault(tuple(Q[h]),i)
                x,y = contacts[i^1],contacts[j^1]
                if Q[x]!=Q[y]:
                    row = [0]*d
                    row[x],row[y] = 1,-1
                    E.add(tuple(row))
                    added = True
            if not added:
                break
        forced = set()
        for row in L:
            v = project(row,Q)
            if max(v)<=0:
                return False
            r = primitive(v)
            if opposite(r) in forced:
                return False
            forced.add(r)
    return True


def canonical(s,M):
    """Canonical code under base and independent slot permutations."""
    assert len(s)==81
    V = range(9)
    parts = [tuple(sorted(s[9*i:9*i+9].count(a) for a in '012')) for i in V]
    for _ in range(3):
        sig = []
        for i in V:
            groups = [tuple(sorted(parts[j] for j in V if s[9*i+j]==a))
                      for a in '012.']
            sig.append((parts[i],tuple(sorted(groups[:3])),groups[3]))
        values = sorted(set(sig))
        parts = [values.index(t) for t in sig]

    # Construct the signed Gram matrix.
    A = [[0]*27 for _ in range(27)]
    for (i,j),k in zip(combinations(V,2),M):
        for u,v in product(range(3),repeat=2):
            A[3*i+u][3*j+v] = A[3*j+v][3*i+u] = signs(k)[u][v]

    def apply(p):
        z = ''
        slots = []
        for i in p:
            seen = {'.':'.','-':'-'}
            for j in p:
                z += seen.setdefault(s[9*i+j],str(len(seen)-2))
            assert len(seen)>=4
            for w in '012':
                seen.setdefault(w,str(len(seen)-2))
            slots.extend(3*i+int(w) for w in sorted('012',key=seen.get))
        # Orient along a deterministic spanning tree of nonzero entries.
        orient = {0:1}
        for u in range(27):
            if u not in orient:
                continue
            for v in range(27):
                t = A[slots[u]][slots[v]]
                if t:
                    orient.setdefault(v,t*orient[u])
        assert len(orient)==27
        code = tuple(orient[i]*orient[j]*A[slots[i]][slots[j]]
                     for i,j in combinations(range(27),2))
        return z,code

    assert len(set(parts))==9
    return apply(sorted(V,key=parts.__getitem__))


def run():
    check_graphs()
    count = 0
    classes = Counter()
    reps = {}
    for line in sys.stdin:
        s,*digits = line.split()
        count += 1
        M = tuple(map(int,digits))
        if possible(s,M):
            h = canonical(s,M)
            classes[h] += 1
            reps.setdefault(h,line.strip())
    assert (count,sum(classes.values()),len(classes))==(76,73,9)
    assert len({k[0] for k in classes})==9
    for code in sorted(classes):
        print(code[0],reps[code])
    print('Class counts',[classes[k] for k in sorted(classes)],file=sys.stderr)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    run()
