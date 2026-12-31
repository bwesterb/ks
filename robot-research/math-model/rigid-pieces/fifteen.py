"""Verify the second pass at size 15, with Python 3.10+ and SymPy.

Input from components.cpp, output for covered_contacts.cpp.  See 072l.
The graph6 alphabet contains '|', so the separator includes spaces.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from sys import stdin, stderr
from fourteen import rows, positive, POLY, z, x, y, starts, equations, local


def conics(g, marks, pairs):
    mate = {i:j for h in pairs for i in h for j in h-{i}}
    wings = [(i,u,v) for i in set(range(15))-marks
             for u in g[i]&marks for v in g[i]&g[u]&marks]
    for i,u,v in wings:
        for w in g[i]&marks-{u,v}:
            if u in mate and w in mate and mate[w] in g[mate[u]]:
                assert len({i,u,v,w,mate[u],mate[w]}) == 6
                return "cubic"
    for i,u,v in wings:
        if u not in mate or v not in mate:
            continue
        for j,p,q in wings:
            if mate[u] in g[j] and mate[v] in g[j]:
                if len({i,u,v,j,p,q,mate[u],mate[v]}) == 8:
                    return "quartic"


def close(g, marks, initial):
    # The marks in the initial connected part have degree one.
    d = {i:1 for i in initial}
    while True:
        before = d.copy()
        for i in range(len(g)):
            terms = [d[j] for j in g[i] if j in d] + [0]*(i in marks)
            if len(terms) >= 2:
                d[i] = min(d.get(i,10**6), sum(sorted(terms)[:2]))
        if before == d:
            return set(d), max((d[i]+d[j] for i in d for j in g[i]&d.keys()),default=1)


def masks_of_partial(g, marks, pairs, bad, a):
    """Keep distinct outside names unless the matching requires equality."""
    groups = pairs + [{i} for i in sorted(marks-set().union(*pairs))]
    contact = {i:15+j for j,c in enumerate(groups) for i in c}
    h = [set() for _ in range(15+len(groups))]
    for i in a:
        h[i] = g[i]&a
        if i in marks:
            j = contact[i]
            h[i].add(j)
            h[j].add(i)
    triples = [{i,j,k} for i,j,k in combinations(sorted(a),3)
               if j in g[i] and k in g[i]&g[j]]
    inside = [p for p in pairs if p<=a]
    if set().union(*triples,*inside) != a:
        return None
    valid = []
    for mask in bad:
        required = triples + [p for p in inside if not p&mask]

        def fill(yes,no):
            for t in required:
                if not t&yes:
                    for i in t-no:
                        fill(yes|{i},no|h[i])
                    return
            valid.append(yes|{contact[i] for i in mask})

        fill(set(),mask)
    return h,valid,contact


def feasible(h, ones):
    # A homomorphism to a labelled real ray system with these bits must
    # preserve each edge, each triangle and one diagonal of each square.
    for i,nbrs in enumerate(h):
        if i in nbrs or (i in ones and nbrs&ones):
            return False
        for j in nbrs:
            if i not in ones and j not in ones and h[j]&nbrs-ones:
                return False
    for i,j in combinations(range(len(h)),2):
        common = h[i]&h[j]
        if len(common) < 2:
            continue
        for u,v in [(i,j),sorted(common)[:2]]:
            if (u in ones) != (v in ones):
                continue
            new = [s.copy() for s in h]
            new[u] |= new[v]
            for w in new[v]:
                new[w].discard(v)
                new[w].add(u)
            new[v] = set()
            if feasible(new,ones):
                return True
        return False
    return True


def sweep(g,marks,pairs,bad):
    todo = marks.copy()
    while todo:
        s = {min(todo)}
        while (t := s | {i for i in todo if g[i]&s}) != s:
            s = t
        todo -= s
        a,degree = close(g,marks,s)
        assert len(a)<15
        if len(a)!=12 or degree>6:
            continue
        if any(p&a and not p<=a for p in pairs):
            continue
        data = masks_of_partial(g,marks,pairs,bad,a)
        if data is None:
            continue
        h,valid,contact = data
        for i in sorted(s):
            for j in sorted(set(contact.values())-{contact[i]}):
                f = [x.copy() for x in h]
                f[i].add(j)
                f[j].add(i)
                if not any(feasible(f,q) for q in valid):
                    return degree


def special(code,g,pairs):
    # Exact identities at two specified generating paths. See 072l.
    if code == "N?AA@AOw@DI_E_JBOwO":
        path = (0,5,8,11)
        expected = [x*y-x, -x**2*y**2-x*y+y**2]
        assert {1,9} in pairs and {3,8} in pairs and g[1]&g[3]
    elif code == "N?AACH_K?oDCCcsIPOo":
        path = (0,13,5,14,1)
        expected = [-y*(2*y*z*z+1)]
        assert 14 not in g[5]
    else:
        return False
    steps = next(t for k,t in starts(g,len(path)-2) if k==path)
    data = POLY.zero,POLY.one,z,x,y
    assert all(p in list(equations(path,steps,data)) for p in expected)
    return True


def groups(g,marks,pairs):
    """All possible coincidences among the contacts, including pairs."""
    items = pairs + [{i} for i in sorted(marks-set().union(*pairs))]

    def visit(done,rest):
        if not rest:
            yield done
            return
        c = rest[0]
        yield from visit(done+[c],rest[1:])
        for k,b in enumerate(done):
            if any(j in g[i] or g[i]&g[j] for i in c for j in b):
                continue
            yield from visit(done[:k]+[c|b]+done[k+1:],rest[1:])

    yield from visit([],items)


def mask(indices):
    return sum(1<<j for j in indices)


def partitions(groups,pairs,bad):
    k = len(groups)
    allbits = (1<<k)-1
    patterns = {mask(i for i,c in enumerate(groups) if m&c)
                for m in bad if all(c<=m or not c&m for c in groups)}
    # Two contacts can be zero simultaneously.
    for i,j in combinations(range(k),2):
        if all(z&((1<<i)|(1<<j)) for z in patterns):
            return
    a = sum(any(p<=c for p in pairs) for c in groups)
    assert all(any(p<=c for p in pairs) for c in groups[:a])
    for u in range(1<<a):
        # Uncovered contacts may be changed to zero individually.
        worked = [w for w in patterns
                  if all((w&~i) in patterns for i in range(u+1)
                         if (i&u)==i and (i&w)==i)]
        if any(not any(w&(1<<i) for w in worked) for i in range(k)):
            continue
        w = sorted(b for b in worked if not b&u)
        # Three disjoint selections obtained from the covered part.
        parts = [(p,q,r) for p,q,r in combinations_with_replacement(w,3)
                 if p+q+r == (p|q|r) == allbits^u]
        if parts:
            assert len(parts)==1
            yield u,parts[0],w


def emit(g,marks,pairs,bad):
    count = 0
    for c in groups(g,marks,pairs):
        for u,part,w in partitions(c,pairs,bad):
            covered = [i for i in range(len(c)) if not u&(1<<i)]

            def priority(i):
                implied = sum(not any(b>>i&1 and not (b>>j&1) for b in w)
                              for j in covered)
                return implied, next(p.bit_count() for p in part if p>>i&1)

            order = sorted(covered,key=priority,reverse=True)
            order.extend(i for i in range(len(c)) if u&(1<<i))

            def image(b):
                return mask(j for j,i in enumerate(order) if b>>i&1)

            assert 3<=len(covered)<=9 and u.bit_count()<=1
            print(len(covered),u.bit_count(),len(w),*map(mask,g),
                  *(mask(c[i]) for i in order),*map(image,w),*map(image,part))
            count += 1
    return count


def main():
    report = Counter()
    rest = []
    for code,g,marks,pairs,bad in rows(stdin):
        assert len(g)==15
        test = local(g,marks,pairs)
        if test:
            report[test[0]] += 1
        elif (kind := conics(g,marks,pairs)):
            report[kind] += 1
        elif (d := sweep(g,marks,pairs,bad)):
            report['sweep'+str(d)] += 1
        elif positive(g):
            report['sign'] += 1
        elif special(code,g,pairs):
            report['path'] += 1
        else:
            rest.append(emit(g,marks,pairs,bad))
    print(report,sorted(rest),file=stderr)
    assert report == {'one':629,'direct':257,'both':77,'cubic':117,
                      'quartic':5,'sweep4':26,'sweep5':23,'sweep6':1,
                      'sign':24,'path':2}
    assert sorted(rest)==[0,1,4,7,7,20]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
