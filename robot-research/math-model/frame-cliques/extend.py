"""Append an eighth frame with five or six contacts. See 057f §4."""
from functools import lru_cache
from math import isqrt
from itertools import combinations, product
import sys
from orders import (SEVEN, signs, constraints, quotient, project, primitive,
                    opposite)



@lru_cache(None)
def transpose(k):
    return tuple(zip(*signs(k)))


@lru_cache(None)
def candidates(t):
    if t<9:
        return range(32*t,32*t+32)
    return range(432,624)


def equation(A,B,C):
    for i,j in product(range(3),repeat=2):
        terms = [-C[i][j]]+[A[i][u]*B[u][j] for u in range(3)]
        if (min(terms)<0)!=(max(terms)>0):
            return False
    return True


@lru_cache(None)
def compatible(pair,backwards,k,t):
    # The frames are j,i,n. R(j,i) and R(j,n) have already been chosen.
    A = transpose(pair) if backwards else signs(pair)
    AT = signs(pair) if backwards else transpose(pair)
    B = signs(k)
    return {r for r in candidates(t)
            if equation(A,signs(r),B) and equation(AT,B,signs(r))
            and equation(B,transpose(r),A)}


def extensions(s,M,m):
    n = isqrt(len(s))
    assert n in (7,8) and m in (1,2)
    old = dict(zip(combinations(range(n),2),M))
    assert len(M)==n*(n-1)//2
    A,B,V = {},{},{}

    def slots_ok(i,a,b):
        for j in A:
            if s[j*n+i]!='.' and ((s[j*n+i]==A[j])+(s[i*n+j]==a)+(B[j]==b)>1):
                return False
            if B[j]!=b:
                continue
            for k in range(n):
                if (k not in (i,j) and s[i*n+k]==a and s[j*n+k]==A[j]
                        and s[k*n+i]==s[k*n+j]):
                    return False
        return True

    def assign(todo,top):
        if not todo:
            code = ''.join(s[n*i:n*i+n]+A[i] for i in range(n))
            code += ''.join(B[i] for i in range(n))+'-'
            data = tuple(old[i,j] if j<n else V[i]
                         for i,j in combinations(range(n+1),2))
            yield code,data
            return
        i = todo[0]
        if len(todo)<=m:
            slots = [('.','.')]
        else:
            slots = product('012','012'[:top+1])
        for a,b in slots:
            if a=='.':
                t = 9
            else:
                if not slots_ok(i,a,b):
                    continue
                t = 3*int(a)+int(b)
            if A:
                opts = set(candidates(t))
                for j in A:
                    pair = old[min(i,j),max(i,j)]
                    opts &= compatible(pair,j>i,V[j],t)
                    if not opts:
                        break
            else:
                opts = {k for k in candidates(t)
                        if all(next(x for x in col if x)>0 for col in transpose(k))}
            A[i],B[i] = a,b
            for k in sorted(opts):
                V[i] = k
                yield from assign(todo[1:],top if a=='.' else max(top,int(b)+1))
                del V[i]
            del A[i],B[i]

    for missing in combinations(range(n),m):
        yield from assign(tuple(i for i in range(n) if i not in missing)+missing,0)


def possible(s,M):
    d,E,L = constraints(s,M)
    assert d in (122,127,164,169)
    for reverse in (True,False):
        Q = quotient(d,E,reverse)
        if Q is None or any(not row or max(row)<=0 for row in Q):
            return False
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


def run():
    tested,patterns,seeds = [0]*3,[set() for _ in range(3)],set()
    for line in sys.stdin:
        s,*digits = line.split()
        assert s not in seeds
        seeds.add(s)
        for m in (1,2):
            for t,M in extensions(s,tuple(map(int,digits)),m):
                tested[m] += 1
                patterns[m].add(t)
                assert not possible(t,M)
    print('Signed extensions',tested[1:],'slot patterns',list(map(len,patterns))[1:])
    assert seeds==SEVEN
    assert tested[1:]==[4,256] and list(map(len,patterns))[1:]==[4,192]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    run()
