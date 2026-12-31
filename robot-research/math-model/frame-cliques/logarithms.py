"""Integer checks for 057e. Read the output of seven.cpp on stdin."""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'type-costs'))
import virtual as V


def equations(s,sharing):
    """Sparse sums of negative log absolute values for each nonzero entry."""
    d = 82 if sharing else 84
    M = {}
    for pair,(a,b) in enumerate(combinations(range(7),2)):
        i,j = int(s[7*a+b]),int(s[7*b+a])
        p = [u for u in range(3) if u!=i]
        q = [u for u in range(3) if u!=j]
        offset = 4*pair
        if sharing and (a,b)==(5,6):
            R = {(i,j):()}
            for u,v in product(range(2),repeat=2):
                R[p[u],q[v]] = (offset+(u^v),)
        else:
            R = {}
            for u in range(2):
                R[p[u],j] = (offset+u,)
                R[i,q[u]] = (offset+2+u,)
            for u,v in product(range(2),repeat=2):
                R[p[u],q[v]] = (offset+1-u,offset+3-v)
        M[a,b] = R
        M[b,a] = {(v,u):t for (u,v),t in R.items()}

    # In any scalar equation with two nonzero terms their magnitudes agree.
    for a,b,c in permutations(range(7),3):
        if a>c:
            continue
        L,R,T = M[a,b],M[b,c],M[a,c]
        for i,j in product(range(3),repeat=2):
            terms = [L[i,k]+R[k,j] for k in range(3)
                     if (i,k) in L and (k,j) in R]
            if (i,j) in T:
                terms.append(T[i,j])
            if len(terms)!=2:
                continue
            row = [0]*d
            for k in terms[0]:
                row[k] += 1
            for k in terms[1]:
                row[k] -= 1
            yield row


def impossible(row):
    return min(row)>=0 and max(row)>0 or max(row)<=0 and min(row)<0


def survives(s,sharing):
    """Look for a row or row difference excluding strict positivity."""
    A = list(equations(s,sharing))
    d = len(A[0])
    t = 0
    for i in reversed(range(d)):
        k = next((k for k in range(t,len(A)) if A[k][i]),None)
        if k is None:
            continue
        A[t],A[k] = A[k],A[t]
        P = A[t]
        for j,X in enumerate(A):
            if j==t or not X[i]:
                continue
            Y = [x*P[i]-p*X[i] for x,p in zip(X,P)]
            h = gcd(*Y)
            if h>1:
                Y = [y//h for y in Y]
            A[j] = Y
        t += 1
    if any(impossible(row) for row in A[:t]):
        return False
    for x,y in combinations(A[:t],2):
        if impossible([u-v for u,v in zip(x,y)]):
            return False
    return True


def frames():
    patterns = set(tuple(line.split()) for line in sys.stdin)
    counts = Counter(tag for tag,s in patterns)
    assert counts=={'D':5,'S':39}
    left = [(tag,s) for tag,s in sorted(patterns) if survives(s,tag=='S')]
    assert left==[('S','-0001110-1102201-2022012-2010120-2100011-0000110-')]
    for tag,s in left:
        print('Remaining pattern',tag)
        print(*[s[i:i+7] for i in range(0,49,7)],sep='\n')


def application():
    rows = {}
    for rays,e in V.profiles(28):
        cap = V.coarse(28,rays,e)
        print('Profile',rays,'shared terminals',e,cap,'U cap',
              (cap-V.UNIT)//(2*V.B))
        rows[rays,e] = cap
    assert rows=={
        (((3,0,0),),0):9961812,
        (((2,1,0),)*2,0):10169122,
        (((2,0,0),)*2,0):10098042,
        (((2,0,0),)*2,1):10144935,
        (((2,0,0),)*2,2):10191828,
    }
    centre = max(v-3*V.SLOPE*m for m,v in enumerate(V.CENTRE[10]))
    adj = (78750+24*V.BASE+2*V.TERMINAL+2*centre+2*V.SLOPE*42)
    assert centre==229600 and adj==10157950
    assert adj-2*(2*V.SLOPE-16000)<V.UNIT

    savings = []
    for m in (3,4,5):
        if m==3:
            u,v = V.CUT[1][3]
        elif m==4:
            u,v = 7005,6786
        if m<5:
            a,b = V.interval(u)/10000,V.interval(v)/10000
        else:
            a = b = V.Q
        cap = max(V.up((V.side(2,m,a,q)+V.side(2,m,b,1/q))/2)
                  for q in (V.Q,V.interval(1)))
        saving = V.P1+3*m*V.B-cap
        print('Terminal',m,cap,'saving',saving)
        savings.append(saving)
    assert savings==[21419,66469,92995]
    final = rows[((2,0,0),)*2,2]-6*V.B-2*min(savings)
    print('Final cap',final)
    assert final==9991550<V.UNIT


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    frames()
    application()
