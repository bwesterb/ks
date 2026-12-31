"""Exact angular probabilities and deletion bounds for 068b."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ARC = HERE.parent/'zero-arcs'
sys.path.insert(0, str(ARC))
from check import check, check_pi, certificate

M = 10**6
# Full charge, pair charge, contact, discount per private slot, missed basis
RULES = [(116520, 115365, 4948, 1865, 111635),
         (135392, 110980, 3148, 1573, 125950)]


def verify(file, rule):
    check(file)
    n, rows, Q = certificate(file)
    A, B, C, D, F = rule
    P = sum(p for e,p,w in rows)
    U = [sum(w[i] for e,p,w in rows) for i in range(n+1)]
    assert M*max(Q.values()) <= P*C
    for i in range(n//2+1):
        j = n-i
        miss = P-U[i]-U[j]+Q[i,j]
        assert M*miss <= P*min(F, B-2*D)
        assert M*(miss+Q[i,j]) <= P*B
        for j in range(i,(n-i)//2+1):
            k = n-i-j
            edges = Q[i,j],Q[i,k],Q[j,k]
            miss = P-U[i]-U[j]-U[k]+sum(edges)
            assert M*miss <= P*min(F, A-3*D)
            assert M*(miss+max(edges)) <= P*(A-D)
            assert M*(miss+sum(edges)) <= P*A


def squares(n, total):
    """Minimum sum of n integer squares with the prescribed sum."""
    a,b = divmod(total,n)
    return (n-b)*a*a+b*(a+1)**2


@cache
def edges(n, upper):
    if n == 0:
        return 0
    return max(e for e in range(n*(n-1)//2+1) if squares(n,2*e) <= upper)


def induced(h, k):
    """Bases and edges induced by at most h members of H."""
    t = max(i for i in range(k+1) if 6*i <= h*(h-1) and
            4*max(0,3*i-h)**2 <= i*i*(i-1))
    return t, edges(h,h*(h-1)+6*t)


def check_size(n, k, dmin, h):
    t, l = induced(h,k)
    worst = 0
    for q in range(1,n-dmin):
        d = n-1-q
        for b in range(min(q//2,k)+1):
            f = k-b
            p = max(0,2*q-3*f-2*b)
            if q > 3*f+2*b:
                continue
            lost = max(0,squares(d,2*b)-4*b)
            e = edges(q,q*(q-1)+6*f-lost)
            if e < 3*f+b:
                continue
            def price(rule):
                A,B,C,D,F = rule
                return A*f+B*b+C*(e-3*f-b)-D*p + t*F+l*C
            cost = min(map(price,RULES))
            worst = max(cost,worst)
            assert cost < 2*M, (q,d,b,cost)
    print(n,k,dmin,h,t,l,worst)
    assert worst > 0


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_pi()
    verify(HERE/'active16.txt', RULES[0])
    verify(ARC/'arcs5.txt', RULES[1])
    print('order k d-min h bases-in-H edges-in-H max-charge')
    for k,h in enumerate([12,11,9,8,6,4,2], 9):
        check_size(31,k,3,h)
    check_size(30,16,3,2)
    check_size(31,16,4,1)
    check_size(31,16,5,2)


if __name__ == '__main__':
    main()
