"""Directed polynomial signs for the overlap inequality. Standard Python 3."""
from fractions import Fraction as Q
from math import comb

# Coefficients in t=s-1 for 64 G, degree 10, constant first.
C=[-1024,8704,5312,-25536,-37680,5504,50420,45652,18599,3584,256]
k=Q(29,8)

def r(s):
    return ((k+1)*(s+1)**2-8*s)*(s*s-1)-(s+1)**2

def g(s):
    return 4*s*s*(s+3)*(s**3+s*s-4*s+4)*(s*s-1)**2-r(s)**2

def coeffs(a,b=None):
    # G(1+a+h) then replace h by (b-a)*z/(1+z) and clear the denominator.
    y=[sum(C[j]*comb(j,i)*a**(j-i) for j in range(i,11))for i in range(11)]
    if b is None:
        return y
    return [sum(y[j]*(b-a)**j*comb(10-j,i-j)for j in range(i+1))for i in range(11)]

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for t in range(11):  # equality at 11 points proves equality for degree ≤ 10
        assert sum(c*t**i for i,c in enumerate(C))==64*g(t+1)
    # On 1 <= s <= 7/6 the bracket in r is positive increasing.
    assert r(Q(7,6))<0
    for a,b in [(Q(1,6),Q(1,2)),(Q(1,2),Q(3,5)),(Q(3,5),Q(2,3)),(Q(2,3),None)]:
        assert min(coeffs(a,b))>0
        print(a,b,'positive')
    s=Q(319,200)
    p=s*s-1
    q=Q(257,100)
    z=[p,q,(1+q)/p,(1+p+q)/(p*q),(1+p)/q]
    cap=(3+sum(z))*(1-4*(s-1)/(s*s*(s+1)))-z[0]-z[2]
    print('upper example',cap, float(cap))
    assert k<cap<Q(3629,1000)
