"""Rational comparisons in the one-untouched-base proof."""
from fractions import Fraction as Q

def cos_bound(t):
    return 1 - t*t/2 + t**4/24

for k, num in [(5,2970), (6,3253), (7,3470), (8,3640)]:
    # Standard pi bounds and alternating cosine series.
    n = k+1
    h = cos_bound(Q(314159,100000)/n)**n
    assert h/(1+h) < Q(num,10000)
    if k == 6:
        t = Q(314160,100000)/n
        h0 = (cos_bound(t) - t**6/720)**n
        assert h0/(1+h0) > Q(325,1000)

A,B = Q(151,100), Q(144,100)
for x,y in [(A,B), (B,A)]:
    assert (3-x)**2 > 4*(x-1)*(y*y-1)
assert 1/(1+A*A) < Q(306,1000)
assert 1/(1+B*B) < Q(3265,10000)
print('All comparisons hold.')
