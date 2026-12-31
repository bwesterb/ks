"""Check the scalar bounds of 057zc and generate data for two_quarters.cpp."""
from fractions import Fraction as F
import six

if not __debug__:
    raise SystemExit('Run with assertions enabled')

# At least one empty quarter improves the range of r.
assert 65*16343+13*2245+7907-10**6 < 42210*F(236,100)
assert 66*16343+12*2245-10**6 < 42210*F(251,100)
for mu,rate,a,b,d,one,four,five,sixcost in (
    (555,24650,27132,6421,6232,14647,39796,44528,49259),
    (550,63600,27136,6591,6325,14655,39930,44732,49534),
):
    g=F(rate,10**6)
    assert one+g*(24250-31100) <= a-b-d
    assert 33460+g*(34870-31100) <= a+b
    assert four+g*(37175-31100) <= a+2*b
    assert five+g*(39359-31100) <= a+3*b-1600
    assert sixcost+g*(41664-31100) <= a+4*b-3200
    assert b-1600 >= 4802
    for saving,upper in ((d,236),(4*1600,251)):
        for z in ((0,160) if mu==555 else (160,upper)):
            r=F(z,100)
            global_cap=(33*a+12*b-saving+g*(33*31100-10**6-42210*r)
                        +mu*(F(473,8)+F(5,4)*r*r))
            assert global_cap < 10**6

# The first part of the stream is the angular grid of 057za.
six.grid()
gap=six.table()
n=six.n
h=[six.add(gap(0,i),gap(i,n)) for i in range(n+1)]
full=gap(0,n)
ideal=h[n//2]
print(n)
for a in h:
    print(a[0]-full[0],*[x-y for x,y in zip(a[1:],ideal[1:])])
