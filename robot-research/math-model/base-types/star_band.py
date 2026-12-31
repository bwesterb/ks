"""At a four-pair path, the four forbidden rays fit a band or a 30-degree cap."""
from math import isqrt
from star_slab import D, cross, vectors

R = 10**9


def roots(a, b):
    # Lower and upper bounds on R times sqrt(a/b).
    t = isqrt(R*R*a//b)
    return t, t+1


def ranges(box):
    l, h, x, y = box
    m = roots(2*(D-h), D)[0]
    n = roots(2*(D-l), D)[1]
    q = roots(D-h, D+h)[0]
    r = roots(D-l, D+l)[1]
    result = []
    for i, (low, high) in enumerate(zip(vectors(l, x)[:4], vectors(h, y)[:4])):
        z, f, g = map(abs, low)
        Z, F, G = map(abs, high)
        # Reorient row 23 for positive U and negative V components.
        a = m*z//(F+G)
        b = n*Z//(f+g)+1
        if i == 1:
            a, b = -b, -a
        c = min(q*(f-G), r*(f-G))//(f+G)
        d = max(q*(F-g), r*(F-g))//(F+g)+1
        result.append((a, b, c, d))
    return result


def propose(intervals):
    yield 1, 0, 0
    yield 0, 0, 1
    v = []
    for a,b,c,d in intervals[:3]:
        t = a+b, c+d, 2*R
        length = isqrt(sum(i*i for i in t))
        v.append(tuple((i << 60)//length for i in t))
    a,b,c = v
    for s,t in [(1,1), (1,-1), (-1,1), (-1,-1)]:
        yield cross([i-s*j for i,j in zip(a,b)], [i-t*j for i,j in zip(a,c)])
    for i,j in [(0,2), (0,1), (1,2)]:
        yield tuple(x+y for x,y in zip(v[i],v[j]))


def smallest(a, b):
    return min(a*a, b*b) if a*b > 0 else 0


def prove(intervals, normal):
    p, q, r = normal
    w = p*p+q*q+r*r
    if not w:
        return 0
    band = cap = True
    for a,b,c,d in intervals:
        lo = min(p*a,p*b)+min(q*c,q*d)+r*R
        hi = max(p*a,p*b)+max(q*c,q*d)+r*R
        band &= 16*max(lo*lo,hi*hi) <= w*(R*R+smallest(a,b)+smallest(c,d))
        cap &= 4*smallest(lo,hi) >= 3*w*(R*R+max(a*a,b*b)+max(c*c,d*d))
        if not band and not cap:
            return 0
    return 1 if band else 2


def run():
    todo = [(D//8, 7*D//8, 0, D)]
    done = [0,0,0]
    while todo:
        box = todo.pop()
        l, h, x, y = box
        if x*x*D > h**3:
            continue
        v = ranges(box)
        for n in propose(v):
            test = prove(v,n)
            if test:
                done[test] += 1
                break
        else:
            if h-l >= y-x:
                m = (l+h)//2
                assert l < m < h, box
                todo.extend(((l,m,x,y),(m,h,x,y)))
            else:
                m = (x+y)//2
                assert x < m < y, box
                todo.extend(((l,h,x,m),(l,h,m,y)))
    print('band', done[1], 'cap', done[2])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run()
