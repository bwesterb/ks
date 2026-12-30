"""Projection and occupancy tests on pentagons, for 052f."""
from collections import Counter
from itertools import product

I = range(5)
S = 1000000


def possible(r, e, a, b, f, k, pairs):
    # K[i][0] and K[i][1] bound the coefficients toward i-1 and i+1.
    K = [[S*k[i]]*2 for i in I]
    lo, hi = [0]*5, [S]*5
    for _ in range(16):
        for i in I:
            for side, step in enumerate((-1,1)):
                near, far = (i-1,i) if side==0 else (i,i-1)
                m = r[(i-step)%5]-e[far]
                t = hi[i] if a[far]>m else lo[i]
                cap = S*(f[i]-pairs[i]+a[near]+m)+(a[far]-m)*t
                j,z = (i+2*step)%5,(i-2*step)%5
                if r[j]==1:
                    d = S*(r[z]-1)-r[z]*lo[j]
                    if d<=0:
                        return False
                    cap = min(cap, S*k[i]-S*S*(r[z]-1)//d)
                K[i][side] = min(K[i][side],cap)
                if K[i][side]<=S:
                    return False
        for i in I:
            x,y = K[i-1][1],K[(i+1)%5][0]
            hi[i] = min(hi[i], S - S*S*(x+y-S)//(x*y))
        for i in I:
            j,z = i-2,(i+2)%5
            lo[i] = max(lo[i], (S-hi[j])*(S-hi[z])//S)
            hi[i] = min(hi[i], ((S-lo[j])*(S-lo[z])+S-1)//S)
            if lo[i]>hi[i]:
                return False
        for i in I:
            free = f[i]-2*pairs[i]
            slope = 30*(a[i-1]+a[i]-b[i])+25*free
            t = hi[i] if slope>=0 else lo[i]
            total = (S*(30*k[i]+9*free)+slope*t+29)//30
            for side, step in enumerate((-1,1)):
                y = K[(i+2*step)%5][1-side]
                d = S*(y-S)-lo[(i+step)%5]*y
                if d<=0:
                    return False
                low = S*S*(y-S)//d
                K[i][1-side] = min(K[i][1-side],total-low)
                if K[i][1-side]<=S:
                    return False
    return True


def check():
    T = 13
    out = Counter()
    for r in product(range(1,5), repeat=5):
        if any(r[i-1]+r[i]==2 for i in I):
            continue
        if any(v[i:]+v[:i]<r for v in (r,r[::-1]) for i in I):
            continue
        H = 3*T-29-sum(r)+5
        if H<0:
            continue
        p = r.count(1)
        caps = tuple(T-x-4-(x<=2) for x in r)
        for e in product(range(2),repeat=5):
            h = tuple(r[i]-e[i-1]-e[i] for i in I)
            D = T-sum(r)+sum(e)
            if min(h)<0 or D<0:
                continue
            b = tuple(r[i-1]+r[(i+1)%5]-e[i-1]-e[i] for i in I)
            for a in product(*(range(v+1) for v in e)):
                A = sum(a)
                if A>min(H,D):
                    continue
                floor = tuple(b[i]+a[i-1]+a[i] for i in I)
                low = tuple(max(floor[i], 2+r[i-1]-e[i-1],
                                2+r[(i+1)%5]-e[i]) for i in I)
                for k in product(*(range(x,y+1) for x,y in zip(low,caps))):
                    if any(not e[i-1] and k[i]+k[i-1]>T-4 for i in I):
                        continue
                    f = tuple(x-y for x,y in zip(k,floor))
                    F = sum(f)
                    if F+A>D+H:
                        continue
                    need = 0
                    for i in I:
                        maxk = caps[i]
                        if not e[i-1]:
                            maxk = min(maxk,T-4-k[i-1])
                        if not e[i]:
                            maxk = min(maxk,T-4-k[(i+1)%5])
                        need += max(0,f[i]-2*h[i]-(maxk-k[i]))
                    if need>D:
                        continue
                    out[p,'tested'] += 1
                    if not possible(r,e,a,b,f,k,[0]*5):
                        continue
                    out[p,'initial'] += 1
                    # A second private ray or a shared-shared extra edge
                    # on a one-private pentagon is already excluded.
                    assert p<=1 and (p==0 or all(e[1:4])), (r,e,a,f)
                    for pairs in product(*(range(min(h[i],f[i]//2)+1) for i in I)):
                        M = min(H-A,sum(min(f[i],h[i]+pairs[i]) for i in I))
                        if 2*(F-M)>2*(D-A)+min(A,H-A-M):
                            continue
                        out[p,'paired'] += 1
                        assert not possible(r,e,a,b,f,k,pairs), (r,e,a,f,pairs)
    for p in range(3):
        print(p,*(out[p,x] for x in ('tested','initial','paired')))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check()
