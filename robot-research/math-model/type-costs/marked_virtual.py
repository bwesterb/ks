"""Private angular and shared-ray prices for 057j, with transfers."""
import virtual as V
from virtual import sin, cos, sqrt, f, pi, S, UNIT, interval


STEP = 44920
BASE = 289060-2*STEP
PRIVATE = 445500
CENTRE = 586000
CHARGE = 18000+2*7875+7875


def quarters():
    # Keep one copy of the angle corrections for ordinary private rays,
    # and two copies for 057d (5).
    n = 240
    step = pi/(2*n)
    assert ((8*UNIT+15*6*318000)*step**2).hi <= 120*40*S
    assert (36000*step).hi <= 236*S
    edge,mark,turn = [],[],[]
    for i in range(n+1):
        t = i*step
        b = min(i,n-i)*step
        X = cos(2*b)**2
        D = V.pos(1-sqrt(2)*sin(b)/cos(b))
        J = (-77+210*X+35*X**2)/64
        edge.append(UNIT*f(t).hi)
        mark.append((18000*D+3000*J).hi)
        turn.append(V.pos(13200-72000*sin(t)).lo)
    caps = []
    for mult in (1,2):
        value = [mult*x for x in mark]
        q = [0]
        best = [edge[i]+value[i] for i in range(n+1)]
        for m in range(1,7):
            if m>1:
                best = [value[i]+max(best[j]+edge[i-j] for j in range(i+1))
                        for i in range(n+1)]
            q.append(max(best[i]+edge[n-i] for i in range(n+1))-UNIT*S//3)
        caps.append([0])
        for m in range(1,7):
            err = 40
            if mult==2 and m==2:
                # Two ordinary blockers in different quarters. Both
                # reserves may be charged against their matched turn.
                v = [edge[i]+edge[n-i]+value[i]-UNIT*S//3 for i in range(n+1)]
                pair = max(v[i]+v[j]-turn[i-j] for i in range(n+1)
                           for j in range(i+1))
                z = max(q[2],pair)
                err += 236
            else:
                z = max(q[i]+q[m-i] for i in range(m+1))
            caps[-1].append(-(-z//S)+err)
        print('Correction copies',mult,caps[-1])
    return caps


def private(double):
    split = interval(19)/20
    caps = [373127]
    for m in range(1,6):
        a,b = (interval(k)/10000 for k in V.CUT[0][m])
        # First use the two separate halves with equal cutoffs b.
        small = max(V.up((V.side(1,m,b,q)+V.side(1,m,b,1/q))/2)
                    for q in (split,interval(1)))+m*25875
        # Then apply 057d (5) with cutoff a for the positive half.
        large = max(V.up(V.side(1,m,a,q)/2+V.H(1/q,V.LOW))
                    for q in (V.Q,split))+(double[m]+1)//2
        print('Private terminal',m,small,large)
        caps.append(max(small,large))
    assert all(v<=PRIVATE+STEP*m for m,v in enumerate(caps))


def centre():
    ordinary = [V.U(2,0,0,m)+15750+m*(CHARGE-3*STEP) for m in range(6)]
    print('Ordinary centre',ordinary)
    assert max(ordinary)<=300000
    raw = [448723,655592,763588,820951,906815]
    # At m=2 use either the D saving or proximity to a mate in each base.
    slope = UNIT*(1/sqrt(2)-1/sqrt(3))/pi
    assert slope.hi<=420000*S
    ordinary_loss = 2*420000*interval(2)/(5*sqrt(2))
    assert ordinary_loss.hi<=238000*S
    raw[2] = max(raw[2]-7200,raw[0]+238000)
    prices = [v+15750+m*(CHARGE-3*STEP) for m,v in enumerate(raw)]
    print('Terminal centre',prices)
    assert max(prices)<=CENTRE


def finish():
    once,twice = quarters()
    assert all(v<=BASE+STEP*m for m,v in enumerate(
        [0,152100,289060,333980,378900,once[5],once[6]]))
    private(twice)
    centre()
    for h,e,u in ((0,0,8),(1,0,6),(1,1,6)):
        cap = (78750+15850*u+(28-2*h+e)*BASE+(2-e)*PRIVATE+
               (h-e)*300000+e*CENTRE+2*STEP*(45-h-u))
        print('Centres',h,'terminal centres',e,'U',u,'final',cap)
        assert cap<UNIT


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    finish()
