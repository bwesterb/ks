from pathlib import Path
import sys
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from enclosures import S, interval, sin, cos, sqrt, f, pi

@lru_cache(None)
def F(j):
    return f(pi*j/720)

def angle(j):
    return pi*j/720

def excess(k,i):
    return (k+1)*F(360//(k+1))-F(i)-k*f(angle(360-i)/k)

def center(i):
    return interval(469875)/10**7-2*(2*F((360+i)//2)+F(360-i)-2*F(360))

# i is even, in quarter-degrees.
def checker():
    assert (2*F(180)-F(360)-(3*F(120)-2*F(180))).lo*10000>10*S
    assert (3*F(120)-2*F(180)-(4*F(90)-3*F(120))).lo*10000>10*S
    for k,i in [(1,80),(1,210),(2,80),(2,152)]:
        assert excess(k,i).lo*10000>2*S
    assert ((1-sin(angle(92)))/cos(angle(92))).hi*3 < 2*S
    assert (cos(angle(92))-sin(angle(92))*sin(angle(40))/cos(angle(40))).hi*100 < 86*S
    assert (cos(angle(92))-sin(angle(92))/2).hi*100 < 74*S
    assert center(92).lo*10**6>650*S and center(148).lo*10**6>650*S
    blocker=[]
    for j in range(80,210):
        a,b=angle(j),angle(j+1)
        p=0 if j<152 else excess(1,j+1 if j<180 else j).lo
        blocker.append((p,sin(b/2)/cos(b/2),cos(a)/sin(a)))
    best=S
    for i in range(92,148,2):
        a,b=angle(i),angle(i+2)
        lo=(1-sin(b))/cos(b)
        hi=(1-sin(a))/cos(a)
        D=4*pi*(2+hi*hi)*sqrt(2+hi*hi)
        def lost(p,t,q):
            gap=lo-t
            return p+(gap*gap/D/(q+1/cos(b))).lo if gap.lo>0 else p
        w=min(lost(*row) for row in blocker)
        c=center(i+2 if i<120 else i).lo
        best=min(best,c+4*min(w,2*S//10000))
    print("minimum",best/S)
    assert best*10**6>650*S
    for w in range(2,5):
        h=2*(469875-6500)+(w-2)*622096
        n=33-2*w
        k=64-4-4*(w-2)
        score=h+155524*2*n+26240*(k-2*n)
        print(w,score/10**7)
        assert score<10**7
checker()
