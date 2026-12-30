"""Directed constant checks and threshold values for note 013."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from enclosures import S, f, pi

def G(i,j):
    return 2*f(pi*i/(2*j))

def bound(x,n):
    assert x.hi*10**7 < S*n

A=155524
B=39710
bound(G(1,2)-G(1,1)/2,A)
bound((3*G(2,3)-2*G(1,1))/2,A+2*B)
for m in (2,3,4):
    bound(((4+m)*G(4,4+m)-4*G(1,1))/2,m*A+{2:4,3:3,4:0}[m]*B)
for n in (29,30):
    for T in (12,13):
        w=3*T-n
        print(n,T,[(W,-(-(10**7-4*B*w-(2*A-2*B)*W)//(2*A))) for W in range(2*w-T,2*w-T+5)])
