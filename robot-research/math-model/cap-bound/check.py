"""Check numerical constants in the accompanying note. Run with python3 check.py."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from enclosures import I, S, c, cos, f, fp, interval, pi, sin, sqrt, asin


def caps():
    def sign(b):
        return c + b/(sqrt(2)+sqrt(1-b*b)) - 2*b*c
    lo, hi = 76068985, 76068986
    assert sign(interval(lo)/10**8).lo > 0 and sign(interval(hi)/10**8).hi < 0
    b = I(lo*(S//10**8), hi*(S//10**8))
    s = sqrt(1-b*b)
    L = b/(sqrt(2)+s)
    r = sqrt((1-L*L)/2)
    y = c*(1-b)/s
    def acos(x):
        return pi/2-asin(x)
    phi = acos(2*(r*(sqrt(c*c-y*y)+y)+c*L)-1)
    psi = pi/4-asin(y/c)
    cap = (3*pi/2-acos(-s)-acos(1-2*b)-c*(phi-psi))/pi
    cap.check("two neighbours",22377900,22378100)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    caps()
