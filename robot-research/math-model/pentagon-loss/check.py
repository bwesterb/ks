"""Check numerical constants in the accompanying note. Run with python3 check.py."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from enclosures import I, S, c, cos, f, fp, interval, pi, sin, sqrt, asin


def pentagon():
    a = pi/4
    def opposite(d):
        penalty = 4*f(a)-2*(f(a+d/2)+f(a-d/2))
        slope = (fp(a-d/2)-fp(a+d/2))/(2*sin(d)*cos(d))
        return penalty, slope

    def same(d):
        penalty = 4*f(a)-f(2*a)-f(2*a-d)-2*f(d/2)
        slope = (fp(2*a-d)-fp(d/2))/(2*sin(d)*cos(d))
        return penalty, slope

    (4*f(a)-f(2*a)-3*f(2*a/3)).check("min same",12928000,12929000)
    for name, func, d in [('opposite',opposite,interval(54545)/100000),
                          ('same',same,interval(136088)/100000)]:
        p, m = func(d)
        m.check(name+" slope",14999900,15000100)
        (p-15*sin(d)**2/1000).check(name+" offset",-429000,-405000)

    x = (3-sqrt(5))/2
    p, m = opposite(asin(sqrt(x)))
    (5*p).check("regular loss",26996698,26996699)
    (p+m*(interval(3)/4-x)).check("tangent at 3/4",11500000,11600000)
    h = sqrt(3)/2
    (15*(2-h*h*(1-h)/(1+h))/1000-5*interval(43)/100000).check(
        "large diagonal lower bound",27042000,27043000)
    (11*(12*f(a)-2)-1).check("11-base slack",26457527,26457528)
    (2*f(a)-f(2*a)).check("one missing neighbour",15552000,15553000)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    pentagon()
