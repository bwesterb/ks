"""Directed constant check for 023, using the score arithmetic of 020."""
from pathlib import Path
import runpy
import sys
root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
from enclosures import S, interval, asin, sqrt, f, pi

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    cases = runpy.run_path(str(root/'threefold/check.py'))['cases']
    assert cases == {
        ('leaf', 1, 2, 4): (100462860, 39, 39),
        ('leaf', 2, 2, 3): (100058221, 36, 36),
        ('leaf', 2, 2, 4): (100583021, 36, 37),
    }
    alpha = asin(1/sqrt(6))
    # One angular quarter with exactly one blocker at 1/6 squared height.
    loss = 2*f(pi/4) - f(alpha) - f(pi/2-alpha)
    loss.check('one off-centre blocker', 3243842, 3243843)
    # Two in one quarter, none in the other.
    same = 4*f(pi/4) - f(pi/2) - 3*f(pi/6)
    same.check('one empty quarter with two blockers',12928420,12928421)
    assert min(loss.lo,same.lo)*10000 > 32*S
    best=max(s for s,_,_ in cases.values())
    assert best-2*320000 < 10**8
    print('upper bound after loss at two leaves', (best-2*320000)/10**8)
