"""Verify the exact lists used for 081b. No third-party packages."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'one-generator'))
from examples import dot, mul, read


def cos2(u, v):
    x = dot(u, v)
    a, b = mul(x, x)
    c, d = mul(dot(u, u), dot(v, v))
    den = c*c - 2*d*d
    return Fraction(a*c-2*b*d, den), Fraction(b*c-a*d, den)


def check(name, rational, extra=()):
    X, g = read(name + '.txt')
    n = len(X)
    bases = [set(b) for b in combinations(range(n), 3)
             if all(i in g[j] for i, j in combinations(b, 2))]

    def colourable(bases, banned):
        if not bases:
            return True
        b = min(bases, key=lambda a: len(a-banned))
        return any(colourable([t for t in bases if i not in t], banned | g[i])
                   for i in b-banned)

    assert not colourable(bases, set())
    values = set()
    for N in g:
        for i, j in combinations(N, 2):
            if j in g[i]:  # same frame
                continue
            a, b = cos2(X[i], X[j])
            values.add(min((a, b), (1-a, -b)))
    assert values == {(Fraction(s), 0) for s in rational.split()} | set(extra)
    print(name, n, len(bases), len(values))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check('ck31', '1/2 1/4 1/5 1/10 9/25 1/3 1/9 1/6 4/9 2/5 1/25')
    check('peres33', '1/2 1/4 1/3 1/9', [(Fraction(1, 2), Fraction(-1, 3))])
