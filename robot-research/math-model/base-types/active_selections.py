"""Check the two active selection tables in 056au."""
from fractions import Fraction
from pathlib import Path
import sys

assert __debug__
HERE = Path(__file__).parent
sys.path.insert(0, str(HERE.parent / 'zero-arcs'))
from check import certificate, check_pi, check


class Zero:
    def __init__(self, path):
        self.name = path.name
        self.data = path.read_text()

    def read_text(self):
        n = int(self.data.split()[0])
        return self.data + " 0" * sum(n-2*i+1 for i in range(n//2+1))


def verify(path, t, p):
    table = Zero(path)
    n, rows, _ = certificate(table)
    for e, weight, w in rows:
        assert weight > 0 and e * {6: 24, 7: 72}[t] >= n
        assert e and all(x <= y for x, y in zip(w, w[1:]))
        for i in range(e, n+1):
            y = min(n, (n*p)**2/i)
            if y < e:
                continue
            j = int(y)
            other = w[j]
            if j < n:
                other += (y-j)*(w[j+1]-w[j])
            assert 2*(w[i]+other) <= weight
    L, B, C, P = check(table)
    assert C == 0 and B >= L and t*L > (t-1)*P


if __name__ == '__main__':
    check_pi()
    verify(HERE / 'active6.txt', 6, Fraction(3, 16))
    verify(HERE / 'active7.txt', 7, Fraction(1, 8))
