"""Integer replay of the angular table in 101zh."""
from pathlib import Path
from check import check, check_pi, certificate

assert __debug__
HERE = Path(__file__).parent


class Zero:
    """Supply zero overlap bounds in the file format of 027b."""

    def __init__(self, path):
        self.name = path.name
        self.data = path.read_text()

    def read_text(self):
        n = int(self.data.split()[0])
        return self.data + " 0" * sum(n - 2*i + 1 for i in range(n//2+1))


def verify():
    check_pi()
    table = Zero(HERE / 'flanks.txt')
    n, rows, _ = certificate(table)
    for e, p, w in rows:
        assert 0 <= 2*e < n and p > 0
        assert all(x <= y for x, y in zip(w, w[1:]))
    L, B, C, P = check(table)
    U = [sum(w[i] for e, p, w in rows) for i in range(n+1)]
    H = n * max(y-x for x, y in zip(U, U[1:]))
    print(n, len(rows), H)
    assert C == 0 and P > B
    assert 1000*H < 6169*(P-B)
    assert 1000*(6*L-5*P) > 1501*(P-B)
    assert 1000*(7*L-6*P) > 543*(P-B)
    assert 1000*(6*L-5*P) > 243*H
    assert 1000*(7*L-6*P) > 88*H
    assert 1000*(6*L+B-6*P) > 81*H


if __name__ == '__main__':
    verify()
