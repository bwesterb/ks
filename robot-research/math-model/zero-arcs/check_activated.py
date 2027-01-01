"""Integer replay for 101zm. The last row value controls activation."""
from check_flanks import HERE, Zero, certificate, check, check_pi


def verify():
    check_pi()
    table = Zero(HERE / 'activated.txt')
    n, rows, _ = certificate(table)
    for e, p, w in rows:
        assert 0 <= 2*e < n and p > 0
        assert all(x <= y for x, y in zip(w, w[1:]))
        assert w[e+1] > 0 and (e or w[0] > 0)
        assert 4*w[-1] >= p
    L, B, overlap, P = check(table)
    U = [sum(w[i] for e, p, w in rows) for i in range(n+1)]
    H = n * max(y-x for x, y in zip(U, U[1:]))
    bonus = sum(max(0, p-2*w[-1]) for e, p, w in rows)
    C = P-B-bonus
    print(n, len(rows), H, bonus, C)
    assert overlap == 0 and C > 0
    assert 1000*(5*L-4*P) > 4313*C
    assert 1000*(6*L-5*P) > 2510*C
    assert 1000*(7*L-6*P) > 707*C
    assert 10000*(6*L-5*P) > 2516*H
    assert 10000*(6*L-5*P-2*C) > 512*H


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify()
