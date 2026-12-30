"""Direct arithmetic check for 042c. Overcount the possible centre rows."""
from itertools import product

# (m, q, C') with z = 0 or 1. These are the bounds of 040c, except
# (1, 2, 0) uses 444750+2*43400. No k=4 deductions have been made yet.
ROWS = [
    [(0, 0, 15750), (1, 0, 233400), (1, 1, 247000),
     (2, 0, 437800), (2, 1, 449400), (2, 2, 467500),
     (3, 0, 543800), (3, 1, 581500), (4, 0, 640000)],
    [(0, 0, 197149), (1, 0, 374400), (1, 1, 396000),
     (2, 0, 531550), (2, 1, 565500), (3, 0, 614000)]
]


def check(w, s, E):
    z = [1]*(2*s) + [0]*(w-2*s)
    r = 33-2*w
    worst = [-10**7]*2
    for row in product(*(ROWS[i] for i in z)):
        m, q, costs = zip(*row)
        K = [a+b+c for a, b, c in zip(m, q, z)]
        low = sum(k <= 2 for k in K)
        # Any extra pair of centres has at least one end with k <= 3.
        if sum(q) and not any(k <= 3 and b for k, b in zip(K, q)):
            continue
        if sum(q) % 2:
            continue
        U = 55-w-s-E-sum(m)-sum(q)//2
        # Treat d >= 1 by the upper bound at d = 1.
        for d in (0, 1):
            if d == 0:
                if w == 4 and 4 in K and low == 0 and not sum(q):
                    continue
                saturated = [a for k, a in zip(K, z) if k == 4]
                if saturated.count(0) >= 2:
                    continue
                if 0 in saturated and 1 in saturated:
                    if not any(a and b and k <= 3 for a, b, k in zip(z, q, K)):
                        continue
            h = 2*E-sum(m)-2*r+d
            total = 15850*U + 3000*231//8 + sum(costs)
            total += 289060*r + 44920*h - 136960*d
            total += 5720*low*(low-1)//2
            total -= 3100*sum(a-b for a, b, k in zip(m, q, K) if k == 4)
            total += 3100*d
            worst[d] = max(worst[d], total-10**7)
    print(w, s, E, *worst)
    assert max(worst) < 0


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    print('w s E worst_at_d0 worst_at_positive_d')
    for args in [(4, 0, 36), (4, 1, 35), (4, 2, 34), (3, 0, 35), (3, 1, 34)]:
        check(*args)
