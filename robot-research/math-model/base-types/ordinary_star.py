"""Arithmetic of 056s. The loops cover only local counting parameters."""
from itertools import product


def margins(s, p):
    # Caps after transfers at the ordinary centre, indexed from m(h)=1.
    hcaps = {(0, 0): (233400, 437800, 543800, 813600),
             (1, 0): (382275, 539425),
             (1, 1): (420000,)}[s, p]
    for T, A in product(range(p, 2), range(4)):
        if A < (2-p)*T:
            continue
        M = 6+T-s-p
        H = 3 if s and not p and A >= 2 else 0
        high = 3*530000+185000*T+46000*s+78000*p
        for b, ordinary in enumerate(hcaps, 1):
            d = A+(3 if b == 4 else int(2*s+b+2*p >= 4))
            E = (61+s+H+b+p)//2
            U = 56-2*s-E-2*M-b-2*p
            private = 25*289060+44920*(2*E-M-b-50)+7875*(M-p)-92040*d
            total = high+ordinary+private+94500+15850*U
            yield 10**7-total, (T, A, b, d, E, U)


if __name__ == '__main__':
    for s, p, expected in [(0, 0, 130700), (1, 0, 77135), (1, 1, 10570)]:
        rows = list(margins(s, p))
        lower, args = min(rows)
        print((s, p), len(rows), lower, args)
        if lower != expected or lower <= 0:
            raise SystemExit(1)
