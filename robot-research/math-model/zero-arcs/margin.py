"""Verify the eight-context positive margin in 027d."""
from functools import lru_cache
from itertools import product

import check
import signs

assert __debug__
DEN = 3200


def angular():
    check.check_pi()
    rows = [('margin2', [(b, 28) for b in range(3)]),
            ('arcs3', [(3, 26)]),
            ('margin4', [(4, 25)]),
            ('arcs5', [(5, 25), (6, 28), (7, 28), (8, 28)])]
    for name, cases in rows:
        path = check.HERE / (name + '.txt')
        L, B, C, P = check.check(path)
        N, profiles, Q = check.certificate(path)
        U = [sum(w[i] for e, p, w in profiles) for i in range(N+1)]
        assert N < DEN
        G = max([0] + [N*(B-U[i]-U[N-1-i]+Q[i,N-1-i]) for i in range(N)])
        print('G', G)
        for b, m in cases:
            assert DEN*((8-b)*L+b*B-m*C-7*P) > b*G
        if name == 'arcs3':
            H = max([0] + [N*(U[j+1]-U[j]-Q[i,j+1]+Q[i,j])
                           for i in range(N) for j in range(N-i)])
            print('H', H)
            for k in range(1, 8):
                A = min(DEN*L, DEN*B-2**(8-k)*H)
                assert k*A > DEN*((k-1)*P+k*(k-1)//2*C)
    # sin(pi/180)^2 < (pi/180)^2 < 1 / DEN.
    assert DEN*(check.PI+1)**2 < (180*check.S)**2


def projections():
    # Keep the 027c tests except condition 3 on matrices of shape 2 by 2.
    original = signs.matrices

    @lru_cache(None)
    def relaxed(r, c, contact=True):
        if (r, c) != (2, 2):
            return original(r, c, contact)
        out = []
        for v in product((-1, 0, 1), repeat=4):
            if v.count(0) != int(contact):
                continue
            m = (v[:2], v[2:])
            if signs.valid_rows(m) and signs.valid_rows(signs.transpose(m)):
                out.append(m)
        return tuple(out)

    cases = [(3, 4, []), (3, 5, [(0,1)]), (4, 3, [(0,1)]),
             (4, 4, [(0,1), (2,3)]), (4, 2, [])]
    signs.matrices = relaxed
    try:
        print([len(relaxed(*a)) for a in [(2,2), (2,2,False), (2,3), (3,3)]])
        for b, full, missing in cases:
            counts = signs.classify(b, full, missing)
            print(b, full, missing, counts, flush=True)
            assert counts[-1] == 0
    finally:
        signs.matrices = original


if __name__ == '__main__':
    angular()
    projections()
