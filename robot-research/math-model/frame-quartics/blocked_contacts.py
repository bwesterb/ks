"""101q. Extra contacts forced at e when both blocked bases occur."""
from itertools import combinations as choose, product
import sys

from blocked_frames import bits, locations, options, pairperms, profiles, restore


def strengthen(sh, G, opt, N):
    n, z, a, b, p, g, tri = sh
    head = N-n
    horiz = ((1 << (2*a+b))-1) << (2*p)
    full = [t for t in tri if not t & horiz]
    nonhorizontal = [(i, k) for i, k, j in opt if k != 0]
    t = len(full)+len(nonhorizontal)+z
    need = [max(0, z+sum(i == j for j, k in nonhorizontal)+4-t)
            for i in range(3)]
    if sum(need) > len(full) or any(need[i] and not G[i][1] for i in range(3)):
        return
    record = restore(sh, G, opt, N)
    if not any(need):
        yield record
        return

    T = record[1]
    bases = record[2:2+T]
    M, H, W = {}, {}, {}
    for i, (r, c, st, l) in enumerate(G):
        leaf = 1 << (1+i)
        if c:
            M[i] = next(bits(next(v for v in bases if v & leaf and v & 1)
                             & ~(1 | leaf)))
        for s, k in enumerate(st):
            x = 4+s*3+i
            H[i, s] = x
            if k == 1:
                side = next(v for v in bases if v & leaf and v >> x & 1)
                W[i, s] = next(bits(side & ~(leaf | 1 << x)))

    # At a pair the horizontal label is known or ruled out.
    fixed = [None]*n
    for j, (i, k, _) in enumerate(opt):
        fixed[2*j] = fixed[2*j+1] = i if k == 0 else -1
    for v in tri:
        if v & horiz:
            for i in bits(v):
                fixed[i] = -1
    occ = [sum(v >> x & 1 for v in full) for x in range(n)]
    for x, lab in enumerate(fixed):
        if lab is not None and lab >= 0:
            need[lab] -= occ[x]

    eligible = []
    for x in range(n):
        if not occ[x] or fixed[x] is not None:
            continue
        if occ[x] == 1:
            v = next(v for v in full if v >> x & 1)
            if any(y < x and fixed[y] is None and occ[y] == 1 for y in bits(v)):
                continue
        eligible.append(x)

    def contacts(i):
        if need[i] <= 0:
            yield ()
            return
        for size in range(1, need[i]+1):
            for subset in choose(eligible, size):
                c = sum(occ[x] for x in subset)
                if c >= need[i] and all(c-occ[x] < need[i] for x in subset):
                    yield subset

    # List inclusion-minimal witnesses. Leave other contacts undecided.
    # In the three disjoint full triangles with the pair at the
    # free mate of the third leaf, 101zp gives another double contact.
    least = (n == 11 and z == 2 and a == b == 0 and p == 1
             and tri == (28, 224, 1792)
             and G == ((3, 1, (1, 1), 0),)*2 + ((3, 1, (2, 2), 1),)
             and opt == ((2, 2, 0),))
    for sets in product(*(contacts(i) for i in range(3))):
        if len(set().union(*sets)) != sum(map(len, sets)):
            continue
        ass = tuple((x, i) for i in range(3) for x in sets[i])
        if any(sum(v >> x & 1 for x, i in ass) > 1 for v in full):
            continue
        if least:
            if ass != ((2, 2),):
                continue
            ass += ((5, 0),)
        row = record.copy()
        ia, ib, ic = 2+T, 2+T+N, 2+T+2*N

        def mark(x, y, a=4, f=0):
            i, j = sorted((x, y))
            row[ib+i] |= 1 << j
            row[ib+j] |= 1 << i
            row[ic+1] += 1
            row.extend((i, j, a, int(f)))

        for x, i in ass:
            y = head+x
            row[ia+y] |= 1 << M[i]
            row[ia+M[i]] |= 1 << y
            for s in range(z):
                mark(y, H[i, s], 4, s)
                if (i, s) in W:
                    mark(y, W[i, s], 4, 1-s)
            if row[ic] < 32:
                row[ic] += 1
                col = row[ic]
                for j in range(3):
                    mark(y, 1+j, col, i != j)
                    if i != j and j in M:
                        mark(y, M[j], col, i != (j+1) % 3)
        if least:
            y = head+6
            row[ia+y] |= 1 << H[0, 0]
            row[ia+H[0, 0]] |= 1 << y
            for sign in range(2):
                for x in (head, head+1):
                    row[ib+x] |= 1 << H[0, sign]
                    row[ib+H[0, sign]] |= 1 << x
            # A3 = 1/2, so both F1 and F2 are positive.
            row[ic+2] = 2
            row.extend((1, 0, 0, 0, 0, 2, 0, 0, 0, 0))
        yield row


def generate(n, start=1, last=10**9):
    number = raw = count = 0
    for sh in profiles(n, 2):
        number += 1
        _, _, a, b, p, g, tri = sh
        pi = pairperms(sh)
        for G, e, N in locations(n, 2, a, p):
            for opt in options(sh, G, e, pi):
                raw += 1
                if raw < start:
                    continue
                if raw > last:
                    print("through", last, "records", count, file=sys.stderr)
                    return
                for row in strengthen(sh, G, opt, N):
                    count += 1
                    yield row
    print("available", n, "blocked", 2, "profiles", number, "raw", raw,
          "records", count, file=sys.stderr)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert int(sys.argv[1]) in (10, 11)
    for record in generate(*map(int, sys.argv[1:])):
        print(*record)
