"""101zt. A high star in which two of the leaves are perpendicular."""
from itertools import combinations
import sys

import blocked_frames as bf


def profiles(n):
    for p in range((n-2)//2+1):
        yield from bf.shapes(n, 0, 1, 0, p)


def patterns(sh):
    n, z, a, b, p, adj, tri = sh
    pi = bf.pairperms(sh)
    for r in range(3, 6):
        g = 19-2*r-n
        if not 0 <= g <= p:
            continue
        # Give X and Y their two free bases each, after the
        # common basis has been handled separately. D has M
        # and r-1 free bases. There are no H or W slots of
        # 101q. A single status 0 allows no W assignments.
        G = ((2, 0, (0,), 2),)*2 + ((r, 1, (0,), r-1),)
        for opt in bf.options(sh, G, g, pi):
            if any(i != 2 and k == 3 for i, k, j in opt):
                continue
            counts = [sum(i == l and k != 0 for i, k, j in opt)
                      for l in range(3)]
            hmask = 3 << (2*p)
            t = sum(counts) + sum(not (hmask & z) for z in tri)
            if abs(counts[0]-counts[1]) <= t-4:
                yield r, opt


def restore(sh, r, opt, flip):
    n, z, a, b, p, g, tri = sh
    head = 30-n
    e, X, Y, D, M = range(5)
    leaves = [X, Y, D]
    H = head+2*p+flip
    J = head+2*p+1-flip
    axes = [X, Y, D, M, H, J]
    bases = [(X, Y, e), (D, M, e), (H, J, e)]
    adj = [0]*30
    ban = [0]*30
    marks = {}
    equations = []
    cols = 4

    def add(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    def no(i, j):
        assert i != j
        ban[i] |= 1 << j
        ban[j] |= 1 << i

    def fresh():
        nonlocal cols
        cols += 1
        assert cols <= 32
        return cols

    def sign(i, j, x=4, f=0):
        i, j = sorted((i, j))
        assert (i, j) not in marks
        marks[i, j] = x, int(f)
        no(i, j)

    # D=(a,b), M=(-b,a), H=(u,v), J=(-v,u) with a,b,u,v>0.
    for i, x, y in ((D, 0, 0), (M, 1, 0), (H, 0, 0), (J, 1, 0)):
        sign(i, X, 4, x)
        sign(i, Y, 4, y)
    sign(D, H)
    sign(M, J)
    cross = fresh()
    sign(D, J, cross)
    sign(M, H, cross, 1)

    # Nonhorizontal blockers Y+t e, X+t e, M+t e respectively.
    slots = {}
    label = {}
    height = {}
    cur = 5
    for i, count in enumerate([2, 2, r-1]):
        for j in range(count):
            u, v = cur, cur+1
            cur += 2
            bases.append((leaves[i], u, v))
            slots[i, j] = [v, u]
            label[u] = label[v] = i
            column = fresh()
            height[u] = (column, 0)
            height[v] = (column, 1)
    blockers = []
    for j, (i, k, h) in enumerate(opt):
        if k == 0:
            assert i == 2
            v = M
        elif k == 2:
            v = slots[i, h].pop()
        else:
            assert k == 3 and i == 2
            v = cur
            cur += 1
            label[v] = i
            height[v] = (fresh(), 0)
            add(v, D)
        blockers.append(v)
        bases.append((v, head+2*j, head+2*j+1))
    assert cur == head

    # Against X,Y,D,M,H,J use 0 for positive, 1 for negative,
    # 2 for the sign of M.H and None for perpendicular.
    horizontal = ((None, 0, 0, 0, 0, 0),
                  (0, None, 0, 1, 0, 1),
                  (1, 0, None, 0, 2, 0))
    for u, i in label.items():
        sign(u, e, *height[u])
        for h, f in zip(axes, horizontal[i]):
            if f == 2:
                sign(u, h, cross, 1)
            elif f is not None:
                sign(u, h, 4, f)
    ht = {}
    for u, v in combinations(label, 2):
        if {label[u], label[v]} == {0, 1}:
            x, f = height[u]
            y, t = height[v]
            if (x, y) not in ht:
                ht[x, y] = fresh()
                equations.append((x, y, ht[x, y], 0, 0))
            sign(u, v, ht[x, y], f ^ t)

    for x in range(head, 30):
        if x not in (H, J):
            sign(x, e)
            for L in leaves:
                no(L, x)
    # The label products of the two endpoints have opposite
    # signs. The other three horizontal signs follow from 101zt.
    for j, (i, k, h) in enumerate(opt):
        U = blockers[j]
        col = fresh()
        for bit in range(2):
            u = head+2*j+bit
            if i == 2:
                for L in leaves:
                    sign(u, L, col, bit)
                if U != M:
                    x, f = height[U]
                    sign(u, M, x, 1-f)
            else:
                x, f = height[U]
                sign(u, leaves[i], col, bit)
                sign(u, leaves[1-i], x, 1-f)
                sign(u, D, x, 1-f)
                sign(u, M, col, bit ^ (1-i))
    for mask in tri:
        t = [head+i for i in bf.bits(mask)]
        bases.append(t)
        if H in t or J in t:
            for x in t:
                if x not in (H, J):
                    no(x, M)
                    no(x, H if J in t else J)

    assert 15 <= len(bases) <= 24
    row = [30, len(bases), *(sum(1 << i for i in t) for t in bases),
           *adj, *ban, cols, len(marks), len(equations)]
    for (x, y), (a, f) in marks.items():
        row.extend((x, y, a, f))
    for eq in equations:
        row.extend(eq)
    return row


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in map(int, sys.argv[1:]):
        assert 8 <= n <= 13
        count = c = 0
        for sh in profiles(n):
            count += 1
            for r, opt in patterns(sh):
                for flip in (0, 1):
                    row = restore(sh, r, opt, flip)
                    print(*row)
                    c += 1
        print(n, 'profiles', count, 'records', c, file=sys.stderr)
