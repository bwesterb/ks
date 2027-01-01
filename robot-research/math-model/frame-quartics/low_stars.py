"""101zs. Three high coplanar leaves when their common pole is low or absent."""
from itertools import product
import sys

import blocked_contacts
import blocked_frames
import star_frames


def project(row, gone):
    """Delete temporary rays, retaining every pair on surviving rays."""
    N, T = row[:2]
    base = row[2:2+T]
    pair = row[2+T:2+T+N]
    ban = row[2+T+N:2+T+2*N]
    m, q, d = row[2+T+2*N:5+T+2*N]
    signs = row[5+T+2*N:]
    assert len(signs) == 4*q+5*d
    keep = [i for i in range(N) if i not in gone]
    index = {x: i for i, x in enumerate(keep)}
    erase = sum(1 << x for x in gone)

    def cut(b):
        return sum(1 << index[i] for i in star_frames.bits(b & ~erase))

    out = []
    cover = 0
    for b in base:
        if b & erase:
            for i in star_frames.bits(b & ~erase):
                pair[i] |= b ^ (1 << i)
        else:
            out.append(cut(b))
            cover |= b
    if cover | erase != (1 << N)-1:
        return
    n = len(keep)
    assert 26 <= n <= 30 and 15 <= len(out) <= 24
    records = [n, len(out), *out, *(cut(pair[i]) for i in keep),
               *(cut(ban[i]) for i in keep), m, 0, d]
    k = len(records)-2
    for i in range(0, 4*q, 4):
        x, y, a, f = signs[i:i+4]
        if x not in gone and y not in gone:
            records.extend((index[x], index[y], a, f))
            records[k] += 1
    records.extend(signs[4*q:])
    return records


def ordinary(n, neg, external):
    for gr in star_frames.profiles(n, neg):
        assert gr[0] == 0 and n >= 9
        # The hexagon can distinguish the labels. Give each missing
        # fixed mate its own temporary slot so that star_frames can
        # restore the free bases by the same r[i]-1 convention.
        for flags in product(range(2), repeat=3):
            c = sum(flags)
            if external:
                if c or n != 9:
                    continue
            elif c not in (1, 2):
                continue
            r = tuple(4-x for x in flags)
            gone = {4+i for i, x in enumerate(flags) if not x}
            if external:
                gone.add(0)
            for N in range(22+n-c-external, 31):
                left = N-(22+n-c-external)
                for opt in star_frames.options(gr, r, left):
                    if any(k == 1 and not flags[i] for i, k, t in opt):
                        continue
                    full = star_frames.restore(n, gr, r, N+len(gone), opt, neg)
                    row = project(full, gone)
                    if row:
                        yield row


def blocked(n, z, external):
    mode = 'external' if external else 'low'
    for sh in blocked_frames.profiles(n, z):
        _, _, a, b, p, g, tri = sh
        pi = blocked_frames.pairperms(sh)
        for G, e, N in blocked_frames.locations(n, z, a, p, mode):
            for opt in blocked_frames.options(sh, G, e, pi):
                for row in blocked_contacts.strengthen(sh, G, opt, N):
                    if external:
                        row = project(row, {0})
                    if row:
                        yield row


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ext, z, n = map(int, sys.argv[1:])
    assert ext in (0, 1) and z in (-1, 0, 1, 2) and 4 <= n <= 10-ext
    gen = blocked(n, z, ext) if z > 0 else ordinary(n, z == -1, ext)
    counts = [0]*31
    for row in gen:
        print(*row)
        counts[row[0]] += 1
    print(ext, z, n, counts[26:], sum(counts), file=sys.stderr)
