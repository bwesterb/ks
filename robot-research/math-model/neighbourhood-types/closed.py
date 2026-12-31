"""Exact boundary states on deleting a closed neighbourhood. See 058."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'base-types'))
from profiles import bits, graph, rows
import cubic


def union(xs):
    a = 0
    for x in xs:
        a |= x
    return a


def split(g, bases, v):
    H = g[v]
    A = sum(g) ^ (v | H)
    pairs = [b ^ v for b in bases if b & v]
    T = [b for b in bases if not b & (v | H)]
    M = {h: [b ^ h for b in bases if b & h and not b & v] for h in bits(H)}
    C = {h: g[h] & A for h in bits(H)}
    assert union(pairs) == sum(pairs) and sum(pairs).bit_count() == 2*len(pairs)
    assert sum(c.bit_count() for c in C.values()) == union(C.values()).bit_count()
    for h in M:
        assert all(not e & ~C[h] and e.bit_count() == 2 for e in M[h])
    assert len(bases) == len(T) + len(pairs) + sum(map(len, M.values()))
    return H, A, pairs, T, M, C


def profile(g, bases, v):
    H, A, pairs, T, M, C = split(g, bases, v)
    boundary = union(C.values())
    states = set()
    for s in rows(g, T, boundary):
        off = sum(h for h in C if C[h] & s)
        on = sum(h for h in M if any(not e & s for e in M[h]))
        states.add((on, off))
    assert states

    fixes = [0, 0]
    labels = Counter()
    for on, off in states:
        # The three disjoint parts of the minimal v=0 failure list.
        clash = on & off
        zz = union(e for e in pairs if not e & ~off and not e & on)
        oo = union(e for e in pairs if not e & ~on and not e & off)
        assert on and (clash | zz | oo)
        if on.bit_count() == 1:
            fixes[1] |= on
        faults = clash.bit_count() + zz.bit_count()//2 + oo.bit_count()//2
        if faults == 1:
            fixes[0] |= clash | zz | oo
        labels[bool(clash), bool(zz), bool(oo)] += 1
    assert fixes[0] | fixes[1] == H
    assert labels[False, True, False]
    # Verify both bits and all cost tests after every nonempty deletion.
    W = H
    while W:
        rest = [b for b in bases if not b & W]
        covered = union(rest) | v
        can1 = any(not on & ~W for on, off in states)
        keep = H ^ W
        matching = [e for e in pairs if not e & W]
        can0 = any(not on & off & keep and
                   not any(not e & ~on or not e & ~off for e in matching)
                   for on, off in states)
        assert can1 or can0
        assert can0 == any(rows(g, rest, banned=W | v))
        assert can1 == any(rows(g, rest, selected=v, banned=v | H))
        if W.bit_count() == 1:
            assert can0 == bool(W & fixes[0]) and can1 == bool(W & fixes[1])
        size = covered.bit_count()
        if not can1:
            assert size >= 20 + bool(matching) and len(rest) >= 9 + len(matching)
        if not can0:
            assert matching and size >= 23
            assert size >= 25 or any((g[h] & covered).bit_count() >= 4
                                     for h in bits(union(matching)))
            for h in bits(H & covered):
                assert size >= 19 + (g[h] & covered).bit_count()
                assert len(rest) >= 9 + sum(bool(b & h) for b in rest)
        W = (W - 1) & H
    marked = union(T)
    remove = 0
    drop = 0
    for h in bits(H & ~union(pairs)):
        if not C[h] & marked or C[h].bit_count() == 2:
            remove |= h | (C[h] & ~marked)
            drop += len(M[h])
    for h in bits(H & ~remove):
        assert not g[h] & remove
        assert len(bases) - drop >= 9 + sum(bool(b & h) for b in bases)
        assert len(g) - remove.bit_count() >= 19 + g[h].bit_count()
    assert len(g) - remove.bit_count() >= 23
    if all(g[h].bit_count() <= 3 for h in bits(union(pairs))):
        assert len(g) - remove.bit_count() >= 25
    if remove:
        left = [b for b in bases if not b & remove]
        assert len(left) == len(bases) - drop
        assert not any(rows(g, left, banned=v | remove))
        assert any(rows(g, left, selected=v, banned=v | H | remove))
    unique0, both, unique1 = [a.bit_count() for a in
        (H ^ fixes[1], fixes[0] & fixes[1], H ^ fixes[0])]
    return (len(T), len(pairs), H.bit_count(), len(states),
            labels[False, True, False], unique0, both, unique1,
            remove.bit_count(), drop)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for name in ('ck31', 'peres33', 'cubic39'):
        g, bases, axes = cubic.system() if name == 'cubic39' else graph(name)
        assert not any(rows(g, bases))
        print(name, 'copies  t  r  deg  states  ZZ-only  zero either one  removed-rays removed-bases')
        c = Counter(profile(g, bases, v) for v in g)
        for key in sorted(c):
            print(c[key], *key)
        print('axis cases', Counter(profile(g, bases, v) for v in bits(axes)))


if __name__ == '__main__':
    main()
