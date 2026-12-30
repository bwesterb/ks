"""Two additional groups and at most one spare ray. Run python3 -B groups.py."""
from itertools import combinations, product


def roots(half, adjacent, spare):
    """A four-letter string gives the orbit indices in time order."""
    for w in product(range(3), repeat=4):
        if set(w[::2]) & set(w[1::2]):
            continue
        if half and w.count(0) != 1:
            continue
        if adjacent and any((w[i-1], w[i]) == (0, 1) for i in range(4)):
            continue
        if spare is not None and w[2] == spare and w[0] != spare:
            continue
        yield w


def signatures(signs, half, adjacent, extended):
    """Entries are ordered A0, B0, A1, B1, A2, B2."""
    def valid(m, unit, diagonal):
        if half and 1 in m[:2]:
            return False
        for t in (0, 1):
            for i, j in combinations(range(t, 6, 2), 2):
                if not m[i] or not m[j]:
                    continue
                if signs[i] == signs[j]:
                    if m[i] == m[j]:
                        return False
                elif unit or m[i] != m[j] or m[i] != signs[i ^ 1] * signs[j ^ 1]:
                    return False
        if unit:
            return not diagonal or (half == adjacent and (not half or diagonal == {1}))

        # Ranks -2, 0, 2 encode 2/L², L²+1/L², 2L².
        ranks = {i: a+b for i, (a, b) in enumerate(zip(m[::2], m[1::2])) if a and b}
        if ranks.get(0, -2) >= 0 or ranks.get(2, 0) < 0:
            return False
        if any(a > b for a, b in combinations(ranks.values(), 2)):
            return False
        if adjacent and any(m[:4]):
            if ranks.get(2) == 0:
                return False
            if extended and not half and ranks.get(2) == 2:
                return False
        return True

    for unit in (True, False):
        for m in product((0, 1) if unit else (-1, 0, 1), repeat=6):
            diagonal = {i for i in range(3) if m[2*i] and m[2*i] == m[2*i+1]}
            if len(diagonal) <= 1 and valid(m, unit, diagonal):
                yield unit, m, diagonal


def fixed_frame(signs, pairs):
    """When both flags hold, a repeated mark determines d = (1,y) up to scale."""
    forms = [(1, 0), (0, 1), (-1, 1), (-1, -1), (-1, -2), (2, -1)]
    for _, m in pairs:
        for i, j in combinations(range(6), 2):
            if not m[i] or m[i] != m[j]:
                continue
            a, b = forms[i]
            c, d = forms[j]
            p = signs[j]*c - signs[i]*a
            t = signs[i]*b - signs[j]*d
            if p*t <= 0:
                return False
            # y = p/t. Check the entire pair of signatures at this one value.
            raw = [(a*t+b*p)*t for a, b in forms]
            if any(x*s <= 0 for x, s in zip(raw, signs)):
                return False
            sq = [(a*t+b*p)**2 for a, b in forms]
            den = t*t+p*p
            for unit, marks in pairs:
                if not any(marks):
                    continue
                k = next(k for k in range(6) if marks[k])
                if unit != (sq[k] == den) or (marks[k] == 1) != (sq[k] >= den):
                    return False
                expected = tuple(marks[k] if z == sq[k] else
                                 -marks[k] if z*sq[k] == den**2 else 0 for z in sq)
                if marks != expected:
                    return False
            return True
    return True  # No repeated mark. Allow this case without further tests.


def records(half, adjacent, spare, words):
    """Bit j is the j-th root string. Each option gets a mask of allowed strings."""
    full = (1 << len(words)) - 1
    selected = {(i, t): sum(1 << j for j, w in enumerate(words) if w[t] == i)
                for i, t in product(range(3), range(4))}

    def masks(unit, m, turn):
        short = long = full
        for i, val in enumerate(m):
            if not val:
                continue
            time = turn + i % 2 + 2*(signs[i] < 0)
            if val == 1:
                short &= ~selected[i//2, time % 4]
            if val == -1 or unit:
                long &= ~selected[i//2, (time+2) % 4]
        return short, long

    extended = spare is not None
    for x, y in ((1, 1), (1, -1), (-1, 1)):
        signs = (1, 1, x, -1, -1, y)
        data = [(u, m, d, [masks(u, m, t) for t in range(4)])
                for u, m, d in signatures(signs, half, adjacent, extended)]
        for (u, a, d, first), (v, b, e, second) in product(data, repeat=2):
            if len(d | e) > 1:
                continue
            if (u, a) != (v, b) and ((u and v) or any(i and j for i, j in zip(a, b))):
                continue
            if extended and half and adjacent and not fixed_frame(signs, ((u, a), (v, b))):
                continue
            label = next(iter(d | e), -1)
            for i, j in product((0, 2), (1, 3)):
                A, B = first[i]
                C, D = second[j]
                both = (A & B) | (C & D)
                two = both | ((A | B) & (C | D))
                yield label, A | B | C | D, two, both


def minimal(rows):
    """A smaller record of the same label, or label -1, is harder to complete."""
    keep = []
    for row in sorted(rows, key=lambda r: (sum(i.bit_count() for i in r[1:]), r[0])):
        tag, a, b, c = row
        if all((t != -1 and t != tag) or (x & ~a) or (y & ~b) or (z & ~c)
               for t, x, y, z in keep):
            keep.append(row)
    return keep


def check(half, adjacent, spare):
    words = list(roots(half, adjacent, spare))
    rows = set(records(half, adjacent, spare, words))
    keep = minimal(rows)
    assert keep
    for i, a, b, c in keep:
        for j, x, y, z in keep:
            if i == j and i >= 0:
                continue
            assert (a & z) or (b & y) or (c & x)
    print(int(half), int(adjacent), '-' if spare is None else spare,
          len(words), len(rows), len(keep))
    return len(rows)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    print('half adjacent spare roots records minimal')
    for h, a in product((False, True), repeat=2):
        assert check(h, a, None) == (6012, 1009, 1892, 217)[2*h+a]
        for index in range(int(h), 3):
            check(h, a, index)
