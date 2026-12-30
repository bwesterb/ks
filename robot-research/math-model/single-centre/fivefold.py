"""Finite blocker check for the last case of 024e. Standard Python."""
from itertools import combinations, product


def root_choices(half, adjacent):
    # Bit 4*i+n denotes the i-th orbit ray in R^n E.
    for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        if half and j == 0:
            continue
        for a, b in product((i, k), repeat=2):
            if half and a == b:
                continue
            indices = (a, j, b, j)
            if adjacent and any(indices[n] == 0 and indices[(n+1) % 4] == 1
                                for n in range(4)):
                continue
            for turn in (0, 1):
                yield sum(1 << (4*h+(n+turn) % 4) for n, h in enumerate(indices))


def valid(v, signs, unit, half, adjacent):
    # Entries 0..2 are the A projections. Entries 3..5 are the B projections.
    if half and (v[0] == 1 or v[3] == 1):
        return False
    for start in (0, 3):
        for i, j in combinations(range(start, start+3), 2):
            if not v[i] or not v[j]:
                continue
            if signs[i] == signs[j]:
                if v[i] == v[j]:
                    return False
            elif signs[(i+3) % 6] != signs[(j+3) % 6]:
                if unit or v[i]+v[j] >= 0:
                    return False
            else:
                if unit or v[i]+v[j] <= 0:
                    return False

    # Squared lengths H0 <= H1 <= H2, with H0 <= 2 <= H2.
    filled = [i for i in range(3) if v[i] and v[i+3]]
    if unit:
        if filled and (half != adjacent or (half and filled != [1])):
            return False
    else:
        if 0 in filled and v[0]+v[3] >= 0:
            return False
        if 2 in filled and v[2]+v[5] < 0:
            return False
        if any(v[i]+v[i+3] > v[j]+v[j+3] for i, j in combinations(filled, 2)):
            return False
        if adjacent and 2 in filled and v[2]+v[5] == 0:
            if any(v[i] for i in (0, 1, 3, 4)):
                return False
    return True


def signatures(signs, half, adjacent):
    for unit in (True, False):
        for v in product((0, 1) if unit else (0, 1, -1), repeat=6):
            if not valid(v, signs, unit, half, adjacent):
                continue
            # One pair. The two masks record which roots block each option.
            positive, negative = 0, 0
            for j, entry in enumerate(v):
                if not entry:
                    continue
                i, turn = j % 3, j // 3
                if signs[j] < 0:
                    turn += 2
                if entry == 1:
                    positive |= 1 << (4*i+turn)
                if unit or entry == -1:
                    negative |= 1 << (4*i+(turn+2) % 4)
            diagonal = {i for i in range(3) if v[i] and v[i] == v[i+3]}
            if len(diagonal) <= 1:
                yield unit, v, diagonal, (positive, negative)


def rotate(blockers, turns):
    """Cyclic shift within each four-bit orbit."""
    for _ in range(turns):
        blockers = tuple(((m & 0x777) << 1) | ((m & 0x888) >> 3) for m in blockers)
    return blockers


def groups(half, adjacent):
    for g in range(3):
        signs = (1, -1 if g == 2 else 1, -1, 1, -1, -1 if g == 1 else 1)
        options = list(signatures(signs, half, adjacent))
        for (u, a, d, left), (v, b, e, right) in product(options, repeat=2):
            if u and v and a != b:
                continue
            if any(x and y for x, y in zip(a, b)) and (u != v or a != b):
                continue
            if len(d | e) > 1:
                continue
            marked = next(iter(d | e), -1)
            for p, q in product((0, 2), repeat=2):
                yield marked, rotate(left, p)+rotate(right, q+1)


def availability(blockers, roots):
    one, two, full_pair = 0, 0, 0
    for n, choices in enumerate(roots):
        a, b, c, d = (not (m & choices) for m in blockers)
        if a or b or c or d:
            one |= 1 << n
        if a+b+c+d >= 2:
            two |= 1 << n
        if (a and b) or (c and d):
            full_pair |= 1 << n
    return one, two, full_pair


def check(half, adjacent):
    roots = list(root_choices(half, adjacent))
    distinct = set(groups(half, adjacent))
    rows = {(mark, *availability(mask, roots)) for mark, mask in distinct}
    for i, a, b, c in rows:
        for j, d, e, f in rows:
            if i == j and i >= 0:
                continue
            assert (a & f) or (b & e) or (c & d)
    print('half', half, 'adjacent', adjacent, 'choices', len(roots),
          'group rows', len(rows), 'all pairs complete')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for half, adjacent in product((False, True), repeat=2):
        check(half, adjacent)
