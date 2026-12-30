"""Small numerical checks in 042. Exact integer arithmetic, Python 3."""
from itertools import combinations, combinations_with_replacement
from math import comb

A, B = 155524, 26240
U = [0, 234938, 469875, 562925, 622096]
D, D55 = 34160, 51400
K, EPS, UNIT = 57500, 10, 10**7


def centre_cost(m, near):
    # 026e, incorporating the charges at private neighbours.
    if m == 3 and all(j == 2 for j in near):
        return 438000 + (3 - len(near)) * D
    if m == 2:
        if not near:
            return 386000 + 2 * D
        if near == [3]:
            return 453000 + D55
        if near == [2]:
            return 408800 + D55
    return U[m]


def profiles(e):
    results = {}
    for m in combinations_with_replacement(range(5), 3):
        for mask in range(8):
            cc = [edge for bit, edge in enumerate(combinations(range(3), 2))
                  if mask >> bit & 1]
            near = [[m[j] for edge in cc if i in edge for j in edge if j != i]
                    for i in range(3)]
            k = [t + len(ns) for t, ns in zip(m, near)]
            if max(k) > 4 or any(t < len(ns) for t, ns in zip(m, near)):
                continue
            if any(k[i] + k[j] > 7 for i, j in cc):
                continue
            deficit = max(0, 54 + sum(m) - 2*e, comb(k.count(4), 2))
            excess = (sum(centre_cost(t, ns) for t, ns in zip(m, near))
                      + 54*A + (2*e - sum(m) - 54)*B
                      - (A-B)*deficit - UNIT)
            if excess >= 0:
                name = ''.join(map(str, m))
                row = len(cc), deficit, excess
                assert results.setdefault(name, row) == row
    return results


def general_bound(m, b, deficit):
    # Loss units of 1/1000. Each count is relaxed to favour an obstruction.
    excess = 10 - m + deficit
    best = 10**6
    for p in range(-deficit, excess+1):
        for u in range(10 - 3*b):
            doubles = max(0, 9 + m - 2*b + p - 2*u)
            penalty = 360 * excess
            if deficit == 0 and excess == 1 and p == 0:
                penalty = 60
            val = 332*(u-6+2*b) + 180*doubles - penalty
            best = min(best, val)
    return best


def last_case():
    # Fixed 664 from XY, XZ. Add X-loose, YZ and Y/Z-loose terms.
    values = []
    for u in range(4):
        base = 664 + 180 + (332 if u == 3 else 0) + 180*(6-2*u)
        if not u:
            values.append(base)
        # Loose triangle.
        values.append(base + 700)
        if u == 1:
            # One mixed triangle and one pair of centre contacts.
            values.append(base - 180 + 250 + 180)
        if u == 2:
            # K_{2,3}, L0 on the small side.
            values.append(664 + 2*250 + 180 + 3*180)
            # K_{2,3}, L0 on the large side.
            values.append(base + 2*180 + 700 - 2*180)
            values.append(base + 2*180 + 2*180)
    return min(values)


if __name__ == '__main__':
    assert profiles(31) == {}
    rows = profiles(32)
    assert rows == {'233': (1, 0, 1976), '234': (0, 0, 41432),
                    '333': (0, 0, 45976), '334': (0, 0, 101352),
                    '344': (0, 1, 27444)}
    for name, (b, deficit, excess) in rows.items():
        assert excess < A-B
        m = sum(map(int, name))
        z = last_case() if name == '334' else general_bound(m, b, deficit)
        assert K*z % 1000 == 0
        margin = K*z//1000 - EPS*(64-m) - excess
        print(name, b, deficit, excess, z, margin)
        assert margin > 0
