"""Exact projection certificates for the ordinary cases in 101x."""
from itertools import combinations
from pathlib import Path
import sys

assert __debug__
HERE = Path(__file__).resolve().parent
ZERO = HERE.parent / "zero-arcs"
sys.path.insert(0, str(ZERO))
import five


def verify(H, extra, P, zero, mode, weights, extended=False):
    """Apply 027g §3 with an optional stronger system of vector equations."""
    n = five.vertices(H)
    pairs = [row for row in H if len(row) == 2]
    full = [row for row in H if len(row) == 3]
    assert len(pairs) == len(P) and mode in (2, 3)
    E = five.edges(H) + list(extra)
    if extended:
        full = [t for t in combinations(range(n), 3)
                if set(combinations(t, 2)) <= set(E)]

    def Q(a, j):
        return a*(n+1)+j

    def V(a):
        return Q(a, n)

    eq = []
    for a in range(mode):
        for row in full + [row for row, i in zip(pairs, P) if i == a]:
            eq.append((V(a), [Q(a, j) for j in row]))
    for a, j in zero:
        eq.append((Q(a, j), []))
    if mode == 3:
        eq += [(V(2), [Q(0, 0)]), (Q(2, 0), [V(2)])]
        for i, j in E:
            if 0 in (i, j):
                eq.append((Q(2, i+j), []))
        if extended:
            assert pairs[0] == (0, 1) and P[0] == 0
            for i, j in E:
                if 1 in (i, j):
                    eq.append((Q(2, i+j-1), [Q(0, i+j-1)]))

    forms, d = five.eliminate(mode*(n+1), eq)
    matrix = [[0]*d for _ in range(d)]

    def add(x, y, w):
        if w:
            for i, r in forms[x]:
                for j, s in forms[y]:
                    matrix[i][j] += w*r*s
                    matrix[j][i] += w*r*s

    bound = 644_000_000
    add(V(0), V(0), bound)
    add(V(1), V(1), bound)
    add(V(0), V(1), -2*10**9)
    for a in range(mode):
        for b in range(mode):
            for j in range(n):
                w = next(weights)
                add(Q(a, j), Q(b, j), w)
                add(V(a), Q(b, j), -w)
            for i, j in E:
                add(Q(a, i), Q(b, j), next(weights))
    w = next(weights)
    add(V(0), V(0), w)
    add(V(1), V(1), -w)
    assert next(weights, None) is None
    five.positive_definite(matrix)


def certificates(path):
    for line in path.read_text().splitlines():
        label, mode, *weights = line.split()
        yield label, int(mode), map(int, weights)


def main():
    old = iter(certificates(ZERO / "five.txt"))
    new = {label: (mode, w) for label, mode, w in certificates(HERE / "fifth_cases.txt")}
    assert set(new) == {"9_00111", "18_0110", "22_0011", "22_0110", "23_001"}
    all_pairs = tuple((i, i+1) for i in range(0, 10, 2))
    base = {(0, 2), (0, 4), (1, 6), (2, 7), (3, 5)}
    hexagon = (all_pairs, base - {(3, 5)} | {(1, 8), (3, 9), (5, 8)})
    boxes = {
        "11_01100": (all_pairs, base | {(1, 8), (3, 9)}),
        "12_01100": (all_pairs, base | {(1, 8), (4, 9)}),
        "15_01100": (all_pairs, base | {(4, 8), (7, 9)}),
        "21_0110": (all_pairs[:4] + ((8, 9, 10),), base | {(1, 8), (4, 9), (7, 10)}),
        "13_01001": hexagon,
        "13_01011": hexagon,
    }
    counts = [0]*4
    for label, args in five.cases():
        key, mode, w = next(old)
        assert label == key
        if label == "01-01-02-14-345":
            counts[0] += 1
        elif label in boxes:
            H, E, P, zero = args
            assert not zero and label.split("_")[1] == "".join(map(str, P))
            assert (H, set(E)) == boxes.pop(label)
            counts[1] += 1
        elif label in new:
            mode, w = new.pop(label)
            verify(*args, mode, w, extended=True)
            counts[2] += 1
        else:
            verify(*args, mode, w)
            counts[3] += 1
    assert next(old, None) is None and not boxes and not new
    assert counts == [1, 6, 5, 219]
    print("sharp, intervals, new forms, old forms", *counts)


if __name__ == "__main__":
    main()
