"""Lift the exact matrix of 088j to independent source intervals (101zd)."""
from itertools import product
from pathlib import Path
import sys

assert __debug__
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "selection-diameter"))
import six_extreme as root
import six_overlap as two


def value(form, chart):
    return [sum(c*chart[i][j] for i, c in form) for j in range(3)]


def lift(box, M0, C):
    # The first twenty coordinates are the retained projections, with
    # positive signs. The six appended coordinates are R_0,...,R_5.
    d, X, Y, _, edges = two.projected(*two.INSTANCE, -1)
    assert d == 20
    X = [two.mul(x, -1) for x in X]
    Y = [[two.mul(y, -1) for y in row] for row in Y]
    labels = two.INSTANCE[2]
    R = [[(d+k, 1)] for k in range(6)]
    for k, ((i, j), a) in enumerate(zip(two.PAIRS, labels)):
        Y[a][i] = two.sub(Y[a][i], R[k])

    # Same 105 weights as in six_extreme.py.
    data = (Path(root.__file__).parent / "six_extreme.txt").read_text().splitlines()
    weights = [root.interval(int(x))/10**6 for x in data[1].split()]
    for j, a in zip(map(int, data[0].split()), box[10:]):
        weights[j] = a

    M = [[0]*26 for _ in range(26)]
    for x in X:
        two.add(M, x, x, box[9])
    two.add(M, X[0], X[1], -2)
    forms = []
    for a, b in product(range(2), repeat=2):
        forms.extend((two.sub(Y[a][j], X[a]), Y[b][j]) for j in range(12))
        forms.extend((Y[a][i], Y[b][j]) for i, j in edges)
    forms.append((two.sub(X[0], X[1]), X[0]+X[1]))
    assert len(weights) == len(forms) == 105
    for (u, v), w in zip(forms, weights):
        two.add(M, u, v, w)

    chart = C+[(0, 0, 0)]*6
    factors = []
    for k, ((i, j), a) in enumerate(zip(two.PAIRS, labels)):
        b = 1-a
        other = two.sub(two.sub(X[b], Y[b][i]), Y[b][j])
        correction = [Y[a][i], Y[a][j], other+two.mul(R[k], 5)]
        assert all(t <= d-1 or t == d+k for u in correction for t, _ in u)
        columns = [value(u, chart) for u in correction]
        rhs = [-x for x in value(list(enumerate(M[d+k])), chart)]
        co = root.enclose(list(zip(*columns)), rhs)
        assert co[2].l > 0
        factors.append(co[2])
        for u, w in zip(correction, co):
            two.add(M, R[k], u, w)

    # Entrywise enclosure of the principal block is unchanged.
    for i, j in product(range(d), repeat=2):
        x, y = map(root.interval, [M[i][j], M0[i][j]])
        assert (x.l, x.h) == (y.l, y.h)
    return M, factors


def main():
    root.check_elimination()
    box, M0 = root.solve()
    _, C, z = root.geometry(box[:9])
    M, factors = lift(box, M0, C)
    keep = [i for i in range(26) if i not in (10, 12, 19)]
    lower = []
    for i in keep:
        row = [root.interval(M[i][j]) for j in keep]
        v = [x.l for x in row]
        v[keep.index(i)] -= sum(x.h-x.l for x in row)
        lower.append(v)
    assert all(list(a) == b for a, b in zip(zip(*lower), lower))
    two.positive_definite(lower)
    # Positivity of q at every non-omitted slot.
    for j in range(12):
        assert root.interval(root.dot(z[12], z[j])*root.dot(z[13], z[j])).l > 0
    print("positive pivots", len(lower))
    print("source weights in thousandths, rounded down",
          [x.l*1000//root.S for x in factors])


if __name__ == "__main__":
    main()
