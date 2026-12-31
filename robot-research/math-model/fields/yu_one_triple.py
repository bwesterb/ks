"""Independent selections for a triple and pairs, and sharpness, as in 049zz."""
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile

from yu_generated import here, seed_data
from yu_binary import y, Z


def check_ordinary(U, pairs):
    assert len(set(U)) == len(U) and not set(U) & set(Z)
    assert all(v == y.norm(v) for v in U)
    for i, j in pairs:
        assert not y.dot(U[i], U[j]) and y.perp(U[i], U[j]) in Z
    edges = [(i, j) for i, j in combinations(range(len(U)), 2) if not y.dot(U[i], U[j])]
    choices = []
    for t in range(1 << len(U)):
        I = {i for i in range(len(U)) if t >> i & 1}
        if any(i in I and j in I for i, j in edges):
            continue
        if all(i in I or j in I for i, j in pairs):
            choices.append(I)
    assert choices
    return choices


def examples():
    # The eight-ray example. The last three ordinary rays are forced.
    r, d = (3, 1, 1), (1, -2, -1)
    a, b, c = (1, -7, 4), (2, -3, -3), (1, 4, -7)
    U = [r, (1, -5, 2), (2, -5, -1), (2, 0, -1), (1, 0, 2), a, b, c]
    I = check_ordinary(U, [(0, 5), (0, 6), (0, 7), (1, 3), (2, 4)])
    assert all({5, 6, 7} <= t for t in I)
    # h = 11d + sqrt(55) r. The coefficients of the product
    # (a.h)(b.h) must agree with those of (a.b)(h.h).
    assert y.dot(d, c) == y.dot(r, c) == 0
    assert y.dot(d, r) == 0
    assert y.dot(a, r) == y.dot(b, r) == 0
    assert 121*y.dot(a, d)*y.dot(b, d) == y.dot(a, b)*(121*y.dot(d, d)+55*y.dot(r, r))
    assert y.dot(a, c) and y.dot(b, c)

    # The rational example has ten ordinary rays, in five disjoint pairs.
    U = [(0, 4, -3), (0, 3, 4), (0, 7, 1), (0, 1, -7),
         (15, -2, -11), (10, -13, 16), (5, 4, -3), (5, -1, 7),
         (5, -7, -1), (5, 3, 4)]
    T = [(15, -4, 3), (5, 9, -13), (5, 42, 31)]
    assert all(v == y.norm(v) and v not in U+Z for v in T)
    assert all(not y.dot(a, b) for a, b in combinations(T, 2))
    I = check_ordinary(U, [(i, i+1) for i in range(0, 10, 2)])
    assert I == [{1, 3, 5, 7, 9}]
    assert all(any(not y.dot(v, U[i]) for i in I[0]) for v in T)


def main():
    examples()
    with tempfile.TemporaryDirectory() as work:
        base = Path(work)
        build = ["g++", "-std=c++20", "-O3", "-march=native",
                 "-fsanitize=signed-integer-overflow", "-fno-sanitize-recover=all"]
        gen = base/"graphs"
        words = seed_data()
        for limit, count in [(11, 25180), (12, 126864)]:
            subprocess.run(build + [f"-DKS_INTERIORS={limit}",
                                    here.parent/"interior/generate.cpp", "-o", gen], check=True)
            data = subprocess.check_output([gen])
            assert len(data.splitlines()) == count
            words += data
        exe = base/"search"
        subprocess.run(build + [here/"yu_one_triple.cpp", "-o", exe], check=True)
        subprocess.run([exe], input=words, check=True)


if __name__ == "__main__":
    main()
