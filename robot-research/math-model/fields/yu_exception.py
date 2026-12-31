"""An exceptional perpendicular pair among ordinary pairs at Z, as in 049zw."""
from pathlib import Path
import subprocess
import tempfile

from yu_generated import here, seed_data
from yu_binary import y, Z, S


def examples():
    # The seven ordinary endpoints of the real example.
    a, b = (2, -3, -3), (1, 4, -7)
    r, s = y.perp(a, b), (0, 1, -1)
    assert r == (3, 1, 1) and not y.dot(s, a)
    H = [(1, -5, 2), a, b, (2, -5, -1), (1, 0, 2), (2, 0, -1), r]
    assert len(set(H)) == 7 and not set(H) & set(Z)
    M = [(0, 5), (1, 6), (2, 6), (3, 4)]
    for i, j in M:
        assert not y.dot(H[i], H[j]) and y.perp(H[i], H[j]) in Z
    for i, j in [(0, 6), (3, 6), (4, 5)]:
        assert not y.dot(H[i], H[j])
    p = (1, 0, 0)
    assert [y.dot(r, r)*y.dot(p, b), -y.dot(s, b)*y.dot(p, r),
            y.dot(s, s)*y.dot(p, b) - y.dot(s, b)*y.dot(p, s)] == [11, -33, 2]

    # Ten rational endpoints. The two pentagons are joined by xy.
    z = (2, 5, 9)
    H = [(19, -13, 3), (12, 15, -11), (19, 22, -25), (12, 1, 10),
         (11, -2, -13), (5, 8, 3), (4, -1, 3), (2, -7, -5),
         (6, 1, 1), (1, -3, -3)]
    assert len(set(H + [z])) == 11 and not set(H + [z]) & set(Z)
    assert all(v == y.norm(v) for v in H + [z])
    assert y.perp(H[0], H[1]) == z and not y.dot(H[0], H[1])
    for cycle in [(0, 2, 3, 4, 5), (1, 6, 7, 8, 9)]:
        for i, j in zip(cycle, cycle[1:] + cycle[:1]):
            assert not y.dot(H[i], H[j])
    for i in (2, 4, 6, 8):
        assert y.perp(H[i], H[i+1]) in set(Z) - S[11]
    assert all(y.dot(v, p) for v in H for p in S[11])
    assert (2, 1, -1) in S[11] and not y.dot(z, (2, 1, -1))


def main():
    examples()
    with tempfile.TemporaryDirectory() as work:
        base = Path(work)
        build = ["g++", "-std=c++20", "-O3", "-march=native",
                 "-fsanitize=signed-integer-overflow",
                 "-fno-sanitize-recover=all", "-I", here.parent]
        gen = base/"graphs"
        subprocess.run(build + ["-DKS_INTERIORS=11", here.parent/"interior/generate.cpp",
                                "-o", gen], check=True)
        words = subprocess.check_output([gen])
        exe = base/"aux"
        subprocess.run(build + [here/"yu_exception.cpp", "-o", exe], check=True)
        subprocess.run([exe], input=seed_data() + words, check=True)


if __name__ == "__main__":
    main()
