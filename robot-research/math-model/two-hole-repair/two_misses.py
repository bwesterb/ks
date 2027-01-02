"""Replay 107zzr. All writes are under ~/tmp."""
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from two_groups import HERE, ROOT, setup


def build(work):
    src = (ROOT / "large-stars/real_path_signs.hpp").read_text()
    src = src.replace("[25]", "[30]").replace("320", "448")
    src = src.replace("uint64_t,5", "uint64_t,7").replace("int z=4", "int z=6")
    (work / "linear.hpp").write_text(src)
    run(["g++", "-O3", "-march=native", "-std=c++20", "-I", ROOT, "-I", work,
         HERE / "two_misses.cpp", "-o", work / "two"], check=True)


def remaining():
    m = (0, 0, 1, 3, 4, 6, 7, 9, 11, 13, 16, 18, 21, 24, 26, 28, 31,
         33, 36, 39, 42, 45, 48, 51, 55, 59, 62, 65, 68, 72, 75)
    for N, T, e in product(range(1, 31), range(12, 26), range(4)):
        if e > (0 if T >= 18 else 1 if T >= 16 else 2 if T == 15 else 3):
            continue
        n, k = N - 3 * e, T - e
        if n <= 0 or not 2 * n - 3 <= 3 * k <= m[n]:
            continue
        assert n >= 15
        z = 3 * (n + k) - 2 * m[n] - 3 * e
        b, c = [m[n] + m[j] + 3 * e - 5 * j - 6 for j in (n - 6, n - 5)]
        if z <= 6 and max(b, c) >= 0:
            print(N, T, e, 2 * n - 3 * k, z, b, c)


def main():
    remaining()
    with TemporaryDirectory(dir=setup()) as tmp:
        work = Path(tmp)
        build(work)
        for N, profiles in [(30, [(3 - h, h) for h in range(4)]),
                            (29, [(3 - h, h) for h in range(3)] + [(3, 2), (4, 1)])]:
            for a, h in profiles:
                for d in range(2 if a + h == 5 else 1):
                    run([work / "two", "17", str(a), str(h), str(d), str(N)], check=True)


if __name__ == "__main__":
    main()
