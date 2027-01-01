"""Reproduce the two-hole order test using only standard Python and a C++20 compiler."""
from pathlib import Path
import gzip
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent.parent
DATA = PROJECT / "data"
EXP = PROJECT / "experiments"


def ck31():
    with (EXP / "local-minimality/ck31.txt").open() as stream:
        assert int(next(stream)) == 2
        rows = [tuple(map(int, row.split())) for row in stream if row.strip()]
    assert len(rows) == 31 and all(not any(x[1::2]) for x in rows)
    rays = [x[::2] for x in rows]

    def dot(x, y):
        return sum(a * b for a, b in zip(x, y))

    axes = [(-15, 0, 20), (16, -15, 12), (12, 20, 9)]
    assert all(dot(x, y) == 625 * (x == y) for x in axes for y in axes)
    labels = []
    for x in rays:
        a = [abs(dot(x, y)) for y in axes]
        assert a.count(max(a)) == 1
        labels.append(a.index(max(a)))
    pairs = [(i, j) for i in range(len(rays)) for j in range(i)]
    edges = [int(dot(rays[i], rays[j]) == 0) for i, j in pairs]
    conflicts = [(i, j) for e, (i, j) in zip(edges, pairs)
                 if e and labels[i] == labels[j]]
    assert conflicts == [(15, 2), (15, 6)]
    edges.extend([0] * (-len(edges) % 6))
    codes = [int("".join(map(str, edges[i:i+6])), 2) for i in range(0, len(edges), 6)]
    return bytes(63 + c for c in [len(rays), *codes]) + b"\n"


def graphs():
    for n in (25, 26, 27):
        yield (DATA / f"order{n}" / "candidates.g6").read_bytes()
    with gzip.open(DATA / "order28/candidates.g6.gz") as stream:
        yield stream.read()
    yield (DATA / "symmetric/big30.g6").read_bytes()
    for name in ("angle-passes", "built", "eleven"):
        yield (EXP / "interval-test" / (name + ".g6")).read_bytes()
    yield (EXP / "ring-of-five/counterexample.g6").read_bytes()
    yield ck31()


def main():
    scratch = Path.home() / "tmp"
    scratch.mkdir(exist_ok=True)
    env = dict(os.environ, TMPDIR=str(scratch), TEMP=str(scratch), TMP=str(scratch))
    with tempfile.TemporaryDirectory(dir=scratch) as out:
        work = Path(out)
        source = (HERE.parent / "path-signs/sign_rank.cpp").read_text()
        prefix, sep, _ = source.partition("\nint main(")
        assert sep
        (work / "path.hpp").write_text(prefix)
        binary = work / "orders"
        subprocess.run(["c++", "-std=c++20", "-O3", "-march=native", "-I", work,
                        HERE / "orders.cpp", "-o", binary], env=env, check=True)
        data = b"\n".join(graphs())
        subprocess.run([binary], env=env, input=data, check=True)


if __name__ == "__main__":
    main()
