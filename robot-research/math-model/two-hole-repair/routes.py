"""Check the tables in 107g from the input lists used in 107."""
from collections import defaultdict
import os
from pathlib import Path
import subprocess as sp
import tempfile

from replay import HERE, graphs


def tally(data):
    groups = defaultdict(list)
    for line in data.splitlines():
        word, *v = line.split()
        n, t, m, k, a, h, *hist = map(int, v)
        groups[n, bool(a)].append((k, a, h, hist))
    for (n, exact), items in sorted(groups.items()):
        total = sum(v[0] for v in items)
        used = sum(v[1] for v in items)
        labelled = sum(bool(v[0]) for v in items)
        top = max(v[2] for v in items)
        bins = [sum(col) for col in zip(*(v[3] for v in items))]
        print(n, exact, len(items), labelled, total, used, top, *bins)


def main():
    scratch = Path.home() / "tmp"
    scratch.mkdir(exist_ok=True)
    env = dict(os.environ, TMPDIR=str(scratch), TMP=str(scratch), TEMP=str(scratch))
    with tempfile.TemporaryDirectory(dir=scratch) as dest:
        work = Path(dest)
        for header, source in [("path.hpp", HERE.parent / "path-signs/sign_rank.cpp"),
                               ("orders.hpp", HERE / "orders.cpp")]:
            prefix, sep, _ = source.read_text().partition("\nint main(")
            assert sep
            (work / header).write_text(prefix)
        binary = work / "routes"
        sp.run(["c++", "-std=c++20", "-O3", "-march=native", "-I", work,
                HERE / "routes.cpp", "-o", binary], env=env, check=True)
        data = b"\n".join(row for group in graphs() for row in group.splitlines()
                          if row and row[0]-63 in (29, 30, 31))
        result = sp.run([binary], env=env, input=data, stdout=sp.PIPE, check=True)
    tally(result.stdout.decode("ascii"))


if __name__ == "__main__":
    main()
