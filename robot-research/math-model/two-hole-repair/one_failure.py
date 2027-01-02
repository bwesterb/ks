"""Replay 107i using Python 3.10+, nauty geng and a C++20 compiler."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import permutations
import os
from pathlib import Path
from subprocess import PIPE, Popen, run
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ISLAND = HERE.parent / "island-skeleton"
sys.path.insert(0, str(ISLAND))
from join import decode_inside, failures, partitions, rows_on, with_frame
from remainder import bits, consistent, decode, extends, triangles
from replay import graphs


def edit(text, old, new, n=1):
    assert text.count(old) == n
    return text.replace(old, new)


def build(work, cxx, source, name):
    run([cxx, "-std=c++20", "-O3", "-march=native", "-I", work,
         source, "-o", work / name], check=True)


def controls(work, cxx):
    for header, source in [("path.hpp", HERE.parent / "path-signs/sign_rank.cpp"),
                           ("orders.hpp", HERE / "orders.cpp")]:
        prefix, sep, _ = source.read_text().partition("\nint main(")
        assert sep
        (work / header).write_text(prefix)
    build(work, cxx, HERE / "classes.cpp", "classes")
    data = b"\n".join(row for group in graphs() for row in group.splitlines()
                      if row and row[0]-63 in (29, 30, 31))
    out = run([work / "classes"], input=data, stdout=PIPE, check=True).stdout
    groups = defaultdict(list)
    for line in out.splitlines():
        n, t, *values = map(int, line.split())
        groups[n].append(values)
    for n, items in sorted(groups.items()):
        print(n, len(items), *(sum(col) for col in zip(*items)), flush=True)


def outside(m, geng, work, *, relax_four=False, unrestricted=False):
    with Popen([geng, "-cqfd2", str(m)], stdout=PIPE) as graphs:
        result = run([work / "component"], stdin=graphs.stdout, stdout=PIPE,
                     stderr=PIPE, check=True)
        assert graphs.wait() == 0
    tag, *values = result.stderr.split()
    assert tag == b"O" and len(values) == 5
    print(m, "O", *map(int, values), flush=True)
    if m <= 9:
        assert int(values[3]) == 0
    tables = defaultdict(list)
    counts = Counter()
    with (work / "small").open("w") as shapes, (work / "table").open("w") as out:
        for line in result.stdout.splitlines():
            a, b = line.split(b" - ")
            name, *v = a.split()
            g = decode(name)
            assert len(g) == m
            labels = list(map(int, v))
            q = sum(z.bit_count() == 2 for z in labels)
            words = list(map(int, b.split()))
            for groups in partitions(g, labels):
                h = len(groups)
                masks = list(failures(words, groups))
                if unrestricted:
                    required = 0 if m <= 12 else h
                else:
                    required = 3 if relax_four and q == 4 else h
                if any(not any(w >> i & 1 for w in masks) for i in range(required)):
                    continue
                actual = [sum(labels[x.bit_length()-1] for x in bits(v)) for v in groups]
                full = g.copy()
                for t in actual:
                    u = 1 << len(full)
                    full[u] = t
                    for x in bits(t):
                        full[x] |= u
                if not consistent(full, [], True):
                    continue
                counts[q, h] += 1
                edges = [g[1 << j] for j in range(m)]
                tables[q, h].append((sum(1 << j for j in masks), actual, edges))
                print(q, h, len(masks), *masks, file=out)
                print(q, h, len(masks), *masks, *actual, *edges, file=shapes)
    if m <= 11 and not (relax_four or unrestricted):
        assert not counts
    else:
        print(m, "partitions", sorted(counts.items()), flush=True)
    return tables


def join(line, tables, counts, *, limit=14):
    q, g, s, a, u = decode_inside(line)
    counts["candidates"] += 1
    if not consistent(with_frame(g, a), []):
        return
    counts["frame"] += 1
    ts = [*bits(a), *bits(u)]
    h = len(ts)
    words = list(rows_on(g, ts))
    found = False
    for axes in permutations(range(3)):
        for free in permutations(range(3, h)):
            order = axes + free
            cover = sum(1 << sum(1 << j for i, j in enumerate(order) if w >> i & 1)
                        for w in words)
            for record, slots, edges in tables[q, h]:
                if cover & ~record:
                    continue
                r = len(g)
                joined = g | {1 << (r+i): x << r for i, x in enumerate(edges)}
                for i, x in enumerate(ts):
                    mask = slots[order[i]] << r
                    joined[x] |= mask
                    for z in bits(mask):
                        joined[z] |= x
                t = triangles(joined)
                assert len(t) == len(triangles(g))+q+1 <= limit
                assert not extends(joined, t, 0)
                found = True
                counts["joins"] += 1
                assert not consistent(joined, []), (s, a, joined)
    assert found


def small(work, cxx, geng):
    src = edit((ISLAND / "component.cpp").read_text(), "13<=n", "4<=n")
    (work / "component.cpp").write_text(src)
    build(work, cxx, work / "component.cpp", "component")
    prefix, sep, _ = (HERE / "intersections.cpp").read_text().partition("struct Form{")
    assert sep
    (work / "types.hpp").write_text(prefix)
    build(work, cxx, HERE / "twelve_left.cpp", "twelve")
    for m in range(4, 13):
        outside(m, geng, work)
    with (work / "small").open("rb") as src:
        run([work / "twelve"], stdin=src, check=True)


def middle(work, cxx, geng, cores):
    src = edit((ISLAND / "component.cpp").read_text(), "13<=n", "4<=n")
    (work / "component.cpp").write_text(src)
    build(work, cxx, work / "component.cpp", "component")
    build(work, cxx, ISLAND / "inside.cpp", "inside")
    for m in (13, 14):
        tables = outside(m, geng, work)
        with cores.open("rb") as data:
            result = run([work / "inside", str(m), work / "table"], stdin=data,
                         stdout=PIPE, check=True)
        counts = Counter()
        for line in result.stdout.splitlines():
            join(line, tables, counts)
        print(m, "R", counts, flush=True)


def large(work, cxx, cores):
    # The p new labels account for 2p non-axis members of O.
    src = edit((ISLAND / "supports.hpp").read_text(), "min(maxNew,cap-n)",
               "min({maxNew,cap-n,(27-n)/3})")
    (work / "supports.hpp").write_text(src)
    # Pass the empty set to the signs test in place of the selected rays.
    src = edit((ISLAND / "repairs.hpp").read_text(), "axes ? selected : 0", "0", 2)
    (work / "repairs.hpp").write_text(src)
    src = (ISLAND / "larger.cpp").read_text()
    src = edit(src, "15,4,6,10", "15,6,6,10")
    src = edit(src, "consistent(base,r+3,s)", "consistent(base,r+3,0)")
    src = edit(src, "k+q+1-9", "4")
    src = edit(src, "supports==742646", "supports==739805")
    (work / "larger.cpp").write_text(src)
    build(work, cxx, work / "larger.cpp", "larger")
    with cores.open("rb") as data:
        run([work / "larger"], stdin=data, check=True)


def main():
    assert __debug__
    parser = ArgumentParser()
    parser.add_argument("--geng", default="geng")
    parser.add_argument("--compiler", default="g++")
    parser.add_argument("--cores", type=Path, help="output of low_degree_mates --list 17")
    parser.add_argument("--part", choices=["small", "middle", "large", "controls"])
    args = parser.parse_args()
    base = Path.home() / "tmp"
    base.mkdir(exist_ok=True)
    os.environ.update(TMPDIR=str(base), TMP=str(base), TEMP=str(base))
    with TemporaryDirectory(dir=base) as tmp:
        work = Path(tmp)
        if args.part in (None, "controls"):
            controls(work, args.compiler)
        if args.part in (None, "small"):
            small(work, args.compiler, args.geng)
        if args.part in (None, "middle", "large"):
            cores = args.cores or work / "cores"
            if not args.cores:
                build(work, args.compiler, HERE.parent / "connectivity/low_degree_mates.cpp",
                      "covered")
                with cores.open("wb") as out:
                    run([work / "covered", "--list", "17"], stdout=out, check=True)
            if args.part in (None, "middle"):
                middle(work, args.compiler, args.geng, cores)
            if args.part in (None, "large"):
                large(work, args.compiler, cores)


if __name__ == "__main__":
    main()
