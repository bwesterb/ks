"""Reproduce the two-hole tests of 107b and 107c."""
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
import os
import subprocess
import tempfile

from replay import HERE, EXP, ck31


def sources():
    for name in ("angle-passes", "built", "eleven"):
        yield (EXP / "interval-test" / (name + ".g6")).read_bytes()
    yield (EXP / "ring-of-five/counterexample.g6").read_bytes()
    yield ck31()


def restricted_key(s):
    labels = {}
    return "".join("x" if c == "x" else labels.setdefault(c, str(len(labels))) for c in s)


def edges(word):
    n = ord(word[0]) - 63
    bits = "".join(f"{ord(c) - 63:06b}" for c in word[1:])
    pairs = ((j, i) for i in range(n) for j in range(i))
    return {(i, j) for b, (i, j) in zip(bits, pairs) if b == "1"}


def small_conflicts(word, labels):
    # Replacing a cover by any other two-element cover gives another
    # labelling from the very same frame. Check each restriction separately.
    n = ord(word[0]) - 63
    e = edges(word)
    valid = set(map(restricted_key, labels))
    assert len(valid) == len(labels)
    result = set()
    for part in valid:
        x, y = [i for i in range(n) if part[i] == "x"]
        for a, b in product("012", repeat=2):
            s = list(part)
            s[x], s[y] = a, b
            conflict = frozenset((i, j) for i, j in e if s[i] == s[j])
            assert len(conflict) >= 2
            if len(conflict) > 3:
                continue
            for holes in combinations(range(n), 2):
                if all(i in holes or j in holes for i, j in conflict):
                    t = restricted_key("x" if i in holes else c for i, c in enumerate(s))
                    if t not in valid:
                        break
            else:
                result.add(conflict)
    return result


# Upper bounds for probabilities, in trillionths.
Q = 50187710000
A = 48044674420
B = 54845757597


def margin(n, m):
    return 6 * 10**12 - m * Q - (2*n*A + (2*m-4*n)*(B-A))


def tally(output):
    rows = defaultdict(lambda: [0]*10)
    for line in output.splitlines():
        word, n, t, m, raw, part, mixed, *valid = line.split()
        n, t, m, raw, part, mixed = map(int, (n, t, m, raw, part, mixed))
        assert len(edges(word)) == m
        if n == 31:
            assert raw == part == mixed == len(valid) == 16
            print("CK31", raw, part, mixed, len(valid))
            continue
        assert n == 29
        row = rows[t]
        row[0] += 1
        for i, count in enumerate([raw, part, mixed, len(valid)], 1):
            row[i] += count > 0
            row[i+4] += count
        if valid:
            conflicts = small_conflicts(word, valid)
            assert m == 61
            if conflicts:
                for c in sorted(map(sorted, conflicts)):
                    print("Conflict edges", c)
                assert len(conflicts) == 2
                assert all(len(c) == 3 and (26, 27) in c for c in conflicts)
            weights = int(bool(conflicts))
            assert margin(n, m) > weights*Q
            row[9] += len(conflicts)
    for t, row in sorted(rows.items()):
        print(t, *row)
    assert sum(row[0] for row in rows.values()) == 239
    assert sum(row[9] for row in rows.values()) == 2


def main():
    scratch = Path.home() / "tmp"
    scratch.mkdir(exist_ok=True)
    env = dict(os.environ, TMPDIR=str(scratch), TEMP=str(scratch), TMP=str(scratch))
    with tempfile.TemporaryDirectory(dir=scratch) as out:
        work = Path(out)
        for header, source in [("path.hpp", HERE.parent / "path-signs/sign_rank.cpp"),
                               ("orders.hpp", HERE / "orders.cpp")]:
            prefix, sep, _ = source.read_text().partition("\nint main(")
            assert sep
            (work / header).write_text(prefix)
        binary = work / "blocks"
        subprocess.run(["c++", "-std=c++20", "-O3", "-march=native", "-I", work,
                        HERE / "blocks.cpp", "-o", binary], env=env, check=True)
        data = b"\n".join(sources())
        data = b"\n".join(row for row in data.splitlines() if row and row[0]-63 in (29, 31))
        out = subprocess.run([binary], env=env, input=data, stdout=subprocess.PIPE,
                             check=True)
        tally(out.stdout.decode("ascii"))
    for n in (29, 30):
        for m in range(58, 64):
            d = margin(n, m)
            print(n, m, d, max(0, -((-d)//Q)))


if __name__ == "__main__":
    main()
