"""Arithmetic of 107f and tests on the order-29 and order-30 controls."""
from collections import Counter
import os
from pathlib import Path
import subprocess as sp
import tempfile

from replay import HERE, graphs

S = 10**6
A, B = 48044674420, 54845757597
Q = 25093855000


def cap(h, k):
    return min((h*(h-1)//2 + k*i*(i+1)//2)//i for i in range(1, 4))


def check(n, m):
    best = None
    for h in range(n+1):
        for p in range(n-h+1):
            k = p+h
            for d in range(2*(n-k)+1):
                x = 2*m-4*n+d-p-2*h
                if x < 0 or x > (n-7)*h:
                    continue
                mix = max(0, 4*p + 6*h + x - cap(k, k))
                z = max(0, 6*h + x - cap(h, k))
                save = 1473*(n-k)+1817*p+639*h+6000*d+107*mix+534*z
                raw = 2*n*A+(2*m-4*n)*(B-A)
                low = raw-2*B*h-(B-A)*x-16150*d*S
                value = raw-save*S+low+(6*h+x)*Q
                item = (value, m, h, p, d, x, mix, z)
                if best is None or item > best:
                    best = item
    return best


def main():
    slope = B+3*Q-2*A
    for d in range(2, 30):
        bound = min(d*Q, (6-d)*A+(d-4)*B)
        assert bound+(bound if d<6 else d*Q) <= 4*A+(d-4)*slope
    for n, top in [(29, 65), (30, 64)]:
        raw = n*4*A+(2*(top-1)-4*n)*slope
        assert raw < 6*10**12
        print(n, "raw", top-1, raw)
        best = max(check(n, m) for m in range(n, top+1))
        assert best[0] < 6*10**12
        print(n, "maximum in trillionths, m h p d X M Z", *best)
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
        binary = work / "move"
        sp.run(["c++", "-std=c++20", "-O3", "-march=native", "-I", work,
                HERE / "move.cpp", "-o", binary], env=env, check=True)
        data = b"\n".join(row for group in graphs() for row in group.splitlines()
                          if row and row[0]-63 in (29, 30))
        result = sp.run([binary], env=env, input=data, stdout=sp.PIPE, check=True)
    counts = Counter()
    for line in result.stdout.decode("ascii").splitlines():
        w, n, t, m, kind = line.split()
        n, t, m, kind = map(int, (n, t, m, kind))
        counts[n, kind] += 1
        if kind == 1:
            print("Immobile", n, t, m, w)
    for n, expected in [(29, [4, 0, 2, 233]), (30, [94, 2, 0, 2179])]:
        row = [counts[n, i] for i in range(4)]
        print(n, row)
        assert row == expected


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
