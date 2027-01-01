"""107d. Check simultaneous changes and the 71-pair bound in trillionths."""
from functools import lru_cache
from itertools import product
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "frame-cover"))
import change_label
import two_holes

UNIT = 10**6
N = 90 * 16


def tables():
    t = list(two_holes.tangents())
    # Angle to the far end of label 2 at x.
    assert 30**2 * (2*100**2 + 45**2) * 2**52 < (t[13*8][0]*(17000+50**2))**2
    # Two origins and destinations of the same original label.
    for p, q, angle in [(46, 97, 19), (45, 95, 20)]:
        for r, s in [(46, 97), (45, 95)]:
            assert q*s > 100*(p+r)
            assert (2*r*r*100**2 + (100**2-q*s)**2)*2**52 < (t[angle*8][0]*q*(100+s))**2
    data = "".join(f"{a} {b}\n" for a, b in t)
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "erased_neighbour"
        sp.run([os.environ.get("CXX","c++"), "-O3", "-std=c++20",
                HERE / "erased_neighbour.cpp", "-o", exe], check=True)
        text = sp.check_output([exe], input=data, text=True)
    r = [list(map(int, row.split())) for row in text.splitlines()]
    assert len(r) == 481 and all(len(row) == 481 for row in r)
    return r


def reserve(i):
    if i < 13*16:
        return (155 + 2*270 + 2*114)*UNIT
    if i < 19*16:
        return (155 + 2*114)*UNIT
    if i < 20*16:
        return 2*114*UNIT
    return 0


def angles(q, f, r):
    # Lower tangent slack as in 062h.
    def slack(h, j):
        i = 16*h
        z = j if j >= i else j+1
        e = 1 if z >= i else -1
        return max(0, q[i]-2-q[z]+abs(z-i)*(q[i+e]-q[i]-2))

    # Each long gap is charged at four comparisons. Its two possible
    # neighbours need reserves. A short gap needs at most one reserve.
    long = [(slack(45, i)-2*reserve(i))//4 + 5*(i-45*16)*UNIT//16
            for i in range(N)]
    short = [slack(30, i)-reserve(i) for i in range(N)]
    assert min(long) >= -3*UNIT
    assert min(short) >= 0
    pair = [[min(114*UNIT, 1000*x) for x in row] for row in r]
    bins = [min(480, i//2) for i in range(N)]
    assert not any(pair[480]) and all(row[480] == 0 for row in pair)

    # Symmetric comparison of two long gaps. A comparison of a long and
    # a short gap is minimised over the long gap for each short bin.
    low = 10**12
    single = [10**12]*N
    for i, a in enumerate(bins):
        for j, b in enumerate(bins):
            w = pair[a][b]
            low = min(low, long[i] + long[j] + w + pair[b][a])
            old = 1000*f[a][b] if i >= 10*16 and j < 60*16 else 0
            single[j] = min(single[j], long[i] + min(270*UNIT, old+w))
    print("Long-long minimum", low)
    assert low >= 2*50*UNIT

    # The same three-gap bin sum and corner test as in 062h.
    rows = [[s+k*v for s, v in zip(short, single)] for k in range(5)]

    @lru_cache(None)
    def minimum(a, b, c):
        rem = [min(rows[c][max(0,N-2-i):N+1-i]) for i in range(N+1)]
        return min(x + min(y+z for y, z in zip(rows[b], rem[i:]))
                   for i, x in enumerate(rows[a]))

    values = []
    for a, b, c, d in product((0,2), repeat=4):
        z = a+b, b+c, c+d
        if sum(z):
            values.append(minimum(*sorted(z))//sum(z))
    print("Per mixed comparison", min(values))
    assert min(values) >= 210*UNIT


def M(k):
    # 062h §3, for induced subgraphs of the high-degree rays.
    assert 8 <= k <= 30
    return (11*k*k + 469*k - 250)//312


def gain(es):
    out = []
    for h in range(12):
        p = 22 - sum(e-4 for e in es) - 2*h
        if p < 0:
            continue
        k = p+h+len(es)
        m = max(0, 4*p + 6*h - 2*M(k))
        z = max(0, m-2*p, 6*h-h*(h-1)//2-k)
        mixed = max(0, 2*p + m + 3*z - min(sum(es), len(es)*p))
        result = 38*(310+8*50) + (210-50)*mixed
        result += 3776*len(es) - 4*53*sum(es)
        out.append((result, p, h))
    print(f"Exceptions {es}", min(out))
    return min(out)[0]


def check(q, f):
    first = 38*2*q[720] + 22*3*q[480]
    assert first == 3032304295094
    a, b = 2*q[720], 3*q[480]
    assert 2*a-b-q[1440] >= 16155*UNIT
    assert 2*b-a-4*q[360] >= 3776*UNIT
    assert 3*b-2*a-5*q[288] >= 8558*UNIT
    r = tables()
    angles(q, f, r)
    base = 38*710
    assert base + 16155 - 3*710 - 4*212 >= 32420
    assert base + 3*(3776-7*212) >= 32420
    assert base + 8558 + 710 - 8*212 >= 32420
    assert base + 2*3776 - 8*212 >= 32420
    scores = [gain(e) for e in [(), (6,), (7,), (6,6), (6,7), (7,7)]]
    assert min(scores) == 32420
    mean = first - min(scores)*UNIT
    assert mean < 3*10**12
    print("Mean upper bound", mean)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    scratch = Path.home() / "tmp"
    scratch.mkdir(exist_ok=True)
    os.environ.update(TMPDIR=str(scratch), TMP=str(scratch), TEMP=str(scratch))
    change_label.new_integral()
    two_holes.run(check)
