"""107j. Adapt 097b to a seventh blocker and to flat systems."""
from itertools import combinations, permutations
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SIX = HERE.parent / "six-choices"
sys.path.insert(0, str(SIX))
from side_build import seven, solver

E = list(combinations(range(4), 2)) + [(0, 1)]


def actions():
    for p in permutations(range(4)):
        if sorted(p[:2]) == [0, 1]:
            a = [E.index(tuple(sorted((p[i], p[j])))) for i, j in E[:-1]] + [6]
            yield tuple(a)
            a[0], a[6] = a[6], a[0]
            yield tuple(a)


def words(sizes):
    acts = list(actions())
    stars = [tuple(i for i, e in enumerate(E) if j in e) for j in range(4)]
    pairs = [(h, i, j) for h, row in enumerate(stars)
             for i, j in combinations(row, 2) if E[i] != E[j]]
    assert len(pairs) == 16 and len(acts) == 8
    for size in sizes:
        for choices in combinations(pairs, size):
            blocks = sorted((i, j) for h, i, j in choices)
            if any(sorted(tuple(sorted((a[x], a[y]))) for x, y in blocks) < blocks for a in acts):
                continue
            yield [(h, (1 << i) | (1 << j)) for h, i, j in choices]


def source(wide):
    s = (SIX / "side_frames.cpp").read_text()

    def change(a, b):
        nonlocal s
        assert a in s, a
        s = s.replace(a, b)

    change("0,0,0,1,1,2", "0,0,0,1,1,2,0")
    change("1,2,3,2,3,3", "1,2,3,2,3,3,1")
    change("mincount[7]", "mincount[8]")
    change("[6]", "[7]")
    change("a[4]{},b[4]{}", "a[6]{},b[6]{}")
    change("e<6", "e<7")
    change("e==6", "e==7")
    change("e=5", "e=6")
    change("int N=n+9+q;", "int N=n+10+q;")
    change("kold=n+6", "kold=n+7")
    change("ax[i]+1>T-10", "ax[i]>1")
    change("max(m.size,1)+h;t<=min({T-10,6,", "max(m.size,(e==0||e==6)?1-h:1)+h;t<=min({2,")
    change("if(e==7){if(cnt==T-1)emit(q);return;}",
           "if(e==7){if(cnt==T-1&&r[0]+r[6]>old[0]+old[6])emit(q);return;}")
    change("if(triple&&T==12)continue;", "if(triple)continue;")
    change("&&words==351", "&&words>0")
    if not wide:
        change("N<26||N>30||n<15", "N!=29||n<15")
    change("if(2*T+7-excess-6>30 || 2*T+7-excess<26)continue;",
           "if(excess<2*T-25 || excess>2*T-18)continue;" if wide else "if(excess<2 || excess>5)continue;")
    change("assert(12<=T&&T<=20);", "assert(12<=T&&T<=15);" if wide else "assert(T==13);")
    return s


def build(work, wide):
    work.mkdir(parents=True, exist_ok=True)
    (work / "seven.cpp").write_text(source(wide))
    with (work / "words").open("w") as file:
        count = 0
        for w in words(range(13) if wide else range(1, 6)):
            count += 1
            print(len(w), *(i for u in w for i in u), file=file)
        assert count == (8906 if wide else 997)
    subprocess.run([os.environ.get("CXX", "g++"), "-std=c++20", "-O3", "-march=native",
                    "-fsanitize=undefined", "-fno-sanitize-recover=all",
                    work / "seven.cpp", "-o", work / "sides"], check=True)
    seven.source = solver
    for t in (range(12, 16) if wide else [13]):
        seven.build(work, t)


if __name__ == "__main__":
    assert sys.argv[2:] in ([], ["--through30"])
    build(Path(sys.argv[1]).resolve(), bool(sys.argv[2:]))
