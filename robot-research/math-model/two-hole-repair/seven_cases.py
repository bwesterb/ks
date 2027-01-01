"""107m. Seven choices, with either zero or one selected interior."""
import os
from pathlib import Path
import subprocess
import sys

from seven_blockers import SIX, seven, solver, source, words
import one_build


def change(s, before, after):
    assert before in s, before
    return s.replace(before, after)


def zero(t):
    if t >= 14:
        return solver()
    s = one_build.residual.source(True)
    line = "        int a=after(x,y),b=after(y,x);"
    return change(s, line, "        if(NT==12&&r[x]+r[y]>3)return false;\n" + line)


def forms(full):
    s = (SIX / "one_interior.py").read_text()
    for a, b in [
        ("t-9", "3"), ("repeat=6", "repeat=7"), ("repeat=5", "repeat=6"),
        ("range(6), 2", "range(6), 3"), ("t-11", "1"), ("R[5]", "R[6]"),
        ("((5,", "((6,"), ("+ (5,)", "+ (6,)"), ("range(5)", "range(6)"),
    ]:
        s = change(s, a, b)
    if not full:
        s = change(s, "            # Every label", """            if sum(Q)>2 or any(q and m!=2 for q,m in zip(Q,R)):
                continue
            # Every label""")
        s = change(s, "if R[6] == 1 and -1 in old:",
                   "if any(i>=0 for i in old) or R[6] == 1 and -1 in old:")
    return s


def frames(full):
    s = (SIX / "one_frames.cpp").read_text()
    for a, b in [
        ("lab[6]", "lab[7]"), ("[5]", "[6]"), ("c<6", "c<7"), ("<5", "<6"),
        ("==5?", "==6?"), ("n+5", "n+6"), ("n0+8", "n0+9"),
        ("wt(v)<=T-10", "wt(v)<=2"), ("N0-p<=30", "N0-p==29"),
        ("N0-p<=26", "N0-p<=29"), ("N0-p-k<26", "N0-p-k<29"),
    ]:
        s = change(s, a, b)
    if not full:
        return change(s, "        int tri=0;", """        for(auto& f:B)if(r[f[0]]+r[f[1]]+r[f[2]]==6)return;
        int tri=0;""")
    s = change(s, "if(!z&&r[i]==T-10)", "if(!z&&r[i]==2)")
    return change(s, "        raw++;", """        raw++;
        int full=0,isolated=0;
        for(int i=0;i<T;i++){
            int d=wt(adj[i]);
            assert(d<=3);
            isolated+=!d;
            if(d!=3)continue;
            full++;
            int leaves=0;
            for(M t=adj[i];t;t&=t-1){
                int y=wt(adj[low(t)]);
                if(y==3)return;
                leaves+=y==1;
            }
            if(leaves<2)return;
        }
        if(!full||isolated>2)return;""")


def one(full):
    s = change(one_build.solver(13), "y<n+5", "y<n+6")
    if not full:
        return s
    s = change(s, "!z && r[x]==NT-10", "!z && r[x]==2")
    line = "        int a=after(x,y),b=after(y,x);"
    return change(s, line, """        if(r[x]==2&&r[y]==2&&(old[x]>2||old[y]>2||old[x]+old[y]>3))return false;
""" + line)


def build(root):
    flags = [os.environ.get("CXX", "g++"), "-O3", "-march=native", "-std=c++20"]
    work = root / "zero"
    work.mkdir(parents=True, exist_ok=True)
    (work / "seven.cpp").write_text(source(True))
    with (work / "words").open("w") as file:
        count = 0
        for w in words(range(13)):
            count += 1
            print(len(w), *(i for u in w for i in u), file=file)
        assert count == 8906
    subprocess.run(flags + ["-fsanitize=undefined", "-fno-sanitize-recover=all",
                            work / "seven.cpp", "-o", work / "gen"], check=True)
    for t in range(12, 16):
        seven.source = lambda: zero(t)
        seven.build(work, t)
    for full in [False, True]:
        work = root / ("full" if full else "paths")
        work.mkdir(parents=True, exist_ok=True)
        (work / "forms.py").write_text(forms(full))
        (work / "frames.cpp").write_text(frames(full))
        subprocess.run(flags + ["-DNT=13", work / "frames.cpp", "-o", work / "gen"], check=True)
        seven.source = lambda: one(full)
        seven.build(work, 13)


if __name__ == "__main__":
    build(Path(sys.argv[1]).resolve())
