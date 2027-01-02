"""107t. Adapt the alternating path tests to order 31."""
import os
from pathlib import Path
import subprocess
import sys

import alternating
from alternating import HERE, seven


def generator():
    s = (HERE / "alternating.cpp").read_text()
    for a, b in (
            ("T-10", "T-9"), ("T-9+old", "T-6+old"), (">T-8", ">T-5"),
            ("R-count[i]<6", "R-count[i]<5"), ("T-(T>=14?7:6)", "T-4"),
            ("N=26;N<=30", "N=31;N<=31"), ("s=7;s<=", "s=6;s<="), ("m<3", "m<4"), ("R<9", "R<8"),
            ("stream=argc>=3", "stream=argc>=3&&string(argv[2])!=\"count\"")):
        assert a in s, a
        s = s.replace(a, b)
    return s


def source():
    s = alternating.source()

    def replace(key, text):
        nonlocal s
        assert s.count(key) == 1, key
        s = s.replace(key, text)

    # Five untouched bases are possible. Nine residual bases are possible too.
    s = s.replace("[30]", "[31]")
    replace("N<=30", "N==31")
    replace("W=4", "W=6")
    replace("r[x]<=NT-10", "r[x]<=NT-9")
    replace("r[x]+r[y]>NT-9", "r[x]+r[y]>NT-6")
    replace("NT-6-r[x]", "NT-5-r[x]")
    replace("u[i]<6", "u[i]<5")
    replace("        for(auto u=adj[y]&tens;u;u&=u-1){",
            "        if(adj[y]&high)return true;\n        for(auto u=adj[y]&tens;u;u&=u-1){")
    replace("N-20-(r[x]==NT-10)", "N-20-(r[x]==NT-9)")
    replace("if(!z && r[x]==NT-10)need[x]=2;",
            "if(!z && (r[x]==NT-9||(r[x]==NT-10&&r[x]>=2)))need[x]=2;")
    replace("if(r[x]==NT-10){\n                tens|=rbit(x);",
            "if(r[x]>=NT-10){\n                if(r[x]==NT-10)tens|=rbit(x);")
    replace("if(r[x]==NT-10 && popcount(U)<=25 && popcount(H)<2)return false;",
            """if(r[x]>=NT-10 && popcount(U)<=26 && popcount(H)<2)return false;
            if(r[x]==NT-9 && (popcount(U)<23||popcount(U&~H)<20))return false;""")
    # At five untouched bases their union has size at least thirteen.
    line = "        for(const auto& B:context){"
    replace(line, r"""        for(int x=0;x<N;x++)if(r[x]+k[x]>=NT-5){
            RaySet hits=0;
            for(RaySet a=adj[x];a;a&=a-1)hits|=homes[countr_zero(a)];
            if(popcount(hits)<NT-5)continue;
            RaySet p=0;
            for(RaySet a=(rbit(NT)-1)&~hits;a;a&=a-1)p|=bases[countr_zero(a)];
            if(popcount(p)<13)return false;
        }
""" + line)
    # At most one extra occurrence of a repeated horizontal among nine bases.
    replace("        if(a>cap[x]||b>cap[y]||a+b>NT-4)return false;",
            """        if(a>cap[x]||b>cap[y]||a+b>NT-4)return false;
        for(int i:{x,y})if(r[i]==NT-9){
            int extra=k0[i]-old[i]+r[x+y-i]-1;
            for(RaySet p=added[i];p;p&=p-1)extra+=r[countr_zero(p)]-1;
            if(extra>1)return false;
        }""")
    return s


def build(work, sizes):
    work.mkdir(parents=True, exist_ok=True)
    (work / "induced31.cpp").write_text(generator())
    subprocess.run([os.environ.get("CXX", "g++"), "-std=c++20", "-O3", "-march=native",
                    work / "induced31.cpp", "-o", work / "alt"], check=True)
    seven.source = source
    for t in sizes:
        assert 11 <= t <= 19
        seven.build(work, t)


if __name__ == "__main__":
    build(Path(sys.argv[1]).resolve(), map(int, sys.argv[2:]))
