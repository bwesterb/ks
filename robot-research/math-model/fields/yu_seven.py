"""Generate and solve the seven-pair test in 049u.

Print the 103 pole masks. --generator and --source print the two C++
sources for inspection. Use the same graph routines as 047 and the same
quadratic tests as 049r.
"""
from pathlib import Path
import subprocess
import sys
import tempfile
from collections import Counter

import yu_quadrants as q

here=Path(__file__).resolve().parent


def change(s,a,b):
    assert s.count(a)==1, a
    return s.replace(a,b)


def generator():
    s=(here.parent/"interior/generate.cpp").read_text()
    s=change(s,"#define KS_INTERIORS 11","#define KS_INTERIORS 14")
    s=change(s,"s&common[i]","s&(common[i]|g[i])")
    s=change(s,"if(popcount(g[i])+neighbour<d",
             "if(popcount(g[i])+neighbour<d || popcount(g[i])+neighbour+Limit-n<2")
    return s


def solver():
    # Keep the vector arithmetic and poles. Graphs have order fourteen
    # here, so use the graph6 reader without the order-twelve CSP data.
    h=(here/"ck_boundary.cpp").read_text()
    h=h[h.index("#include"):h.index("m edges[k]")]
    h=change(h,"const int G=12;", "const int G=14;")
    h+="""
using graph=array<m,G>;
graph g;
int n;
m U;
void prepare(string line){
 n=line[0]-63;assert(n==G);
 U=bit(n)-1;g={};
 int u=0;
 for(int i=0;i<n;++i)for(int j=0;j<i;j++){
   if(((line[1+u/6]-63)>>(5-u%6))&1)g[i]|=bit(j),g[j]|=bit(i);
   u++;
 }
}
"""
    s=(here/"yu_pairs.cpp").read_text()
    s=s[s.index("using z=__int128;"):]
    s=s.replace("[12]","[G]").replace("[7]","[8]")
    s=s[:s.index(" assert(irrational&&")]+"""
 m poles=0;
 for(int i=0;i<n;i++)poles|=bit(y[i]);
 cout<<poles<<"\\n";
}
""" + s[s.index("void place(m seen)"):]
    s=s[:s.index(" for(int t=1;t<=6;t++)")]+"""
 int a=7;
 cerr<<"H "<<ng[a]<<" matchings "<<nm[a]<<" labels "<<nt[a]
     <<" conic "<<al[a]<<" rank1 "<<ir[a]<<" masks "<<pro[a]<<"\\n";
 assert(fr[a]==0&&pro[a]==558);
}
"""
    return h+s


def command(base,name,source):
    cpp=base/(name+".cpp")
    cpp.write_text(source)
    binary=base/name
    subprocess.run(["g++","-std=c++20","-O3","-march=native",
                    "-fsanitize=signed-integer-overflow",
                    "-fno-sanitize-recover=all",cpp,"-o",binary],check=True)
    return [binary]


def main():
    if sys.argv[1:]==["--generator"]:
        print(generator())
        return
    if sys.argv[1:]==["--source"]:
        print(solver())
        return
    assert len(sys.argv)==1
    with tempfile.TemporaryDirectory() as work:
        base=Path(work)
        words=subprocess.check_output(command(base,"graphs",generator()))
        assert len(words.splitlines())==99855
        raw=subprocess.check_output(command(base,"seven",solver()),input=words)
    assert len(raw.split())==558
    masks=set()
    for word in raw.split():
        a=int(word)
        P=[x for i,x in enumerate(q.Y) if a>>i&1]
        for f in q.actions:
            masks.add(q.mask(f[x] for x in P))
    assert Counter(m.bit_count() for m in masks)=={5:3,6:28,7:72}
    bodies=q.mask(q.bodies)
    assert all(m.bit_count()>=6 or m&bodies==bodies for m in masks)
    print(*sorted(masks))


if __name__=="__main__":
    main()
