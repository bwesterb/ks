"""Classify uncolourable sets of at most 33 rays in the thirteen planes.

See 049y. Supply the output of yu_seven.py as the sole positional argument.
"""
import argparse
from itertools import combinations
from pathlib import Path
import subprocess
import sys
import tempfile

import yu_next as nxt
import yu_peres as pp
import yu_quadrants as q


# Canonical representatives of the two integer 33-ray orbits,
# listing just the positions outside the thirteen poles.
A=((0,1,-2),(0,1,2),(0,2,-1),(0,2,1),
   (1,-2,-2),(1,-2,-1),(1,-2,0),(1,-2,1),
   (1,-1,-2),(1,0,-2),(1,0,2),(1,1,-2),(1,1,2),
   (2,-1,2),(2,0,-1),(2,0,1),(2,1,-1),(2,1,0),(2,1,1),(2,2,-1))
B=((0,1,-2),(0,1,2),(0,2,-1),(0,2,1),
   (1,-2,-1),(1,-2,0),(1,-2,1),(1,-1,-2),(1,-1,2),
   (1,1,-2),(1,1,2),(1,2,-1),(1,2,0),(1,2,1),
   (2,-1,-1),(2,-1,0),(2,-1,1),(2,1,-1),(2,1,0),(2,1,1))


def integer_check(V,edges,triples):
    assert len(set(V))==33
    H={x:{z for z in V if not q.dot(x,z)} for x in V}
    T=[set(t) for t in combinations(V,3)
       if all(z in H[x] for x,z in combinations(t,2))]
    assert sum(map(len,H.values()))==2*edges and len(T)==triples
    assert all(H[x]&set(q.Y) for x in V)

    def works(rows,available):
        if not rows:
            return True
        t=min((r&available for r in rows),key=len)
        return any(works([r for r in rows if x not in r],available-H[x])
                   for x in t)

    assert not works(T,set(V))
    assert all(works([r for r in T if x not in r],set(V)-{x}) for x in V)


def source():
    s=nxt.source()
    change=nxt.change
    s=change(s,"assert(order==32);","assert(order==33);")
    # At full Y and ten possible pairs, cover with four old choices,
    # retaining the 049u condition. Eleven pairs use it as before.
    s=change(s,"int steps=unknown==11?7:6;",
             "int steps=(unknown==11||(old==POLES&&unknown==10))?7:6;")
    # A branch with no admissible extension should exhaust the budget.
    # Record the positions. Also test ordinary colourability directly.
    s=change(s,"  assert(!live.empty());",r'''  if(live.empty()){
     assert(!rem);
     auto found=[](M){return true;};
     bool ok=h.colour(h.full,0,found);
     cerr<<"DEAD "<<old<<" "<<k<<" f "<<nf<<" "<<ok;
     for(int a:K){
       cerr<<"  ";for(I x:rays[a].a.x)cerr<<x<<",";
       for(I x:rays[a].b.x)cerr<<x<<",";
     }cerr<<endl;
     return;
  }''')
    return s


def check_log(log):
    integer_check(q.Y+A,78,17)
    integer_check(q.Y+B,76,20)
    first,second=set(q.y.orbit(A)),set(q.y.orbit(B))
    assert len(first)==24 and len(second)==3 and not first&second
    sets=set()
    count=0
    for line in log.splitlines():
        if not line.startswith("DEAD "):
            print(line,file=sys.stderr)
            continue
        count+=1
        a=line.split()
        assert a[1:4]==["8191","20","f"] and a[5]=="0"
        R=[tuple(map(int,t.rstrip(",").split(","))) for t in a[6:]]
        assert len(R)==20 and all(len(x)==6 and not any(x[3:]) for x in R)
        sets.add(tuple(sorted(x[:3] for x in R)))
    assert sets==first|second
    print("Terminal records",count,"integer orbits",len(first),len(second))


def run(path):
    pp.check(nxt.masks(path))
    with tempfile.TemporaryDirectory() as work:
        base=Path(work)
        src=base/"check.cpp"
        src.write_text(source())
        exe=base/"check"
        subprocess.run(["g++","-std=c++20","-O3","-march=native",
                        "-fsanitize=signed-integer-overflow",
                        "-fno-sanitize-recover=all",src,"-o",exe],check=True)
        data=subprocess.check_output([sys.executable,"-B",nxt.here/"yu_completion.py"])
        data+=Path(path).read_bytes()+b"\n"
        data+=subprocess.check_output([sys.executable,"-B",nxt.here/"yu_quadrants.py","--masks"])
        result=subprocess.run([exe,"33"],input=data,stderr=subprocess.PIPE)
        if result.returncode:
            print(result.stderr.decode()[-1500:],file=sys.stderr)
            result.check_returncode()
        check_log(result.stderr.decode())


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seven",nargs="?",help="output of yu_seven.py")
    parser.add_argument("--source",action="store_true")
    args=parser.parse_args()
    if args.source:
        print(source(),end="")
        return
    assert args.seven
    run(args.seven)


if __name__=="__main__":
    main()
