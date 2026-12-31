"""The order-32 projection search and the twelve-pair exception, see 049w."""
import argparse
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import subprocess
import sys
import tempfile

import yu_quadrants as q

here=Path(__file__).resolve().parent


def change(s,a,b):
    assert s.count(a)==1, a
    return s.replace(a,b)


def source():
    # Keep the 049v search and read the CK positions from its common input.
    s=(here/"yu_planes.cpp").read_text()
    s=change(s,"M old;int budget,depth;","M old;int budget,depth,order;I ckstop,masks_used;")
    s=change(s,"void read_data(){","set<Set> patterns;\nvoid read_data(){")
    s=change(s,"    // Skip the six full-pole witnesses carried by the common stream.\n","")
    s=change(s,"""    for(int i=0;i<18*z;++i){
        V x;x.read();
    }""","""    while(z--){
        Set k;
        for(int i=0;i<18;++i){
            V x;x.read();
            k.push_back(index_of({x,{}}));
        }
        sort(k.begin(),k.end());patterns.insert(k);
    }
    assert(patterns.size()==6);""")
    s=change(s,"  Graph h(K);","""  if(old==POLES&&k>=18)for(auto& t:patterns)if(incl(t,K)){++ckstop;return;}
  Graph h(K);""")
    # At the only states with room for twelve pairs, they are treated
    # separately. The projection search covers up to eleven actual pairs.
    s=change(s,"  assert(unknown<=11);","""  if(unknown==12){assert((popcount(old)==8||popcount(old)==9)&&K.empty());unknown=11;++masks_used;}
  assert(unknown<=11);""")
    s=change(s,"    assert((budget-int(K.size()))/2<=11);","    assert((budget-int(K.size()))/2<=12);")
    s=change(s,"budget=31-popcount(old)","budget=order-popcount(old)")
    s=change(s,"int main(){","""int main(int argc,char** argv){
    assert(argc==2);order=atoi(argv[1]);assert(order==32);""")
    s=change(s,"for(int r=0;r<13;++r)","for(int r=13;r>=0;--r)")
    s=change(s,'    cerr<<"upper limits"', '''    cerr<<"ck "<<ckstop<<" capped "<<masks_used<<endl;
    cerr<<"upper limits"''')
    return s


def masks(path):
    bad=list(map(int,Path(path).read_text().split()))
    assert len(bad)==len(set(bad))==103
    return bad


def avoids(P,S,bad):
    a=q.mask(set(P)-S)
    return all(x&~a for x in bad)


@lru_cache(maxsize=None)
def invariant(A,forced=None):
    """Choose compatible quadrants at the active pair poles only.
    An optional forced C may also need to be respected."""
    def choices(p,done):
        return [I for I in q.possible[p]
                if all(not q.dot(p,r) or q.compatible(I,J) for r,J in done)
                and (forced is None or q.place(forced,p,I))]

    def visit(left,done):
        if not left:
            return True
        _,p,L=min((len(T),p,T) for p in left for T in [choices(p,done)])
        return any(visit(left-{p},done+[(p,I)]) for I in L)

    return visit(set(A),[])


def twelve(P,bad,C=None):
    """Residual multisets after using 049r, 049u and 049t."""
    U=q.supports(C) if C else set()
    seats=list(q.seeds(P))
    applicable=[S for S in seats if not U or S&U]
    limits=[12-(7 if avoids(P,S,bad) else 6) for S in applicable]

    def visit(prefix,counts):
        if len(prefix)==12:
            yield tuple(P[i] for i in prefix)
            return
        for i in range(prefix[-1] if prefix else 0,len(P)):
            new=[t+int(P[i] in S) for t,S in zip(counts,applicable)]
            if all(a<b for a,b in zip(new,limits)):
                yield from visit(prefix+(i,),new)

    count=0
    residual=[]
    for T in visit((),[0]*len(limits)):
        count+=1
        if not any(invariant(frozenset(T)-S,None if S&U else C) for S in seats):
            residual.append(T)
    return count,residual


def shapes(n):
    for P in combinations(q.Y,n):
        if P==q.least(P) and not q.safe_masks(P):
            yield P


def check_twelve(bad):
    table=[]
    for P in shapes(8):
        count,left=twelve(P,bad)
        assert not left
        table.append((q.mask(P),count))
    print("Eight poles, twelve pairs",table,file=sys.stderr)
    assert sorted(b for _,b in table)==[0,1,5,5]


def run(order,cpp,path):
    with tempfile.TemporaryDirectory() as work:
        base=Path(work)
        source_file=base/"check.cpp"
        source_file.write_text(cpp)
        exe=base/"check"
        subprocess.run(["g++","-std=c++20","-O3","-march=native",
                        "-fsanitize=signed-integer-overflow",
                        "-fno-sanitize-recover=all",source_file,"-o",exe],check=True)
        data=subprocess.check_output([sys.executable,"-B",here/"yu_completion.py"])
        data+=Path(path).read_bytes()+b"\n"
        data+=subprocess.check_output([sys.executable,"-B",here/"yu_quadrants.py","--masks"])
        subprocess.run([exe,str(order)],input=data,check=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seven",nargs="?",help="output of yu_seven.py")
    parser.add_argument("--source",action="store_true")
    parser.add_argument("--twelve-only",action="store_true")
    args=parser.parse_args()
    if args.source:
        print(source(),end="")
        return
    assert args.seven
    check_twelve(masks(args.seven))
    if not args.twelve_only:
        run(32,source(),args.seven)


if __name__=="__main__":
    main()
