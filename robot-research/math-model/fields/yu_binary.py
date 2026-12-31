"""Sharp transversal test for overlapping pairs at 25 poles, as in 049zp."""
from yu_generated import here, seed_data
from yu_closed import C, Y, y
from itertools import permutations, product, combinations
from pathlib import Path
import subprocess
import tempfile


Z=list(Y)+list(C)
S=[set(v for i,v in enumerate(Z) if s>>i&1)
   for s in map(int,seed_data().split()[75:])]
assert len(S)==24


def example():
    L=[(5,1,2),(5,-2,1),(1,1,4),(1,-5,4),
       (4,-7,-1),(1,0,4),(3,-1,-2),(2,2,-1),
       (0,1,2),(0,2,-1),(4,0,-1),(1,1,-3)]
    assert len(set(L))==12 and not set(L)&set(Z)
    assert all(v==y.norm(v) for v in L)
    E={(i,j) for i,j in combinations(range(12),2) if not y.dot(L[i],L[j])}
    M={(0,9),(1,8),(2,7),(3,6),(4,11),(5,10),(8,9)}
    assert E==M|{(4,5),(0,11),(1,11),(7,8),(6,9),(2,10),(3,10)}
    P={y.perp(L[i],L[j]) for i,j in M}
    assert P<=set(Z)-S[0]
    assert all(y.dot(v,p) for v in L for p in (set(Y)|P)&S[0])
    assert not any(all((t>>i&1)+(t>>j&1)<=1 for i,j in E) and
                   all((t>>i&1)+(t>>j&1)==1 for i,j in M) for t in range(4096))


def minimal(poles):
    G=[]
    for p,s in product(permutations(range(3)),product([1,-1],repeat=2)):
        def image(x):
            return y.norm(tuple(a*x[j] for a,j in zip((1,*s),p)))
        G.append([Z.index(image(x)) for x in Z])
    masks={sum(1<<j for i,j in enumerate(g) if t>>i&1)
           for t in poles for g in G}
    out=[t for t in poles if not any(w!=t and w&t==w for w in masks)]
    print("minimal",*out)
    assert out==[50436,51968,54528,205056,208900,418048,631040,2899972]


def main():
    example()
    with tempfile.TemporaryDirectory() as work:
        base=Path(work)
        build=["g++","-std=c++20","-O3","-march=native",
               "-fsanitize=signed-integer-overflow",
               "-fno-sanitize-recover=all","-I",here.parent]
        gen=base/"graphs"
        subprocess.run(build+["-DKS_INTERIORS=11",here.parent/"interior/generate.cpp",
                              "-o",gen],check=True)
        words=subprocess.check_output([gen])
        exe=base/"binary"
        subprocess.run(build+[here/"yu_binary.cpp","-o",exe],check=True)
        output=subprocess.check_output([exe],input=seed_data()+words).decode()
        print(output,end="")
        minimal(list(map(int,output.split("poles ")[1].split())))


if __name__=="__main__":
    main()
