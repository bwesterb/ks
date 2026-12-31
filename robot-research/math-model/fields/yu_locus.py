"""Bound the losses for each size of terminal palette, as in 049zo."""
from yu_generated import here, seed_data
from yu_closed import C, y
from yu_large import rational_triangles
from itertools import permutations, product, combinations
from pathlib import Path
import subprocess
import tempfile


def orbit_data():
    rot=[]
    for p,s in product(permutations(range(3)),product([1,-1],repeat=2)):
        def image(x):
            return y.norm(tuple(a*x[j] for a,j in zip((1,*s),p)))
        rot.append([C.index(image(x)) for x in C])
    values=[]
    for c in range(13):
        D=set()
        for subset in combinations(range(12),c):
            D.add(min(sum(1<<p[i] for i in subset) for p in rot))
        values.extend(sorted(D))
    assert len(values)==218
    return ("\n".join(map(str,values))+"\n").encode()


def main():
    with tempfile.TemporaryDirectory() as work:
        exe=Path(work)/"locus"
        subprocess.run(["g++","-std=c++20","-O3","-march=native",
                        "-fsanitize=signed-integer-overflow",
                        "-fno-sanitize-recover=all",here/"yu_locus.cpp",
                        "-o",exe],check=True)
        words=seed_data()+rational_triangles()+orbit_data()
        lines=subprocess.check_output([exe],input=words).splitlines()
        assert len(lines)==218
        stats=[[] for c in range(13)]
        for row in lines:
            loss,x,c,u,r,*s=map(int,row.split())
            assert c==x.bit_count() and loss<12
            stats[c].append((loss,u,r,sum(s)))
        print("c orbits min max nodes sets losses")
        for c,A in enumerate(stats):
            print(c,len(A),min(t[1] for t in A),max(t[1] for t in A),
                  sum(t[2] for t in A),sum(t[3] for t in A),max(t[0] for t in A))


if __name__=="__main__":
    main()
