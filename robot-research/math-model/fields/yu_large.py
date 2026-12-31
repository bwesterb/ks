"""Run the generated-closure test of 049zn on nine positions."""
from yu_generated import here, seed_data
from yu_closed import allF
from pathlib import Path
import subprocess
import sys
import tempfile


def rational_triangles():
    positions={tuple(sorted(x for x,w in T)) for d,T,_ in allF if d==1}
    assert len(positions)==88
    assert all(not any(w) for d,T,_ in allF if d==1 for x,w in T)
    rows=[str(len(positions))]
    rows.extend(" ".join(str(a) for v in T for a in v) for T in sorted(positions))
    return ("\n".join(rows)+"\n").encode()


def main():
    args=list(map(int,sys.argv[1:])) or [9]
    n=args[0]
    assert 2<=n<=11 and len(args)<=4
    with tempfile.TemporaryDirectory() as work:
        base=Path(work)
        build=["g++","-std=c++20","-O3","-march=native",
               "-fsanitize=signed-integer-overflow",
               "-fno-sanitize-recover=all","-I",here.parent]
        gen=base/"graphs"
        subprocess.run(build+[f"-DKS_INTERIORS={n}",here.parent/"interior/generate.cpp",
                              "-o",gen],check=True)
        words=subprocess.check_output([gen])
        exe=base/"large"
        subprocess.run(build+[here/"yu_large.cpp","-o",exe],check=True)
        stream=seed_data()+rational_triangles()+words
        subprocess.run([exe,*map(str,args)],input=stream,check=True)


if __name__=="__main__":
    main()
