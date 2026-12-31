"""Run the active-position omission test. Defaults to sizes three through seven."""
from yu_generated import here, seed_data
from yu_closed import allF,L
from pathlib import Path
import subprocess
import sys
import tempfile


def rational_data():
    rows=sorted({tuple(L.index(v) for v in U) for d,T,U in allF if d==1})
    assert len(rows)==112
    words=[str(len(rows))]+[" ".join(map(str,t)) for t in rows]
    return ("\n".join(words)+"\n").encode()


def main():
    args=sys.argv[1:]
    core=args[:1]==["--core"]
    erase=args[:1]==["--delete"]
    bounds=range(7,9) if erase else range(6,9) if core else range(3,8)
    orders=list(map(int,args[core or erase:])) or list(bounds)
    assert all(n in bounds for n in orders)
    with tempfile.TemporaryDirectory() as work:
        base=Path(work)
        build=["g++","-std=c++20","-O3","-march=native",
               "-fsanitize=signed-integer-overflow",
               "-fno-sanitize-recover=all","-I",here.parent]
        gen=base/"graphs"
        subprocess.run(build+["-DKS_INTERIORS=8",here.parent/"interior/generate.cpp",
                              "-o",gen],check=True)
        words=subprocess.check_output([gen])
        exe=base/"active"
        subprocess.run(build+[here/"yu_active.cpp","-o",exe],check=True)
        stream=seed_data()+rational_data()+words
        for n in orders:
            print("Deletion test" if erase else "Core test" if core else "Active positions",n,flush=True)
            cmd=[exe,str(n)]+(args[:1] if core or erase else [])
            subprocess.run(cmd,input=stream,check=True)


if __name__=="__main__":
    main()
