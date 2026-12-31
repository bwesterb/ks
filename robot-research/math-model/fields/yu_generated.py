"""Run the generated-closure test of 049zh.

Optional positional arguments specify individual orders among 3, 4 and 5.
The default runs all three. No generated graph files are needed on input.
"""
from pathlib import Path
import contextlib
import io
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
    from yu_closed import L,old


def seed_data():
    rows=[" ".join(map(str,p)) for p in L]
    rows.extend(str(sum(1<<j for j,x in enumerate(L) if x in t)) for t in old)
    return ("\n".join(rows)+"\n").encode()


def main():
    orders=list(map(int,sys.argv[1:])) or [3,4,5]
    assert all(3<=n<=5 for n in orders)
    with tempfile.TemporaryDirectory() as work:
        base=Path(work)
        build=["g++","-std=c++20","-O3","-march=native",
               "-fsanitize=signed-integer-overflow",
               "-fno-sanitize-recover=all","-I",here.parent]
        gen=base/"graphs"
        subprocess.run(build+["-DKS_INTERIORS=11",here.parent/"interior/generate.cpp",
                              "-o",gen],check=True)
        words=subprocess.check_output([gen])
        assert len(words.splitlines())==25180
        for program in ["yu_generated","yu_labels"]:
            subprocess.run(build+[here/(program+".cpp"),"-o",base/program],check=True)
        stream=seed_data()+words
        for n in orders:
            print("Generated outside positions",n,flush=True)
            data=base/"palettes"
            with data.open("wb") as target:
                subprocess.run([base/"yu_generated",str(n)],input=stream,
                               stdout=target,check=True)
            subprocess.run([base/"yu_labels",data],input=words,check=True)


if __name__=="__main__":
    main()
