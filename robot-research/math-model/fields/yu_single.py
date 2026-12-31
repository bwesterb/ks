"""Verify the unsupported-outsider search of 049zc.

The default verifies all ten stages. Two numbers give a half-open range
of stages. The --source option prints the expanded checker.
"""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent


def source():
    standard=(here/"yu_completion.cpp").read_text().split("long long dead[")[0]
    extra=(here/"yu_single.inc").read_text()
    field,body=extra.split("// Common graph and projection code goes here.\n")
    return (standard[:standard.index("struct R {")]+field+
            standard[standard.index("using Set = vector<int>;"):]+body)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source",action="store_true")
    parser.add_argument("first",nargs="?",type=int,default=0)
    parser.add_argument("end",nargs="?",type=int,default=10)
    args=parser.parse_args()
    if args.source:
        print(source(),end="")
        return
    with tempfile.TemporaryDirectory() as work:
        base=Path(work)
        path=base/"single.cpp"
        path.write_text(source())
        exe=base/"single"
        subprocess.run(["g++","-std=c++20","-O3","-march=native",
                        "-fsanitize=signed-integer-overflow",
                        "-fno-sanitize-recover=all",path,"-o",exe],check=True)
        data=subprocess.check_output([sys.executable,"-B",here/"yu_completion.py"])
        subprocess.run([exe,str(args.first),str(args.end)],input=data,check=True)


if __name__=="__main__":
    main()
