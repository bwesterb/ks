"""Two passes for the anchored position test of 049zt."""
from yu_generated import here, seed_data
from yu_large import rational_triangles
from yu_locus import orbit_data
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    job=sys.argv[1]
    assert job in ("walk","marks")
    counts=list(map(int,sys.argv[2:])) or (range(4,9) if job=="walk" else [4,5])
    with tempfile.TemporaryDirectory() as work:
        exe=Path(work)/job
        build=["g++","-std=c++20","-O3","-march=native",
               "-fsanitize=signed-integer-overflow",
               "-fno-sanitize-recover=all"]
        if job=="marks":
            build.append("-DKS_STAR_MARKS")
        orbits=orbit_data()
        words=seed_data()+rational_triangles()+orbits
        for flag in ([],["-DKS_COVERED_MARK"]):
            subprocess.run(build+flag+[here/"yu_fixed_slot.cpp","-o",exe],check=True)
            for c in counts:
                output=subprocess.check_output([exe,str(c)],input=words).splitlines()
                assert len(output)==sum(int(x).bit_count()==c for x in orbits.splitlines())
                print("covered" if flag else "direct",output[-1].decode(),flush=True)


if __name__=="__main__":
    main()
