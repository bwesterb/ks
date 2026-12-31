"""Run the two orientation tests of 049zu and the final triangle tests of 049zv."""
from pathlib import Path
import subprocess
import sys
import tempfile

from yu_generated import here, seed_data
from yu_large import rational_triangles
from yu_locus import orbit_data


def main():
    job = sys.argv[1]
    assert job in ("walk", "forced", "contact")
    counts = list(map(int, sys.argv[2:])) or (range(4, 9) if job == "walk" else [4, 5])
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/job
        build = ["g++", "-std=c++20", "-O3", "-march=native",
                 "-fsanitize=signed-integer-overflow",
                 "-fno-sanitize-recover=all"]
        if job == "forced":
            build.append("-DKS_SLOT_MARKS")
        src = "yu_forced_support.cpp" if job == "contact" else "yu_two_choices.cpp"
        subprocess.run(build + [here/src, "-o", exe], check=True)
        orbits = orbit_data()
        words = seed_data() + rational_triangles() + orbits
        for c in counts:
            output = subprocess.check_output([exe, str(c)], input=words).splitlines()
            assert len(output) == sum(int(x).bit_count() == c for x in orbits.splitlines())
            final = output[-1].decode()
            if job == "contact":
                assert int(final.split()[12]) == 0
            print(job, final, flush=True)


if __name__ == "__main__":
    main()
