"""Run the common-centre case of 049zzc."""
from pathlib import Path
import subprocess
import sys
import tempfile

from yu_generated import here, seed_data
from yu_large import rational_triangles
from yu_locus import orbit_data


def main():
    counts = list(map(int, sys.argv[1:])) or range(4, 9)
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/'star'
        build = ["g++", "-std=c++20", "-O3", "-march=native",
                 "-fsanitize=signed-integer-overflow",
                 "-fno-sanitize-recover=all"]
        src = "yu_common_star.cpp"
        subprocess.run(build + [here/src, "-o", exe], check=True)
        orbits = orbit_data()
        words = seed_data() + rational_triangles() + orbits
        for c in counts:
            output = subprocess.check_output([exe, str(c)], input=words).splitlines()
            assert len(output) == sum(int(x).bit_count() == c for x in orbits.splitlines())
            final = output[-1].decode()
            assert int(final.split()[15]) == 0
            print(final, flush=True)


if __name__ == "__main__":
    main()
