"""Run 049zx (one outside basis) and 049zy (a final further basis)."""
from pathlib import Path
import subprocess
import sys
import tempfile

from yu_generated import here, seed_data
from yu_large import rational_triangles
from yu_locus import orbit_data


def main():
    job = sys.argv[1]
    assert job in ("walk", "forced")
    counts = list(map(int, sys.argv[2:])) or (range(4, 9) if job == "walk" else [4, 5])
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/job
        build = ["g++", "-std=c++20", "-O3", "-march=native",
                 "-fsanitize=signed-integer-overflow", "-fno-sanitize-recover=all"]
        src = "yu_forced_pair.cpp" if job == "forced" else "yu_double_slot.cpp"
        subprocess.run(build + [here/src, "-o", exe], check=True)
        orbits = orbit_data()
        words = seed_data() + rational_triangles() + orbits
        for c in counts:
            for variant in ([1, 2] if job == "forced" else [0]):
                output = subprocess.check_output(
                    [exe, str(c), "-1", str(variant)], input=words).splitlines()
                assert len(output) == sum(int(x).bit_count() == c for x in orbits.splitlines())
                final = output[-1].decode()
                if job == "forced":
                    assert int(final.split()[9]) == 0
                print(job, variant, final, flush=True)


if __name__ == "__main__":
    main()
