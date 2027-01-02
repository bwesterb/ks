"""Replay 107zzq with the path signs of 057zzaf enlarged to order 28."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from two_groups import HERE, ROOT, setup


def main():
    with TemporaryDirectory(dir=setup()) as tmp:
        work = Path(tmp)
        src = (ROOT / "large-stars/real_path_signs.hpp").read_text()
        src = src.replace("[25]", "[28]").replace("320", "384")
        src = src.replace("uint64_t,5", "uint64_t,6").replace("int z=4", "int z=5")
        (work / "linear.hpp").write_text(src)
        run(["g++", "-O3", "-march=native", "-std=c++20", "-I", ROOT, "-I", work,
             HERE / "unique_miss.cpp", "-o", work / "unique"], check=True)
        run([work / "unique"], check=True)


if __name__ == "__main__":
    main()
