"""Replay 107zzm. Use Python 3 and a C++20 compiler with assertions."""
from argparse import ArgumentParser
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def main():
    parser = ArgumentParser()
    parser.add_argument("--compiler", default="g++")
    args = parser.parse_args()
    base = Path.home() / "tmp"
    base.mkdir(exist_ok=True)
    os.environ.update(TMPDIR=str(base), TMP=str(base), TEMP=str(base))
    with TemporaryDirectory(dir=base) as tmp:
        work = Path(tmp)
        src = (ROOT / "active-audit/classify.cpp").read_text()
        header = src[:src.index("// Geometry.")]
        header = header[:header.index("#ifdef KS_ENUM18")] + (
            "constexpr int active_limit = 24;\n") + header[header.index("using Graph"):]
        header += src[src.index("// Each key"):src.index("struct Generate {")]
        (work / "dense.hpp").write_text(header)
        dual = (HERE / "exceptional_bases.cpp").read_text()
        dual = dual[dual.index("// The graph adj"):dual.index("int isolated=")]
        (work / "dual.hpp").write_text(dual)
        run([args.compiler, "-std=c++20", "-O3", "-march=native", "-I", ROOT, "-I", work,
             HERE / "two_groups.cpp", "-o", work / "cover"], check=True)
        run([work / "cover"], check=True)


if __name__ == "__main__":
    main()
