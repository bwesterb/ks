"""Replay 107zzl. Use Python 3 and a C++20 compiler with assertions."""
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
    parser.add_argument("--groups", type=int, choices=[3, 4])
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
        run([args.compiler, "-std=c++20", "-O3", "-march=native", "-I", ROOT, "-I", work,
             HERE / "exceptional_bases.cpp", "-o", work / "cover"], check=True)
        for e in (4, 3):
            if args.groups in (None, e):
                run([work / "cover", str(e)], check=True)


if __name__ == "__main__":
    main()
