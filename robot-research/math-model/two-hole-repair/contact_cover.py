"""Replay 107zzi with a C++20 compiler and assertions."""
from argparse import ArgumentParser
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def build(work, cxx):
    # Reuse the graph relabelling code of 028b with capacity 24.
    src = (ROOT / "active-audit/classify.cpp").read_text()
    header = src[:src.index("// Geometry.")]
    header = header[:header.index("#ifdef KS_ENUM18")] + (
        "constexpr int active_limit = 24;\n") + header[header.index("using Graph"):]
    header += src[src.index("// Each key"):src.index("struct Generate {")]
    (work / "dense.hpp").write_text(header)
    run([cxx, "-std=c++20", "-O3", "-march=native", "-I", ROOT, "-I", work,
         HERE / "contact_cover.cpp", "-o", work / "cover"], check=True)


def main():
    parser = ArgumentParser()
    parser.add_argument("--compiler", default="g++")
    parser.add_argument("--groups", type=int, choices=[2, 3, 4], default=3,
                        help="number of active exceptional bases")
    args = parser.parse_args()
    base = Path.home() / "tmp"
    base.mkdir(exist_ok=True)
    os.environ.update(TMPDIR=str(base), TMP=str(base), TEMP=str(base))
    with TemporaryDirectory(dir=base) as tmp:
        work = Path(tmp)
        build(work, args.compiler)
        for t, e, r in [(14, 4, 1), (15, 4, 2), (15, 4, 1),
                        (14, 3, 1), (15, 3, 2), (15, 3, 1), (15, 2, 1)]:
            if args.groups == e:
                run([work / "cover", str(t), str(e), str(r)], check=True)


if __name__ == "__main__":
    assert __debug__
    main()
