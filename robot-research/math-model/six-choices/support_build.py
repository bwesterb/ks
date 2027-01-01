"""097c. Build the support generator and its contact search."""
from pathlib import Path
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def build(work, cross=False):
    work.mkdir(parents=True, exist_ok=True)
    s = (HERE.parent/'small-cuts/three_separation.cpp').read_text()
    s = s[s.index('using Word='):s.index('uint64_t seen')]
    assert 'bool paths()' in s
    (work/'support_paths.hpp').write_text(s)
    flags = ['-DCROSS'] if cross else []
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-march=native',
                    '-I', work, '-I', HERE.parent, *flags, HERE/'support_frames.cpp',
                    '-o', work/'supports'], check=True)


if __name__ == '__main__':
    build(Path(sys.argv[1]).resolve(), '--cross' in sys.argv)
