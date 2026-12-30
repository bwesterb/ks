"""Run 047 end to end using only a C++20 compiler and Python 3."""
from collections import Counter
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

import compare

HERE = Path(__file__).resolve().parent


def run(stage, folder, data=b''):
    program = folder/stage
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20',
                    str(HERE/(stage+'.cpp')), '-o', str(program)], check=True)
    return subprocess.run([str(program)], input=data,
                          stdout=subprocess.PIPE, check=True).stdout


def sharpness():
    example = HERE.parent/'single-centre/equality.py'
    runpy.run_path(str(example))['conway_kochen']()
    coords = HERE.parents[1]/'experiments/local-minimality/ck31.txt'
    _, *lines = coords.read_text().splitlines()
    assert sum(all(list(map(int, row.split()))[::2]) for row in lines) == 12


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    sharpness()
    with tempfile.TemporaryDirectory() as work:
        graphs = run('generate', Path(work))
        counts = Counter(line[0]-63 for line in graphs.splitlines())
        assert [counts[i] for i in range(2, 12)] == [
            1, 2, 4, 10, 26, 73, 234, 879, 3839, 20112]
        rows = run('relations', Path(work), graphs).decode('ascii').splitlines()
        results = Counter(compare.contradiction(row) for row in rows)
        print("Exact log contradictions", dict(results))
        assert results == {"linear": 567, "comparison": 7}


if __name__ == '__main__':
    main()
