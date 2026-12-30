"""Run 041c with the deficit inequality added to the interval contractor."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
HEADER = HERE.parent / 'squared_intervals.hpp'

EXTRA = """// Q labels are 1,...,qcount. Label 0 is h.
            int sum = 0;
            for (int j=1; j<=qcount; ++j) sum += One - b[number(0,j)].hi;
            if (sum > One) return false;
            for (int j=1; j<=qcount; ++j) {
                Interval& a = b[number(0,j)];
                a.lo = std::max(a.lo, sum-One+a.hi);
            }
            """


def main():
    source = HEADER.read_text()
    marker = 'Wide w = width(b);'
    if source.count(marker) != 1:
        raise ValueError('Check the position of the extra contraction')
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)
        (path / 'omission_intervals.hpp').write_text(source.replace(marker, EXTRA+marker))
        out = path / 'check'
        subprocess.run(['g++', '-std=c++17', '-O3', '-march=native', '-I', work,
                        str(HERE / 'omissions.cpp'), '-o', str(out)], check=True)
        subprocess.run([str(out)], check=True)


if __name__ == '__main__':
    main()
