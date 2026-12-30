"""Reproduce the two stages in 041d using a temporary interval header."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
HEADER = HERE.parent / 'squared_intervals.hpp'

EXTRA = """// 0 and 1 are the terminals. n-1 is their unit bisector.
        b[number(0,1)].lo = One/2;
        for (int j=0; j<2; ++j)
            b[number(j,n-1)].lo = Wide(One)*8535/10000;
        for (int a=2; a<n-1; a+=3)
            if ((g[a]&bit(0)) && (g[a+1]&bit(1)))
                b[number(a+2,n-1)].lo = Wide(One)*8284/10000;
        """


def main():
    source = HEADER.read_text()
    marker = 'return exclude(b,depth,budget);'
    if source.count(marker) != 1:
        raise ValueError('Check the position of the initial bounds')
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)
        (path / 'bisector.hpp').write_text(source.replace(marker, EXTRA + marker))
        out = path / 'check'
        subprocess.run(['g++', '-std=c++17', '-O3', '-I', work,
                        str(HERE / 'five_loose.cpp'), '-o', str(out)], check=True)
        subprocess.run([str(out)], check=True)


if __name__ == '__main__':
    main()
