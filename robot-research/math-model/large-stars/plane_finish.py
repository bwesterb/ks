"""057zza. Replay the two small lists left at depth one."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from eleven_active import sixteen


def read(path,sizes):
    lines = iter(Path(path).read_text().splitlines())
    rows = []
    for n in sizes:
        assert next(lines) == f'size {n}'
        for line in lines:
            if line == f'complete {n}':
                break
            m,a,k,*g = map(int,line.split())
            assert m == n and 18 <= a <= 21 and k == len(g)
            rows.append(g)
        else:
            raise ValueError(f'Incomplete order {n}')
    assert next(lines,None) is None
    return rows


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    first,second = sys.argv[1:]
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d)/'check'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native',
                        '-std=c++20','-DKS_WIDE_INTERVALS',
                        sixteen.HERE/'filter.cpp','-o',exe],check=True)
        for rows in [read(first,[9,10,11,12]),read(second,[12])]:
            after = sixteen.survivors(exe,rows,8)
            print('input',len(rows),'after depth eight',len(after))
            assert not after


if __name__ == '__main__':
    main()
