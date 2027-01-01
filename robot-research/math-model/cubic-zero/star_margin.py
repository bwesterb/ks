"""091l. Cover an ordered maximum and two further real frames."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from enclosures import S, cos, pi

N,Q = 2048,1<<20


def table():
    yield Q,Q
    for j in range(1,N):
        t = cos(pi*j/(2*N))
        yield max(0,t.lo*Q//S), min(Q,-(-t.hi*Q//S))
    yield 0,0


def run():
    data = ''.join(f'{l} {h}\n' for l,h in table())
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/'check'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-march=native',
                        '-std=c++20',HERE/'star_margin.cpp','-o',exe],check=True)
        subprocess.run([exe],input=data,text=True,check=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run()
