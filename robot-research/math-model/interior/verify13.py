"""Run 047c after 047 and 047b. Requires Python 3 and a C++20 compiler."""
from collections import Counter
import os
from pathlib import Path
import subprocess
import tempfile

import recover13
from verify12 import plane_graph

HERE = Path(__file__).resolve().parent


def classify(work):
    for name in ('generate', 'relations', 'logs13', 'planes'):
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20',
                        '-DKS_INTERIORS=13', HERE/(name+'.cpp'), '-o', work/name],
                       check=True)
    graphs = subprocess.check_output([work/'generate'])
    assert len(graphs) == 15*964358
    assert all(g[0] == 63+13 for g in graphs.splitlines())
    # Pipe about 5 GB of terminal records through the exact elimination.
    with tempfile.TemporaryFile() as output:
        with subprocess.Popen([work/'logs13'], stdin=subprocess.PIPE, stdout=output) as p:
            subprocess.run([work/'relations'], input=graphs, stdout=p.stdin, check=True)
            p.stdin.close()
            assert p.wait() == 0
        output.seek(0)
        data = output.read().decode('ascii').splitlines()
    assert len(data) == 455335
    return data


def check(work, data):
    with tempfile.TemporaryFile() as graph_file:
        for record in data:
            graph_file.write(plane_graph(record).encode('ascii'))
        graph_file.seek(0)
        passed = list(map(int, subprocess.check_output([work/'planes'],
                                                       stdin=graph_file).split()))
    print('Rows surviving intervals', passed)
    assert len(passed) == 11
    counts = Counter(recover13.identify(data[i]) for i in passed)
    assert counts == {'peres33': 2, 'ck31': 6, 'full34': 3}
    print('Cases', counts)
    recover13.extensions()


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        check(work, classify(work))


if __name__ == '__main__':
    main()
