"""Run the fourteen-interior classification. Use assertions and C++20."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import os
from pathlib import Path
import subprocess
import tempfile

import recover14
from verify12 import plane_graph

HERE = Path(__file__).resolve().parent
LIMITS = (9, 11, 13, 16, 30)
GRAPHS = (21, 636, 15824, 652155, 8114826)


def compile_all(work):
    # Adjust the word sizes and the input length in the 047c verifier.
    source = (HERE/'logs13.cpp').read_text()
    for old, new in [('constexpr int n = 13,', 'constexpr int n = 14,'),
                     ('s.size()<=24', 's.size()<=28'),
                     ('value>>78', 'value>>91'),
                     ('name.size()==14', 'name.size()==17')]:
        assert source.count(old) == 1
        source = source.replace(old, new)
    (work/'logs14.cpp').write_text(source)
    for name in ('generate', 'relations', 'logs14', 'planes'):
        path = (work if name == 'logs14' else HERE)/(name+'.cpp')
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++20',
                        '-DKS_INTERIORS=14', '-DKS_SIGNED_ORDERS',
                        path, '-o', work/name], check=True)


def divide(work, graphs):
    """Split the stream into five disjoint consecutive ranges of edge counts."""
    weight = bytes((t-63).bit_count() for t in range(256))
    sizes = Counter()
    part = [next((k for k in LIMITS if i <= k), None) for i in range(92)]
    with ExitStack() as stack:
        out = {k: stack.enter_context((work/f'part{k}').open('wb')) for k in LIMITS}
        for g in graphs:
            assert len(g) == 18 and g[0] == 63+14 and g[-1] == 10
            limit = part[sum(g[1:-1].translate(weight))]
            sizes[limit] += 1
            out[limit].write(g)
    assert tuple(sizes[k] for k in LIMITS) == GRAPHS


def check(work, records):
    with records.open('rb') as src:
        lines = subprocess.check_output([work/'logs14'], stdin=src).decode('ascii').splitlines()
    data = ''.join(plane_graph(s) for s in lines).encode('ascii')
    passed = list(map(int, subprocess.check_output([work/'planes'], input=data).split()))
    counts = Counter(recover14.identify(lines[i]) for i in passed)
    print(records.name, 'log survivors', len(lines), 'plane survivors', len(passed),
          'cases', counts, flush=True)
    return counts


def classify(work, limit):
    records = work/f'records{limit}'
    with (work/f'part{limit}').open('rb') as src, records.open('wb') as out:
        subprocess.run([work/'relations'], stdin=src, stdout=out, check=True)
    return check(work, records)


def run(work, jobs):
    compile_all(work)
    with subprocess.Popen([work/'generate'], stdout=subprocess.PIPE) as producer:
        divide(work, producer.stdout)
        assert producer.wait() == 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = [pool.submit(classify, work, k) for k in reversed(LIMITS)]
        counts = sum((f.result() for f in futures), Counter())
    print('All cases', counts)
    assert counts == {'ck31': 180, 'peres33': 72, 'I34': 18, 'I33': 2, 'other13': 2}
    recover14.verify_examples()


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1, choices=range(1, 6))
    with tempfile.TemporaryDirectory() as folder:
        run(Path(folder), parser.parse_args().jobs)
