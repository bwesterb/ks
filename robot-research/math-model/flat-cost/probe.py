"""Reproduce the clipped split-leaf measurements with a local results archive."""
from collections import Counter
import csv
from functools import cache
from pathlib import Path
import os
import random
import re
import resource
import subprocess
import sys


ROOT = Path(os.environ.get('KS_RESULTS', '~/ks-results')).expanduser()
PROGRAM = ROOT / 'agents/ring5/SEARCH/a/kb.cube'
LISTS = ROOT / 'agents/cover31/A1/lists'
LIBRARY = ROOT / 'order27/lib/final.txt'
OPTIONS = Path(__file__).resolve().parents[2] / 'experiments/order28-run/split'
CAP = 4096


@cache
def flat_list(n, t):
    rows = []
    with (LISTS / f's{n}.{t}').open() as f:
        for i, line in enumerate(f, 1):
            entries = line.split()[3:]
            if max(Counter(','.join(entries).split(',')).values()) == 2:
                rows.append((i, line))
    return rows


def features(line):
    bases = [b.split(',') for b in line.split()[3:]]
    freq = Counter(x for b in bases for x in b)
    degrees = [sum(freq[x] == 2 for x in b) for b in bases]
    return degrees.count(0), sum(d*(d-1)//2 for d in degrees)


def descend(n, line, depth, rng):
    """Uniform among the positive children from order28-run/split/split.py."""
    graph = [set() for _ in range(n)]
    for b in line.split()[3:]:
        triple = set(map(int, b.split(',')))
        for u in triple:
            graph[u].update(triple-{u})
    base = [tuple(a) for a in graph]
    excluded = set()
    literals = []
    weight = 1

    def partners(v):
        reached = {v}
        for _ in range(3):
            reached = reached.union(*(graph[i] for i in reached))
        return [w for w in range(n) if w not in reached and (v, w) not in excluded]

    for _ in range(depth):
        choices = [(len(p), -sum(len(graph[i]) for i in base[v]), v, p)
                   for v in range(n) if len(graph[v]) == 2 and (p := partners(v))]
        if not choices:
            break
        _, _, u, options = min(choices)
        # Choosing none cannot give degree at least three for u.
        weight *= len(options)
        child = rng.randrange(len(options))
        for w in options[:child]:
            literals.append(f'-{u}-{w}')
            excluded.update(((u, w), (w, u)))
        w = options[child]
        literals.append(f'+{u}-{w}')
        graph[u].add(w)
        graph[w].add(u)
    return weight, ','.join(literals)


def cpu():
    c = resource.getrusage(resource.RUSAGE_CHILDREN)
    return c.ru_utime+c.ru_stime


def solve(n, t, line, cube, cap):
    args = (OPTIONS / ('opt' if t <= 13 else 'opt14')).read_text().split()
    args[0] = str(n)
    args[args.index('LIBRARY')] = str(LIBRARY)
    args[args.index('-M')+1] = str(cap)
    start = cpu()
    r = subprocess.run([PROGRAM, *args, '-f', '/dev/stdin'], text=True, input=line,
                       env={'LC_ALL': 'C', 'CUBE': cube, 'PATH': os.environ['PATH']},
                       capture_output=True, timeout=15)
    us = round((cpu()-start)*10**6)
    if f'CUBE literals={len(cube.split(",")) if cube else 0}' not in r.stderr.splitlines():
        raise RuntimeError(r.stderr)
    if r.returncode == 1 and r.stderr.endswith('-4 is not in the fallback solver; use a larger -M\n'):
        return cap, 1, us
    if r.returncode or ' structures=1 ' not in r.stderr or ' hard=0 ' not in r.stderr:
        raise RuntimeError(r.stderr)
    c = int(re.search(r'^WORK conf=(\d+)', r.stderr, re.MULTILINE)[1])
    assert 0 <= c <= cap
    return c, 0, us


def plan():
    rng = random.Random(290306)
    jobs = []
    for n in (28, 29, 30):
        for t in ((12, 13) if n == 28 else (11, 12, 13, 14)):
            rows = flat_list(n, t)
            samples = 192 if n == 28 else (256 if t in (12, 13) else 96)
            for d, size in ((6, samples), (4, 96 if n > 28 and t in (12, 13) else 0)):
                for _ in range(size):
                    i, line = rng.choice(rows)
                    weight, cube = descend(n, line, d, rng)
                    jobs.append((n, t, i, d, weight, line, cube, (CAP,)))
            if t in (12, 13):
                for i, line in rng.sample(rows, 8):
                    caps = rng.choice(((512, 8192), (8192, 512)))
                    jobs.append((n, t, i, 0, 1, line, '', caps))
    rng.shuffle(jobs)
    return jobs


def first_pass(jobs):
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(('n', 't', 'line', 'depth', 'weight', 'cap', 'conflicts', 'censored',
                     'cpu_us', 'loose', 'wedges'))
    for j, (n, t, i, depth, w, line, cube, caps) in enumerate(jobs, 1):
        for cap in caps:
            writer.writerow((n, t, i, depth, w, cap, *solve(n, t, line, cube, cap),
                             *features(line)))
        if j % 200 == 0:
            print(j, '/', len(jobs), round(cpu(), 2), file=sys.stderr, flush=True)
            sys.stdout.flush()


def extend(jobs):
    """Revisit every censored depth-six draw at four times the limit."""
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(('trial', 'cap', 'conflicts', 'censored', 'cpu_us'))
    with Path(__file__).with_name('probe.csv').open() as f:
        rows = list(csv.DictReader(f))
    trial = 0
    for n, t, i, depth, w, line, cube, caps in jobs:
        for cap in caps:
            row = rows[trial]
            trial += 1
            assert tuple(map(int, list(row.values())[:6])) == (n, t, i, depth, w, cap)
            if depth == 6 and int(row['censored']):
                c, hit, us = solve(n, t, line, cube, 4*CAP)
                assert c >= CAP
                writer.writerow((trial, 4*CAP, c, hit, us))
                sys.stdout.flush()
    assert trial == len(rows)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    if sys.argv[1:] == ['--extend']:
        extend(plan())
    elif not sys.argv[1:]:
        first_pass(plan())
    else:
        raise SystemExit('usage: python3 -B probe.py [--extend]')
