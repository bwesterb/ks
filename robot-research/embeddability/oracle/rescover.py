#!/usr/bin/env python3
"""rescover.py POOL.g6 PREFIX [-j J] [-T sec per base] : greedy cover for the residue (graphs that need
three parameters).  LAZY_TCALL should be large (60).  Obstructions come from lazy.find only (z3 on a
subsystem of necessary conditions); they are appended to PREFIX.lib and to lib/shared.txt and listed
in lib/lazyonly.txt for later confirmation."""
import os, random, subprocess, sys, time, multiprocessing
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import embed, lazy, oracle
HERE = os.path.dirname(os.path.abspath(__file__))
def arg(f, d): return type(d)(sys.argv[sys.argv.index(f) + 1]) if f in sys.argv else d
TB = arg('-T', 200)

def killed(pool, obsline):
    fn = '/dev/shm/_rc_%d.txt' % os.getpid()
    with open(fn, 'w') as f: f.write(obsline + '\n')
    out = subprocess.run([HERE + '/match', fn], input='\n'.join(pool) + '\n', capture_output=True, text=True).stdout
    return set(l.split()[0] for l in out.splitlines() if len(l.split()) > 1)

def decide(g):
    n, edges = embed.parse(g)
    for b in oracle.bases_of(n, edges)[:2]:
        r, gr, info = oracle.find_proc(n, edges, TB, b)
        if r == 'unsat': return embed.fmt(*lazy.relabel(*gr))
    return None

def app(fn, line):
    fd = os.open(fn, os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o644); os.write(fd, (line + '\n').encode()); os.close(fd)

multiprocessing.set_start_method('fork')
pool = sorted(set(l.split()[-1] for l in open(sys.argv[1]) if l.strip()))
pre = sys.argv[2]; jobs = arg('-j', 3); rnd = random.Random(7)
live = set(pool); flying = {}; log = open(pre + '.log', 'a'); t0 = time.time(); unk = []
print('start pool=%d' % len(pool), file=log, flush=True)
ex = ThreadPoolExecutor(jobs)
while True:
    avail = [g for g in sorted(live) if g not in flying.values()]
    while len(flying) < jobs and avail:
        g = avail.pop(rnd.randrange(len(avail))); flying[ex.submit(decide, g)] = g
    if not flying: break
    done, _ = wait(list(flying), return_when=FIRST_COMPLETED)
    for f in done:
        g = flying.pop(f); o = f.result()
        if o:
            k = killed(sorted(live), o) if live else set()
            live -= k; live.discard(g)
            app(pre + '.lib', o); app('lib/shared.txt', o); app('lib/lazyonly.txt', o)
            print('obs n=%s m=%s killed=%d live=%d wall=%.0f' % (o.split()[0], o.split()[1], len(k), len(live), time.time() - t0), file=log, flush=True)
        else:
            live.discard(g); unk.append(g); app(pre + '.unknown', g)
            print('unknown %s live=%d wall=%.0f' % (g, len(live), time.time() - t0), file=log, flush=True)
print('end unknown=%d wall=%.0f' % (len(unk), time.time() - t0), file=log, flush=True)
