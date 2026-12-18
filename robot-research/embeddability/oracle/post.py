#!/usr/bin/env python3
"""post.py LIB OUT [-j J] < candidates.g6 : slow path for candidates the in-loop oracle did not resolve.
Longer time limits; obstructions are appended to LIB; verdict lines go to OUT:
  UNEMB <how> <g6> | <obstruction>      EMB <g6> | <vectors>      UNKNOWN <g6>"""
import os, sys, multiprocessing
from concurrent.futures import ThreadPoolExecutor
import embed, lazy, oracle

def one(g):
    try:
        st, vs, es, how = oracle.obstruct(g, tlazy=25, tver=30, nbase=10, want=2, twhole=240, budget=60)
    except Exception as e:
        return 'UNKNOWN %s exception %r' % (g, e)
    if st == 'UNEMB':
        o = embed.fmt(*lazy.relabel(vs, es))
        if how != 'whole':
            fd = os.open(sys.argv[1], os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o644)
            os.write(fd, (o + '\n').encode()); os.close(fd)
        return 'UNEMB %s %s | %s' % (how, g, o)
    if st == 'EMB': return 'EMB %s | %s' % (g, how)
    return 'UNKNOWN ' + g

multiprocessing.set_start_method('fork')
j = int(sys.argv[sys.argv.index('-j') + 1]) if '-j' in sys.argv else 2
gs = list(dict.fromkeys(l.split()[-1] for l in sys.stdin if l.strip()))
out = open(sys.argv[2], 'a')
with ThreadPoolExecutor(j) as ex:
    for r in ex.map(one, gs): print(r, file=out, flush=True)
