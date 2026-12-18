#!/usr/bin/env python3
"""verify_lib.py LIB OUT [-j J] [-t T] : proves every entry of LIB unembeddable with embed.embeddable
(z3, the encoding of embed.py) on exactly that graph; if z3 times out, on up to 6 random relabellings
of the same graph (a relabelling changes the triangle/order embed.py picks).  OUT gets
'UNEMB <entry>', 'UNEMB-relabel <entry> | <relabelled entry that was proven>', 'EMB <entry>' or 'UNKNOWN <entry>'.
Entries already UNEMB in OUT are skipped."""
import os, random, sys, multiprocessing
from concurrent.futures import ThreadPoolExecutor
import embed

def arg(f, d): return type(d)(sys.argv[sys.argv.index(f) + 1]) if f in sys.argv else d
T = arg('-t', 10)

def one(line):
    n, edges = embed.parse(line)
    r = embed.check(n, edges, T)[0]
    if r == 'unsat': return 'UNEMB ' + line
    if r == 'sat': return 'EMB ' + line
    rnd = random.Random(line)
    for k in range(arg('-k', 6)):
        p = list(range(n)); rnd.shuffle(p)
        e2 = sorted((min(p[a], p[b]), max(p[a], p[b])) for a, b in edges)
        r = embed.check(n, e2, T * (1 + k))[0]
        if r == 'unsat': return 'UNEMB-relabel %s | %s' % (line, embed.fmt(n, e2))
        if r == 'sat': return 'EMB ' + line
    return 'UNKNOWN ' + line

multiprocessing.set_start_method('fork')
lib = list(dict.fromkeys(l.strip() for l in open(sys.argv[1]) if l.strip()))
done = set()
if os.path.exists(sys.argv[2]):
    for l in open(sys.argv[2]):
        if l.startswith('UNEMB'): done.add(l.split('|')[0].split(' ', 1)[1].strip())
todo = [l for l in lib if l not in done]
if '-r' in sys.argv: todo.reverse()
out = open(sys.argv[2], 'a')
with ThreadPoolExecutor(arg('-j', 2)) as ex:
    for res in ex.map(one, todo):
        print(res, file=out, flush=True)
print('entries', len(lib), 'already', len(lib) - len(todo), file=sys.stderr)
