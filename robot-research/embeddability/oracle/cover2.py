#!/usr/bin/env python3
"""Greedy cover with the oracle.  cover2.py POOL.g6 OUTPREFIX [seed]
Random open candidate -> oracle.obstruct -> remove all pool graphs containing the obstruction.
Writes OUTPREFIX.lib (obstructions), .log, .open (not resolved), .how (obstruction, proof kind)."""
import os, random, subprocess, sys, time, multiprocessing
HERE = os.path.dirname(os.path.abspath(__file__))
import embed, lazy, oracle

def killed(pool, obsline):
    fn = '/dev/shm/_cover_%d.txt' % os.getpid()
    with open(fn, 'w') as f: f.write(obsline + '\n')
    out = subprocess.run([HERE + '/match', fn], input='\n'.join(pool) + '\n', capture_output=True, text=True).stdout
    os.unlink(fn)
    return set(l.split()[0] for l in out.splitlines() if len(l.split()) > 1)

multiprocessing.set_start_method('fork')
WANT = 4
if '-w' in sys.argv: i = sys.argv.index('-w'); WANT = int(sys.argv[i+1]); del sys.argv[i:i+2]
MINI = '-m' in sys.argv
if MINI: sys.argv.remove('-m')
pool = sorted(set(l.split()[-1] for l in open(sys.argv[1]) if l.strip()))
pre = sys.argv[2]; rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
live = set(pool); log = open(pre + '.log', 'w'); lib = open(pre + '.lib', 'w'); how_f = open(pre + '.how', 'w')
t0 = time.time(); nobs = 0; opn = []
print('start pool=%d' % len(pool), file=log, flush=True)
while live:
    g = rnd.choice(sorted(live))
    st, vs, es, how = oracle.obstruct(g, tlazy=3, tver=3, nbase=5, mini=MINI, want=WANT)
    tm = os.times(); cpu = tm.children_user + tm.children_system + tm.user + tm.system
    if st == 'UNEMB' and how != 'whole':
        o = embed.fmt(*lazy.relabel(vs, es)); k = killed(sorted(live), o)
        k.add(g)
        live -= k; nobs += 1
        lib.write(o + '\n'); lib.flush(); how_f.write('%s %s\n' % (how, o)); how_f.flush()
        print('obs %d %s n=%d m=%d killed=%d live=%d wall=%.0f cpu=%.0f' % (nobs, how, len(vs), len(es), len(k), len(live), time.time() - t0, cpu), file=log, flush=True)
    else:
        live.discard(g); opn.append((st, how.split()[0] if st == 'UNEMB' else '', g))
        print('%s %s %s' % (st, how[:200], g), file=log, flush=True)
open(pre + '.open', 'w').write(''.join('%s %s %s\n' % x for x in opn))
print('end obs=%d open=%d wall=%.0f' % (nobs, len(opn), time.time() - t0), file=log, flush=True)
