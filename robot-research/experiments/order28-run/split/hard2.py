#!/usr/bin/env python3
"""hard2.py : takes the parts of ../run that went over the time limit and decides all their structures.  Lists them with the run's solver (-e -d), then
1. runs them in chunks of 400, 20 and 1 with the options of the run; a chunk that is finished in time decides all its structures (LAYER.I.chunks: one line per chunk);
2. gives what is left to split.py, case by case (LAYER.I_k.log, .res).
All solver processes share the slots of split.take(); the file slots holds their number.  LAYER.I.done: every structure decided.  Goes on until the file stop exists."""
import fcntl, glob, os, re, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
os.chdir(os.path.dirname(os.path.abspath(__file__))); lk = open('hard.lock', 'w'); fcntl.flock(lk, fcntl.LOCK_EX | fcntl.LOCK_NB)
conf = dict(re.findall(r'^(\w+)="?(.*?)"?$', open('../run/conf.sh').read(), re.M)); LAY = {l.split()[0]: l.split(None, 2)[1:] for l in open('../run/layers.txt') if l.strip()}
src = open('split.py').read(); exec(src[src.index('def take():'):src.index('def one(c):')])
L = threading.Lock(); LIM = [int(x) for x in os.environ.get('CHUNKLIM', '300,120,30').split(',')]; OPT14 = open('opt14').read().split()
def say(*a): print(time.strftime('%F %T'), *a, flush=True)
def chunk(p, S, K, lim):
    """one solver run on the structures K of part p; True if all are decided"""
    s = take(); f = '%s.c%d-%d.tmp' % (p, K[0], len(K)); open(f, 'w').write(''.join(S[k] + '\n' for k in K))
    r = subprocess.run(['timeout', str(lim), 'nice', '-n', '6', './kb.cube'] + OPT14 + ['-f', f], env={'LC_ALL': 'C', 'PATH': os.environ['PATH']}, capture_output=True, text=True); s.close(); os.remove(f)
    if r.returncode == 124: return False
    last = r.stderr.strip().split('\n')[-1]; C = [l for l in r.stdout.splitlines() if l]
    if r.returncode or not last.startswith('n=%s ' % conf['N']) or ' hard=0 ' not in last or ' structures=%d ' % len(K) not in last or ' candidates=%d ' % len(C) not in last or any(not l.startswith('CAND ') for l in C):
        say('BAD chunk', p, K[:3], r.returncode, last[:200]); return False
    with L:
        if C:
            with open(p + '.chunk.cand', 'a') as g: g.write('\n'.join(C) + '\n')
        with open(p + '.chunks', 'a') as g: g.write('CHUNK %d %d %s .\n' % (len(K), len(C), ','.join(map(str, K))))
    return True
def part(p):
    layer, i = p.rsplit('.', 1); n, rest = LAY[layer]; args, extra = rest.strip().split(' | ')
    if not os.path.exists(p + '.parts'):
        s = take(); cmd = [conf['SOLVER'], conf['N']] + conf['OPT'].split() + extra.split() + ['-l', conf['LIB']] + args.split() + ['-p', '%s/%s' % (i, n), '-e', '-d']
        r = subprocess.run(['nice'] + cmd, capture_output=True, text=True); s.close(); S = [l for l in r.stdout.splitlines() if l.startswith('S ')]; last = r.stderr.strip().split('\n')[-1]
        if r.returncode or ' structures=%d ' % len(S) not in last or not last.startswith('n=%s part=%s/%s ' % (conf['N'], i, n)): say('BAD list', p, last); return
        open(p + '.new', 'w').write('\n'.join(S) + '\n'); os.replace(p + '.new', p + '.parts')
    S = open(p + '.parts').read().splitlines()
    def full(k):
        try: return ' COMPLETE:' in open('%s_%d.res' % (p, k)).read()
        except OSError: return False
    def left():
        d = set()
        if os.path.exists(p + '.chunks'):
            for l in open(p + '.chunks'):
                x = l.split()
                if x and x[-1] == '.': d.update(map(int, x[3].split(',')))
        return [k for k in range(len(S)) if k not in d and not full(k)]
    with ThreadPoolExecutor(4) as ex:
        for size, lim in zip((400, 20, 1), LIM):
            K = sorted(left(), key=lambda k: (int(S[k].split()[2]), k)); K = [k for k in K if not os.path.exists('%s_%d.log' % (p, k)) or os.path.getsize('%s_%d.log' % (p, k)) == 0]
            list(ex.map(lambda q: chunk(p, S, q, lim), [K[a:a + size] for a in range(0, len(K), size)]))
        def deep(k):
            q = '%s_%d' % (p, k); open(q + '.st', 'w').write(S[k] + '\n')
            r = subprocess.run(['python3', 'split.py', q, '8', '300'], capture_output=True, text=True); open(q + '.res', 'w').write(r.stdout + r.stderr[-500:])
        K = left(); K and say(p, len(S), 'structures, case by case:', len(K)); list(ex.map(deep, K))
    K = left()
    if not K: open(p + '.done', 'w').write('%d structures\n' % len(S)); say(p, 'done,', len(S), 'structures')
    else: say('trouble', p, len(K), 'of', len(S), 'not decided')
if len(sys.argv) > 1: part(sys.argv[1]); sys.exit()
busy = {}; tried = {}
while not os.path.exists('stop'):
    for p in [p for p, t in busy.items() if not t.is_alive()]: del busy[p]
    for f in sorted(glob.glob('../run/res/*.tries')):
        p = os.path.basename(f)[:-6]
        if len(busy) < 6 and p not in busy and tried.get(p, 0) < 2 and 'result=timeout' in open(f).read() and not os.path.exists(p + '.done') and not os.path.exists('../run/res/%s.rec' % p):
            tried[p] = tried.get(p, 0) + 1; busy[p] = threading.Thread(target=part, args=(p,)); busy[p].start()
    time.sleep(10)
