#!/usr/bin/env python3
"""hard.py : takes the parts of ../run that went over the time limit, lists their structures (same solver, -e -d) and decides each with split.py.
Goes on until the file stop exists.  One directory-wide lock; two parts at a time, two processes each.  LAYER.I.parts: the structures; LAYER.I.done: all decided."""
import fcntl, glob, os, re, subprocess, sys, threading, time
os.chdir(os.path.dirname(os.path.abspath(__file__))); lk = open('hard.lock', 'w'); fcntl.flock(lk, fcntl.LOCK_EX | fcntl.LOCK_NB)
conf = dict(re.findall(r'^(\w+)="?(.*?)"?$', open('../run/conf.sh').read(), re.M)); LAY = {l.split()[0]: l.split(None, 2)[1:] for l in open('../run/layers.txt') if l.strip()}
def part(p):
    layer, i = p.rsplit('.', 1); n, rest = LAY[layer]; args, extra = rest.strip().split(' | ')
    if not os.path.exists(p + '.parts'):
        cmd = [conf['SOLVER'], conf['N']] + conf['OPT'].split() + extra.split() + ['-l', conf['LIB']] + args.split() + ['-p', '%s/%s' % (i, n), '-e', '-d']
        r = subprocess.run(['nice'] + cmd, capture_output=True, text=True); S = [l for l in r.stdout.splitlines() if l.startswith('S ')]; last = r.stderr.strip().split('\n')[-1]
        if r.returncode or ' structures=%d ' % len(S) not in last or not last.startswith('n=%s part=%s/%s ' % (conf['N'], i, n)): print('BAD list', p, last, flush=True); return
        open(p + '.new', 'w').write('\n'.join(S) + '\n'); os.replace(p + '.new', p + '.parts')
    S = open(p + '.parts').read().splitlines(); ok = 0
    for k, l in sorted(enumerate(S), key=lambda x: -int(x[1].split()[2])):          # many bases first: these are quick
        q = '%s_%d' % (p, k)
        if not os.path.exists(q + '.st'): open(q + '.st', 'w').write(l + '\n')
        if not (os.path.exists(q + '.res') and ' COMPLETE:' in open(q + '.res').read()):
            r = subprocess.run(['python3', 'split.py', q, '2', '300'], capture_output=True, text=True); open(q + '.res', 'w').write(r.stdout + r.stderr[-500:])
        ok += ' COMPLETE:' in open(q + '.res').read()
    if ok == len(S): open(p + '.done', 'w').write('%d structures\n' % ok); print(time.strftime('%F %T'), p, 'done,', ok, 'structures', flush=True)
    else: print('trouble', p, ok, 'of', len(S), flush=True)
busy = {}; tried = {}
while not os.path.exists('stop'):
    for p in [p for p, t in busy.items() if not t.is_alive()]: del busy[p]
    for f in sorted(glob.glob('../run/res/*.tries')):
        p = os.path.basename(f)[:-6]
        if len(busy) < 2 and p not in busy and tried.get(p, 0) < 2 and 'result=timeout' in open(f).read() and not os.path.exists(p + '.done') and not os.path.exists('../run/res/%s.rec' % p):
            tried[p] = tried.get(p, 0) + 1; busy[p] = threading.Thread(target=part, args=(p,)); busy[p].start()
    time.sleep(10)
