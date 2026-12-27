#!/usr/bin/env python3
"""splitcheck.py RUNDIR SPLITDIR [LAYER.I ..] : are the parts that split/hard2.py took apart really decided?  Shares no code with hard2.py and split.py.  For each part
 1 the run's own solver lists the structures again (-e -d); the list must be that of LAYER.I.parts, line for line;
 2 every structure is in a CHUNK line, or its cases LAYER.I_k.log form a tree in which every end is DONE.  A split on ray v with partners w1..wk has exactly the children
   +w1 | -w1+w2 | .. | -w1..-wk: together these are all possibilities, whatever the list is.  A case that is neither DONE nor split again is a gap;
 3 the .st file the cases were run on holds this structure;
 4 the candidate files hold at least as many lines as the logs count (a restart may write one twice), all graph6 of N vertices.
Not checked here: that the solver was right about a case or a chunk; hard2.py and split.py accept a run only if exit code, final line, counts and the number of cube literals fit."""
import os, re, sys
from subprocess import run
sys.setrecursionlimit(100000)
def lines(p):
    try: return open(p).read().split('\n')
    except OSError: return []
def tree(log, N):
    """None if the cases cover everything, else a reason; and the number of candidates counted"""
    done = {}; split = {}
    for l in log:
        x = l.split()
        if not x or x[-1] != '.': continue
        c = '' if x[1] == '*' else x[1]
        if x[0] == 'DONE' and len(x) == 6 and re.fullmatch(r'\d+\.\d+', x[2]) and x[3].isdigit() and x[4].isdigit(): done[c] = int(x[4])
        elif x[0] == 'SPLIT' and len(x) == 5:
            v = int(x[2]); W = [int(w) for w in x[3].split(',')]
            if not 0 <= v < N or len(set(W)) != len(W) or any(not 0 <= w < N or w == v for w in W): return 'bad split', 0
            if c in split and split[c] != (v, W): return 'case split in two ways', 0
            split[c] = (v, W)
        else: return 'strange line ' + l[:80], 0
    n = 0; stack = ['']
    while stack:
        c = stack.pop()
        if c in split:                                        # when both exist the split is followed: it needs all its ends
            v, W = split[c]; neg = []
            for w in W: stack.append(','.join(([c] if c else []) + neg + ['+%d-%d' % (v, w)])); neg.append('-%d-%d' % (v, w))
            stack.append(','.join(([c] if c else []) + neg))
        elif c in done: n += done[c]
        else: return 'gap at case ' + (c or '*'), 0
    return None, n
def check(R, D, p, relist=True):
    """(None, reason) or (dict(st, cands), 'ok')"""
    conf = dict(re.findall(r'^(\w+)="?(.*?)"?$', open(R + '/conf.sh').read(), re.M)); N = int(conf['N']); layer, i = p.rsplit('.', 1)
    lay = [l.split(None, 2) for l in open(R + '/layers.txt') if l.split() and l.split()[0] == layer]
    if len(lay) != 1 or not i.isdigit() or int(i) >= int(lay[0][1]): return None, 'no such part'
    P, (args, _, extra) = lay[0][1], lay[0][2].strip().partition(' | '); S = [l for l in lines(D + '/' + p + '.parts') if l]
    if not S: return None, 'no list of structures'
    if relist:
        r = run([conf['SOLVER'], conf['N']] + conf['OPT'].split() + extra.split() + ['-l', conf['LIB']] + args.split() + ['-p', i + '/' + P, '-e', '-d'], capture_output=True, text=True)
        last = r.stderr.strip().split('\n')[-1]; T = [l for l in r.stdout.split('\n') if l.startswith('S ')]
        if r.returncode or not last.startswith('n=%d part=%s/%s ' % (N, i, P)) or ' structures=%d ' % len(T) not in last: return None, 'the solver could not list the part'
        if sorted(T) != sorted(S): return None, 'the list of structures differs (%d, solver %d)' % (len(S), len(T))
    ok = set(); n = 0
    for l in lines(D + '/' + p + '.chunks'):
        x = l.split()
        if not x or x[-1] != '.': continue
        K = [int(k) for k in x[3].split(',')]
        if x[0] != 'CHUNK' or len(x) != 5 or len(K) != int(x[1]) or len(set(K)) != len(K) or any(not 0 <= k < len(S) for k in K): return None, 'bad chunk line'
        if not ok & set(K): n += int(x[2])
        ok |= set(K)
    for k in range(len(S)):
        if k in ok: continue
        q = '%s/%s_%d' % (D, p, k)
        if ' '.join(lines(q + '.st')).split() != S[k].split(): return None, 'structure %d: cases of another structure or none' % k
        why, m = tree(lines(q + '.log'), N)
        if why: return None, 'structure %d: %s' % (k, why)
        n += m
        if m and len([l for l in lines(q + '.cand') if l]) < m: return None, 'structure %d: candidates missing' % k
    C = [l for f in sorted(os.listdir(D)) if re.fullmatch(re.escape(p) + r'(_\d+|\.chunk)\.cand', f) for l in lines(D + '/' + f) if l]
    if len(C) < n: return None, 'candidates missing (%d of %d)' % (len(C), n)
    if any(not re.fullmatch(r'CAND [?-~]+', l) or ord(l[5]) != N + 63 or len(l) != 6 + (N * (N - 1) // 2 + 5) // 6 for l in C): return None, 'candidate line'
    return dict(st=len(S), cands=sorted(set(C))), 'ok'
if __name__ == '__main__':
    R, D = sys.argv[1:3]; bad = 0
    for p in sys.argv[3:] or sorted(f[:-5] for f in os.listdir(D) if f.endswith('.done') and '.' in f[:-5]):
        r, why = check(R, D, p); bad += r is None; print(p, 'NOT DECIDED: ' + why if r is None else 'decided, %d structures, %d candidates' % (r['st'], len(r['cands'])), flush=True)
    sys.exit(bad > 0)
