#!/usr/bin/env python3
"""Unembeddability oracle.
  obstruct(line) -> (status, vs, es, how)
     status 'UNEMB'  : the subgraph (vs, es) of the input (original labels) is unembeddable;
                       how = 'embed'  confirmed by embed.check (z3, embed.py encoding) on exactly that subgraph
                       how = 'lazy'   only by lazy.find (z3 on a subsystem); needs confirmation
                       how = 'whole'  embed.check on the whole graph
     status 'EMB' / 'UNKNOWN'
As a program: oracle.py LIBFILE LOGFILE [-m]  reads graph6 lines on stdin, answers one line each:
     LIB    an obstruction contained in the graph was appended to LIBFILE ("n m a-b ...", shared, append-only)
     NONE   otherwise (see LOGFILE: UNEMB-whole = whole graph proven unembeddable by embed.check, EMB, UNKNOWN)
  -m: minimise obstructions (greedy deletion with lazy.find) before confirming them with embed.check."""
import os, sys, time, multiprocessing
import embed, lazy
from embed import parse, plan

def bases_of(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    bs = [(a, b, c) for a, b in edges for c in adj[a] & adj[b] if c > b]
    bs.sort(key=lambda b: plan(n, adj, b)[1])
    return bs

def _find(q, n, edges, to, b):
    q.put(lazy.find(n, edges, to, base=b))

def find_proc(n, edges, to, b):
    """lazy.find in a child process with a hard time limit (z3 does not always honour its timeout)"""
    q = multiprocessing.Queue()
    p = multiprocessing.Process(target=_find, args=(q, n, edges, to, b))
    p.start()
    try:
        r = q.get(timeout=to + 1.5)
    except Exception:
        r = ('unknown', None, 'hard timeout')
    if p.is_alive(): p.kill()
    p.join()
    return r

def quick(n, edges, to=1, nbase=3):
    """some unembeddable subgraph of (n, edges) found by lazy.find, as (n', edges') relabelled, or None"""
    for b in bases_of(n, edges)[:nbase]:
        r, g, info = find_proc(n, edges, to, b)
        if r == 'unsat': return lazy.relabel(*g)
        if r == 'sat?': return None
    return None

def quick_in(n, edges, to=1, nbase=3):
    """quick() without child processes (only used inside a child with a hard time limit)"""
    for b in bases_of(n, edges)[:nbase]:
        r, g, info = lazy.find(n, edges, to, base=b)
        if r == 'unsat': return lazy.relabel(*g)
        if r == 'sat?': return None
    return None

def _minimise(q, n, edges, to, budget):
    changed = True; t0 = time.time()
    while changed and time.time() - t0 < budget:
        changed = False
        for v in range(n - 1, -1, -1):
            keep = [w for w in range(n) if w != v]
            g = quick_in(*embed.induced(n, edges, keep), to)
            if g: n, edges = g; q.put(g); changed = True; break
    i = 0
    while i < len(edges) and time.time() - t0 < budget:
        trial = edges[:i] + edges[i+1:]
        used = sorted(set(x for e in trial for x in e)); idx = {v: j for j, v in enumerate(used)}
        g = quick_in(len(used), [(idx[a], idx[b]) for a, b in trial], to)
        if g: n, edges = g; q.put(g); i = 0
        else: i += 1
    q.put('done')

def minimise(n, edges, to=1, budget=12):
    """greedy vertex and edge deletion, keeping lazy.find refutations; each success jumps to the
    support found.  Runs in one child process with a hard time limit; the best graph reached counts."""
    q = multiprocessing.Queue()
    p = multiprocessing.Process(target=_minimise, args=(q, n, edges, to, budget))
    p.start(); t0 = time.time(); best = (n, edges)
    while True:
        try:
            g = q.get(timeout=max(0.1, budget + 3 - (time.time() - t0)))
        except Exception:
            break
        if g == 'done': break
        best = g
    if p.is_alive(): p.kill()
    p.join()
    return best

def minimise_old(n, edges, to=1, budget=20):
    """greedy vertex and edge deletion, keeping lazy.find refutations; each success jumps to the support found"""
    changed = True; t0 = time.time()
    while changed and time.time() - t0 < budget:
        changed = False
        for v in range(n - 1, -1, -1):
            keep = [w for w in range(n) if w != v]
            g = quick(*embed.induced(n, edges, keep), to)
            if g: n, edges = g; changed = True; break
    i = 0
    while i < len(edges) and time.time() - t0 < budget:
        trial = edges[:i] + edges[i+1:]
        used = sorted(set(x for e in trial for x in e)); idx = {v: j for j, v in enumerate(used)}
        g = quick(len(used), [(idx[a], idx[b]) for a, b in trial], to)
        if g: n, edges = g; i = 0
        else: i += 1
    return n, edges

def obstruct(line, nbase=8, want=3, tlazy=3, tver=4, twhole=20, verify=True, mini=False, budget=3, quick3=False):
    n, edges = parse(line)
    if quick3:
        # graphs whose best plan needs three or more one-parameter vertices are (so far) hopeless
        # for z3 within seconds: try briefly and leave them to the offline pass
        adj = [set() for _ in range(n)]
        for a, b in edges: adj[a].add(b); adj[b].add(a)
        bs = bases_of(n, edges)
        if not bs or plan(n, adj, bs[0])[1] >= 6:
            if quick3 == 'skip': return 'UNKNOWN', None, None, '3param-skip'
            nbase, tlazy, twhole = min(nbase, 2), min(tlazy, 2), 0
    if mini:
        g = quick(n, edges, tlazy, nbase)
        if g:
            g = minimise(*g)
            if embed.check(g[0], g[1], tver)[0] == 'unsat':
                return 'UNEMB', list(range(g[0])), g[1], 'embed-min'
            # fall through to the unminimised route
    found = []; satq = False; t0 = time.time()
    for b in bases_of(n, edges)[:nbase]:
        if found and time.time() - t0 > budget: break
        r, g, info = find_proc(n, edges, tlazy, b)
        if r == 'unsat':
            found.append(g)
            if len(found) >= want: break
        elif r == 'sat?':
            satq = True; break
    found.sort(key=lambda g: (len(g[0]), len(g[1])))
    seen = set(); lazyonly = None
    for vs, es in found:
        key = (tuple(vs), tuple(es))
        if key in seen: continue
        seen.add(key)
        if not verify: return 'UNEMB', vs, es, 'lazy'
        if embed.check(*lazy.relabel(vs, es), tver)[0] == 'unsat':
            return 'UNEMB', vs, es, 'embed'
        if lazyonly is None: lazyonly = (vs, es)
    if lazyonly and not satq:
        return 'UNEMB', lazyonly[0], lazyonly[1], 'lazy'
    if twhole <= 0: return 'UNKNOWN', None, None, '3param'
    r, vecs = embed.check(n, edges, twhole)
    if r == 'unsat': return 'UNEMB', list(range(n)), sorted(edges), 'whole'
    if r == 'sat': return 'EMB', None, None, str(vecs)
    return 'UNKNOWN', None, None, ''

def main():
    multiprocessing.set_start_method('fork')
    libfile, logfile = sys.argv[1], sys.argv[2]
    mini = '-m' in sys.argv
    global WANT, TL, NB, TW
    opt = lambda f, d: int(sys.argv[sys.argv.index(f) + 1]) if f in sys.argv else d
    TL, NB, TW = opt('-T', 8), opt('-b', 4), opt('-W', 4)
    WANT = int(sys.argv[sys.argv.index('-w') + 1]) if '-w' in sys.argv else 4
    log = open(logfile, 'a')
    for line in sys.stdin:
        line = line.strip()
        if not line: continue
        t = time.time()
        try:
            st, vs, es, how = obstruct(line, tlazy=TL, tver=3, nbase=NB, want=WANT, mini=mini, twhole=TW, quick3='skip' if '-3' in sys.argv else True)
        except Exception as e:
            st, vs, es, how = 'UNKNOWN', None, None, 'exception %r' % e
        if st == 'UNEMB' and how != 'whole':
            o = embed.fmt(*lazy.relabel(vs, es))
            fd = os.open(libfile, os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o644)
            os.write(fd, (o + '\n').encode()); os.close(fd)
            print('UNEMB %s %s %.1f | %s' % (how, line, time.time() - t, o), file=log, flush=True)
            print('LIB', flush=True)
        else:
            print('%s %s %.1f | %s' % (st + ('-whole' if st == 'UNEMB' else ''), line, time.time() - t, how if st != 'UNEMB' else ''), file=log, flush=True)
            print('NONE', flush=True)

if __name__ == '__main__':
    main()
