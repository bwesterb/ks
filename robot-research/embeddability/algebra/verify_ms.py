#!/usr/bin/env python3
"""verify_ms.py RESFILE OUTDIR GRAPHFILE [-t SEC] [-j N]: second-engine (msolve) re-check of the purely algebraic
certificates of decide.py (lines 'UNEMB ... GB={1}' or 'SATC={1}').

For the graph and base of the certificate the system is rebuilt from scratch (ksalg.build), and msolve
is asked to solve over Q
      { raw equations (unfactored, straight from ksalg) }  u  { 1 - t * prod(c_k) }
where c_k are the NZC scalars (contents of cross products of two distinct vertices; non-zero in any
embedding) that Singular reported as DROP (divisible factor) or USE (saturation).  msolve answering
[-1] (no complex solution) proves: no parameter point, real or complex, satisfies the equations with
all c_k != 0, hence no embedding.  Nothing from Singular is trusted except the choice of the c_k."""
import os, re, subprocess, sys, time, multiprocessing
import ksalg, decide
from ksalg import sing_poly


def job(a):
    idx, name, line, outdir, timeout = a
    n, edges = ksalg.parse(line)
    plan = open(os.path.join(outdir, name + '.plan')).read()
    base = eval(re.search(r'base=(\(.*?\))', plan).group(1))
    S = ksalg.build(n, edges, base)
    scr, eqs, nzc, nzv = decide.script(S)
    out = open(os.path.join(outdir, name + '.out')).read()
    if 'USE nzv' in out.split('GBBEGIN')[0] or '(B)' in out:
        return idx, name, 'not-pure', 0
    ks = sorted(set(int(m.group(1)) for m in re.finditer(r'(?:divides|USE) nzc (\d+)', out)))
    nv = max(S.npar, 1)
    vars_ = ['x%d' % i for i in range(nv)] + ['t']
    polys = [sing_poly(f) for e, f in eqs]
    if ks:
        pr = ksalg.ONE
        for k in ks: pr = pr * nzc[k - 1][0]
        T = ksalg.G[ksalg.NG - 1]; assert nv < ksalg.NG
        polys.append(sing_poly(1 - T * pr).replace('x%d' % (ksalg.NG - 1), 't'))
    else:
        polys.append('t')
    fn = os.path.join(outdir, name + '.ms')
    open(fn, 'w').write('%s\n0\n%s\n' % (','.join(vars_), ',\n'.join(polys).replace(' ', '')))
    t = time.time()
    try:
        p = subprocess.run(['msolve', '-f', fn, '-o', fn + '.out'], capture_output=True, text=True, timeout=timeout)
        r = open(fn + '.out').read().strip()[:40].replace('\n', ' ')
    except subprocess.TimeoutExpired:
        r = 'timeout'
    return idx, name, 'EMPTY' if r.startswith('[-1]') else r, time.time() - t


if __name__ == '__main__':
    res, outdir, gf = sys.argv[1:4]
    opt = lambda f, d: int(sys.argv[sys.argv.index(f) + 1]) if f in sys.argv else d
    lines = [l for l in open(gf) if l.strip()]
    jobs = []
    for l in open(res):
        w = l.split()
        if w[0] == 'UNEMB' and ('GB={1}' in l or 'SATC={1}' in l or 'SATVA={1}' in l or 'CONTRA' in l or 'NRROOTS 0' in l):
            jobs.append((int(w[1]), w[4], lines[int(w[1])], outdir, opt('-t', 120)))
    with multiprocessing.Pool(opt('-j', 4)) as pool:
        for idx, name, r, dt in pool.imap(job, jobs):
            print('MSOLVE %d %s %s %.1f' % (idx, name, r, dt), flush=True)
