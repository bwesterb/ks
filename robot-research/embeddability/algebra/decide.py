#!/usr/bin/env python3
"""decide.py [-t SEC] [-k NBASE] [-o OUTDIR] [-j JOBS] < graphs
Algebraic (un)embeddability decision via Singular (agentG).

Per graph and base triangle: ksalg.build gives equations EQ (must vanish), scalars NZC (must be
non-zero) and vectors NZV (must be non-zero vectors) in the parameters.  Singular then
  1. factorises each equation and drops factors dividing an NZC scalar (they cannot vanish);
     an equation left with no factor is a contradiction;
  2. G = std(reduced equations)                      [G = {1}: no solution even over C]
  3. RR = realrad(G) (real radical), primes = minAssGTZ(RR)
  4. a prime P is KILLED if some NZC scalar is in P or all three components of some NZV vector
     are in P (then every point of V(P) is degenerate).
If no prime survives there is no real embedding.  Survivors are printed (candidate embeddings).
Afterwards z3 re-checks (independently of realrad/minAssGTZ):  G = 0  and  killers != 0  is unsat.
"""
import os, re, subprocess, sys, time
import ksalg
from ksalg import sing_poly

SING = '''LIB "primdec.lib";
LIB "realrad.lib";
LIB "elim.lib";
LIB "rootsmr.lib";
option(redSB);
ring r=0,(%(vars)s),dp;
list EQ; list NZC; list NZV;
%(defs)s
int i; int j; int k; int c; int ok; int kk; poly f; list F; ideal I; ideal P; ideal H;
// 1. reduce equations
for (i=1;i<=size(EQ);i++)
{
  F = factorize(EQ[i],1); f = 1;
  for (j=1;j<=ncols(F[1]);j++)
  {
    ok = 1; H = std(ideal(F[1][j]));
    for (k=1;k<=size(NZC);k++) { if (reduce(NZC[k],H)==0) { ok=0; printf("DROP eq %%s factor %%s divides nzc %%s", i, j, k); break; } }
    if (ok) { f = f*F[1][j]; }
  }
  if (f==1) { printf("CONTRA eq %%s is a product of nonzero factors", i); }
  I[i] = f;
}
int t = rtimer; int t0 = rtimer;
ideal G = %(std)s(I);
printf("GB size %%s dim %%s time %%s", size(G), dim(G), rtimer-t);
proc satc(ideal G, string tag)
{
  // saturate by every NZC scalar; report the ones that change the ideal
  int k; ideal H; int t;
  for (k=1;k<=size(NZC);k++)
  {
    if (dim(G) < 0) { break; }
    t = rtimer;
    H = std(sat_with_exp(G, ideal(NZC[k]))[1]);
    if (size(reduce(H,G)) > 0) { printf("USE nzc %%s (%%s) size %%s dim %%s time %%s", k, tag, size(H), dim(H), rtimer-t); G = H; }
  }
  return(G);
}
proc satv(ideal G, string tag)
{
  int k; ideal H; int t;
  for (k=1;k<=size(NZV);k++)
  {
    if (dim(G) < 0) { break; }
    t = rtimer;
    H = std(sat_with_exp(G, NZV[k])[1]);
    if (size(reduce(H,G)) > 0) { printf("USE nzv %%s (%%s) size %%s dim %%s time %%s", k, tag, size(H), dim(H), rtimer-t); G = H; }
  }
  return(G);
}
// first one saturation by the product of all NZC scalars of degree <= 2 (cheap, usually decisive)
poly pr = 1; ideal G1;
for (k=1;k<=size(NZC);k++) { if (deg(NZC[k]) <= 2) { pr = pr*NZC[k]; } }
if (dim(G) >= 0 and pr != 1)
{
  t = rtimer;
  G1 = std(sat_with_exp(G, ideal(pr))[1]);
  if (size(reduce(G1,G)) > 0)
  {
    G = G1;
    for (k=1;k<=size(NZC);k++) { if (deg(NZC[k]) <= 2) { printf("USE nzc %%s (P)", k); } }
  }
  printf("SATP size %%s dim %%s time %%s", size(G), dim(G), rtimer-t);
}
G = satc(G, "A");
printf("SATC size %%s dim %%s time %%s", size(G), dim(G), rtimer-t0);
if (dim(G) >= 0) { t = rtimer; G = satv(G, "A"); printf("SATVA size %%s dim %%s time %%s", size(G), dim(G), rtimer-t); }
print("GBBEGIN"); print(G); print("GBEND");
int rounds = 0; int nr;
if (dim(G) == 0)
{
  // zero-dimensional and saturated by every non-degeneracy condition: count real roots exactly
  t = rtimer;
  nr = nrRootsDeterm(G);
  printf("NRROOTS %%s vdim %%s time %%s", nr, vdim(G), rtimer-t);
  if (nr == 0) { G = ideal(1); G = std(G); }
}
while (dim(G) >= 0 and size(G) > 0 and rounds < %(rr)s)
{
  rounds++;
  G1 = G;
  t = rtimer;
  G = std(realrad(G));
  printf("REALRAD size %%s dim %%s time %%s", size(G), dim(G), rtimer-t);
  G = satc(G, "B");
  t = rtimer;
  G = satv(G, "B");
  printf("SATV size %%s dim %%s time %%s", size(G), dim(G), rtimer-t);
  if (size(reduce(G,G1)) == 0) { break; }
}
int nsurv = 0;
list L;
if (dim(G) >= 0)
{
  nsurv = 1; printf("LEFT size %%s dim %%s vdim %%s SURVIVES", size(G), dim(G), vdim(G));
  print("LEFTBEGIN"); print(G); print("LEFTEND");
}
printf("FINAL %%s", nsurv);
quit;
'''


RR = 0     # rounds of realrad (slow on curves; z3 finisher is used instead)


def deg(f):
    return max(sum(m) for m in f.monoms())


def script(S, std='std'):
    eqs = sorted(S.eqs, key=lambda e: (deg(e[1]), len(e[1])))
    defs = []
    for i, (e, f) in enumerate(eqs):
        defs.append('EQ[%d] = %s; // edge %d-%d' % (i + 1, sing_poly(f), e[0], e[1]))
    nzc = sorted(S.nzc.items(), key=lambda x: (deg(x[0]), len(x[0])))
    for i, (g, p) in enumerate(nzc):
        defs.append('NZC[%d] = %s; // pair %d,%d' % (i + 1, sing_poly(g), p[0], p[1]))
    nzv = sorted(S.nzv.items(), key=lambda x: (max(deg(c) for c in x[0] if c != 0), sum(len(c) for c in x[0])))
    for i, (w, p) in enumerate(nzv):
        defs.append('NZV[%d] = ideal(%s); // pair %d,%d' % (i + 1, ','.join(sing_poly(c) for c in w), p[0], p[1]))
    return SING % dict(vars=','.join('x%d' % i for i in range(max(S.npar, 1))), defs='\n'.join(defs), std=std, rr=RR), eqs, nzc, nzv


def z3poly(txt, X):
    assert '/' not in txt
    return eval(txt.replace('^', '**'), {'__builtins__': {}}, X)


def z3confirm(S, out, nzc, nzv, timeout):
    """z3: GB = 0 and all killers != 0 is unsat (independent of realrad / minAssGTZ)."""
    import z3
    X = {'x%d' % i: z3.Real('x%d' % i) for i in range(max(S.npar, 1))}
    gb = out.split('GBBEGIN')[1].split('GBEND')[0].replace('\n', '')
    gb = [g for g in gb.split(',') if g.strip()]
    s = z3.Solver(); s.set('timeout', int(timeout * 1000))
    try:
        for g in gb:
            s.add(z3poly(g, X) == 0)
    except AssertionError:
        return 'fraction'
    for m in re.finditer(r'USE (nzc|nzv) (\d+) \(B\)', out):
        k = int(m.group(2)) - 1
        if m.group(1) == 'nzc':
            s.add(z3poly(sing_poly(nzc[k][0]), X) != 0)
        else:
            s.add(z3.Or([z3poly(sing_poly(c), X) != 0 for c in nzv[k][0] if c != 0]))
    return str(s.check())


def run(S, name, outdir, timeout, std='std', tz3=30):
    scr, eqs, nzc, nzv = script(S, std)
    fn = os.path.join(outdir, name + '.sing')
    open(fn, 'w').write(scr)
    t = time.time()
    try:
        p = subprocess.run(['Singular', '-q', fn], capture_output=True, text=True, timeout=timeout, stdin=subprocess.DEVNULL)
        out = p.stdout + p.stderr
    except subprocess.TimeoutExpired as e:
        out = (e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or '')) + '\nTIMEOUT\n'
    out = '\n'.join(l for l in out.splitlines() if 'redefining' not in l) + '\n'
    open(os.path.join(outdir, name + '.out'), 'w').write(out)
    dt = time.time() - t
    lines = out.splitlines()
    if any(l.lstrip().startswith('?') or 'error' in l for l in lines):
        return 'ERROR', 'singular error'
    fin = [l for l in lines if l.startswith('FINAL')]
    stage = [l for l in lines if l.startswith(('GB ', 'REALRAD', 'SATC', 'SATV', 'SATP', 'NRROOTS'))]
    if not fin:
        return 'TIMEOUT', 'after [%s] t=%.0f' % (stage[-1] if stage else 'start', dt)
    info = '%s; used=%d t=%.1f' % ('; '.join(stage), sum(l.startswith('USE') for l in lines), dt)
    if 'CONTRA' in out:
        return 'UNEMB', 'CONTRA ' + info
    if fin[0].split()[1] != '0':
        # positive-dimensional leftover: z3 on the saturated basis with the low-degree NZC
        import z3fin
        try:
            zr, used, zt, model = z3fin.fin(os.path.join(outdir, name + '.out'), tz3)
        except Exception as e:
            zr, used, zt, model = 'exc %r' % e, [], 0, None
        open(os.path.join(outdir, name + '.out'), 'a').write('Z3FIN %s nzc %s model %s\n' % (zr, used, model))
        info += ' z3fin=%s(%.1fs)' % (zr, zt)
        if zr == 'unsat':
            return 'UNEMB', info
        return ('SURV' if zr == 'sat' else 'LEFT'), info + ' ' + ' ; '.join(l for l in lines if 'SURVIVES' in l)
    if 'GB size 1 dim -1' in out:
        return 'UNEMB', 'GB={1} ' + info
    if 'SATC size 1 dim -1' in out:
        return 'UNEMB', 'SATC={1} ' + info
    if 'SATVA size 1 dim -1' in out:
        return 'UNEMB', 'SATVA={1} ' + info
    t = time.time()
    try:
        z = z3confirm(S, out, nzc, nzv, tz3)
    except Exception as e:
        z = 'exc %r' % e
    open(os.path.join(outdir, name + '.out'), 'a').write('Z3CONFIRM %s\n' % z)
    return 'UNEMB' if z == 'unsat' else 'RRONLY', 'z3confirm=%s(%.1fs) %s' % (z, time.time() - t, info)


def fmt(n, edges):
    return '%d %d %s' % (n, len(edges), ' '.join('%d-%d' % e for e in sorted(edges)))


def decide(idx, line, outdir, timeout, nbase, std='std'):
    n, edges = ksalg.parse(line)
    t0 = time.time()
    res = []
    bb = ksalg.best_bases(n, edges, nbase)
    if not bb:
        return 'OPEN', 'no triangle / disconnected'
    for bi, (npar, b) in enumerate(bb):
        S = ksalg.build(n, edges, b)
        if S is None:
            res.append(('SKIP', '', 'too many params %d' % npar)); continue
        name = 'g%03d_b%d' % (idx, bi)
        plan = 'base=%s params=%s' % (b, S.pv)
        open(os.path.join(outdir, name + '.plan'), 'w').write('%s\n%s\n%s\nsteps=%s\n' % (line.strip(), fmt(n, edges), plan, S.steps))
        if S.trivial:
            return 'UNEMB', '%s %s trivial-parallel %s' % (name, plan, S.trivial)
        if S.const:
            return 'UNEMB', '%s %s const-eq %s' % (name, plan, S.const)
        r, info = run(S, name, outdir, timeout, std)
        res.append((r, name, 'npar=%d tb=%.0f %s' % (npar, time.time() - t0, info)))
        if r in ('UNEMB', 'SURV', 'ERROR', 'RRONLY'):
            return r, name + ' ' + res[-1][2]
    return 'OPEN', ' || '.join('%s %s %s' % x for x in res)


def _job(a):
    idx, line, outdir, timeout, nbase = a
    try:
        r, info = decide(idx, line, outdir, timeout, nbase)
    except Exception as e:
        import traceback
        r, info = 'ERROR', repr(e) + traceback.format_exc()[-300:]
    return '%s %d %s | %s' % (r, idx, line.split()[-1] if not line.split()[0].isdigit() else 'edgelist', info)


if __name__ == '__main__':
    import multiprocessing
    opt = lambda f, d: int(sys.argv[sys.argv.index(f) + 1]) if f in sys.argv else d
    timeout, nbase, jobs = opt('-t', 120), opt('-k', 1), opt('-j', 8)
    outdir = sys.argv[sys.argv.index('-o') + 1] if '-o' in sys.argv else 'out'
    os.makedirs(outdir, exist_ok=True)
    lines = [(i, l, outdir, timeout, nbase) for i, l in enumerate(sys.stdin) if l.strip()]
    with multiprocessing.Pool(jobs) as pool:
        for res in pool.imap(_job, lines):
            print(res, flush=True)
