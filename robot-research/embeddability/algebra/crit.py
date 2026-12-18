"""crit.py [-t SEC] OUTFILE...: critical-point finisher for a positive-dimensional leftover of decide.py.
G = saturated basis (LEFTBEGIN..LEFTEND), N = product of the NZC scalars of degree <= 2 (non-zero at every
embedding).  In Q[x,t]:  J = G + (1 - t*N);  primes Q_i = minAssGTZ(J).  Real embedding points give real
points of some V(Q_i).  A non-empty real algebraic set has a point nearest to u; for the prime Q of
codimension c this point makes all (c+1)-minors of [Jac(Q); grad |z-u|^2] vanish.  So if for every Q_i
the ideal K_i = Q_i + minors is zero-dimensional without real roots (exact count, nrRootsDeterm), or Q_i is
zero-dimensional without real roots, there is no real embedding.  Prints CRIT UNEMB / CRIT REALPOINT / CRIT INCONCLUSIVE."""
import sys, re, subprocess, os
TPL = '''LIB "primdec.lib"; LIB "rootsmr.lib";
ring r=0,(%(vars)s,t),dp;
ideal G = %(G)s;
poly N = %(N)s;
poly D = %(D)s;
ideal J = G, 1-t*N;
list L = minAssGTZ(J);
int i; int d; int c; int nr; int dk; ideal Q; ideal K; matrix M; int bad = 0; int real = 0;
for (i=1;i<=size(L);i++)
{
  Q = std(L[i]); d = dim(Q);
  if (d < 0) { continue; }
  if (d == 0) { nr = nrRootsDeterm(Q); printf("COMP %%s dim 0 vdim %%s realroots %%s", i, vdim(Q), nr); if (nr > 0) { real++; print(Q);} continue; }
  c = nvars(basering) - d;
  M = jacob(Q + ideal(D));
  K = std(Q + minor(M, c+1, Q));
  dk = dim(K);
  if (dk > 0) { printf("COMP %%s dim %%s crit dim %%s INCONCLUSIVE", i, d, dk); bad++; continue; }
  if (dk < 0) { printf("COMP %%s dim %%s crit empty", i, d); continue; }
  nr = nrRootsDeterm(K);
  printf("COMP %%s dim %%s crit vdim %%s realroots %%s", i, d, vdim(K), nr);
  print("KBEGIN"); print(K); print("KEND");
  if (nr > 0) { real++; }
}
if (real > 0) { print("CRIT REALPOINT"); } else { if (bad > 0) { print("CRIT INCONCLUSIVE"); } else { print("CRIT UNEMB"); } }
quit;
'''
def crit(outf, timeout=120, u=(3, -5, 7, 2, 11, -13)):
    out = open(outf).read(); sing = open(outf[:-4] + '.sing').read()
    G = out.split('LEFTBEGIN')[1].split('LEFTEND')[0].replace('\n', '')
    vars_ = re.search(r'ring r=0,\((.*?)\),dp', sing).group(1).split(',')
    N = []
    for m in re.finditer(r'^NZC\[(\d+)\] = (.*?); // pair', sing, re.M):
        p = m.group(2)
        d = max([sum(int(e or 1) for e in re.findall(r'x\d(?:\^(\d+))?', t)) for t in re.split(r'[+-]', p)] + [0])
        if d <= 2: N.append('(%s)' % p)
    D = '+'.join('(%s-(%d))^2' % (v, u[i]) for i, v in enumerate(vars_ + ['t']))
    fn = outf[:-4] + '.crit.sing'
    open(fn, 'w').write(TPL % dict(vars=','.join(vars_), G=G, N='*'.join(N) or '1', D=D))
    try:
        p = subprocess.run(['Singular', '-q', fn], capture_output=True, text=True, timeout=timeout, stdin=subprocess.DEVNULL)
        o = '\n'.join(l for l in (p.stdout + p.stderr).splitlines() if 'redefining' not in l)
    except subprocess.TimeoutExpired:
        o = 'CRIT TIMEOUT'
    open(outf[:-4] + '.crit.out', 'w').write(o + '\n')
    if any(l.lstrip().startswith('?') for l in o.splitlines()): return 'CRIT ERROR', o[:300]
    res = [l for l in o.splitlines() if l.startswith('CRIT')]
    return (res[-1] if res else 'CRIT ?'), ' | '.join(l for l in o.splitlines() if l.startswith('COMP'))
if __name__ == '__main__':
    to = 120
    a = sys.argv[1:]
    if a[0] == '-t': to = int(a[1]); a = a[2:]
    for f in a:
        print(f, *crit(f, to), flush=True)
