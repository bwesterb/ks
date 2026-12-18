"""z3fin.py OUTFILE... : z3 on the saturated Groebner basis (between GBBEGIN/GBEND) of a decide.py run:
   G = 0  and  c != 0 for every NZC scalar of degree <= MAXDEG (read from the .sing file)."""
import sys, re, time, z3
def z3poly(txt, X):
    assert '/' not in txt
    return eval(txt.replace('^', '**'), {'__builtins__': {}}, X)
def fin(outf, timeout=60, maxdeg=2, extra=()):
    out = open(outf).read(); sing = open(outf[:-4] + '.sing').read()
    X = {'x%d' % i: z3.Real('x%d' % i) for i in range(6)}
    gb = [g for g in out.split('GBBEGIN')[1].split('GBEND')[0].replace('\n', '').split(',') if g.strip()]
    s = z3.Solver(); s.set('timeout', timeout * 1000)
    for g in gb: s.add(z3poly(g, X) == 0)
    used = []
    for m in re.finditer(r'^NZC\[(\d+)\] = (.*?); // pair (\d+),(\d+)', sing, re.M):
        p = m.group(2)
        d = max([sum(int(e or 1) for e in re.findall(r'x\d(?:\^(\d+))?', t)) for t in re.split(r'[+-]', p)] + [0])
        if d <= maxdeg or int(m.group(1)) in extra:
            s.add(z3poly(p, X) != 0); used.append(int(m.group(1)))
    t = time.time(); r = s.check()
    if r == z3.sat:
        # low-degree conditions were not enough: add every non-degeneracy condition
        for m in re.finditer(r'^NZC\[(\d+)\] = (.*?); // pair', sing, re.M):
            if int(m.group(1)) not in used: s.add(z3poly(m.group(2), X) != 0)
        for m in re.finditer(r'^NZV\[(\d+)\] = ideal\((.*?)\); // pair', sing, re.M):
            s.add(z3.Or([z3poly(c, X) != 0 for c in m.group(2).split(',') if c.strip() != '0']))
        used = 'all'
        r = s.check()
    return str(r), used, time.time() - t, (s.model() if r == z3.sat else None)
if __name__ == '__main__':
    for f in sys.argv[1:]:
        r, used, dt, m = fin(f)
        print(f, r, 'nzc', used, '%.1f' % dt, m, flush=True)
