"""soundtest.py N LIB: library graphs minus one random edge (and ks graphs); wherever embed.check (z3,
embed.py encoding) says sat, decide.py must NOT say UNEMB; where it says unsat we should agree."""
import sys, random, collections, multiprocessing, os
sys.path.insert(0, '/home/claude/scm/ks/code/comp8')
import embed, decide, ksalg
multiprocessing.set_start_method('fork')
rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 7)
lines = [l for l in open(sys.argv[2]) if l.strip()]
rnd.shuffle(lines)
os.makedirs('out_sound%s' % (sys.argv[3] if len(sys.argv) > 3 else ''), exist_ok=True)
c = collections.Counter()
for i, line in enumerate(lines[:int(sys.argv[1])]):
    n, edges = embed.parse(line)
    if '-full' in sys.argv: sub = edges
    else:
        e = rnd.choice(edges); sub = [f for f in edges if f != e]
        used = sorted(set(x for f in sub for x in f)); idx = {v: j for j, v in enumerate(used)}
        n = len(used); sub = [(idx[a], idx[b]) for a, b in sub]
    l2 = embed.fmt(n, sub)
    r1 = embed.check(n, sub, 10)[0]
    r2, info = decide.decide(i, l2, 'out_sound%s' % (sys.argv[3] if len(sys.argv) > 3 else ''), 20, 1)
    c[(r1, r2)] += 1; print('RES', r1, r2, flush=True)
    if (r1 == 'sat' and r2 == 'UNEMB') or (r1 == 'unsat' and r2 == 'SURV'): print('MISMATCH', r1, r2, l2, info, flush=True)
    elif r1 == 'unknown' or r2 not in ('UNEMB', 'SURV'): print('note', r1, r2, info[:200], flush=True)
print(sorted(c.items()))
