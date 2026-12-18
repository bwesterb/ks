"""Soundness test of lazy.find: library graphs must be refuted (never 'sat?');
graphs that embed.check proves embeddable (library graph minus one edge) must never be refuted."""
import sys, random, multiprocessing, collections
import embed, lazy, oracle
multiprocessing.set_start_method('fork')
rnd = random.Random(5)
lines = [l for l in sys.stdin if l.strip()]
rnd.shuffle(lines)
c = collections.Counter()
for line in lines[:int(sys.argv[1])]:
    n, edges = embed.parse(line)
    r = oracle.find_proc(n, edges, 3, None)[0]
    c['full:' + r] += 1
    e = rnd.choice(edges); sub = [f for f in edges if f != e]
    r2 = oracle.find_proc(n, sub, 3, None)[0]
    if r2 == 'unsat':
        r3 = embed.check(n, sub, 20)[0]
        c['minus-edge: lazy unsat, embed ' + r3] += 1
        if r3 == 'sat': print('SOUNDNESS BUG', embed.fmt(n, sub))
    else:
        c['minus-edge:' + r2] += 1
print(sorted(c.items()))
