"""Finiteness tests for the five-ray starts of 069e. Requires python-flint."""
from collections import Counter
from itertools import combinations
import sys

from flint import fmpz_mpoly_ctx
from path_polynomials import graph, starts, equations

CTX = fmpz_mpoly_ctx.get(['z', 'x', 'y'])
DATA = (CTX.constant(0), CTX.constant(1), *CTX.gens())


def signs(p):
    """Fixed sign at z>0, at z<0, and a nowhere-zero coefficient in z."""
    plus, minus = set(), set()
    coefficients = {}
    for (i, _, _), c in p.terms():
        plus.add(c > 0)
        minus.add((c > 0) ^ (i % 2 == 1))
        coefficients.setdefault(i, set()).add(c > 0)
    return len(plus) == 1, len(minus) == 1, any(len(a) == 1 for a in coefficients.values())


def estimate(option):
    """Try small expressions first. Only changes the order of the search."""
    key, steps = option
    a, b, u, w, v = key
    weights = {a: 1, b: 1, u: 1, v: 1, w: 4}
    extra = []
    for i, j, k, row in steps:
        weights[i] = weights[j]+weights[k]+1
        for ell in row:
            extra.append(weights[i]+weights[ell]+1)
    return sum(sorted(extra)[:3]), max(weights.values())


def prepare(g, option):
    key, steps = option
    assert key[3] not in g[key[2]]
    polys = []
    plus = minus = finite_fibre = False
    for p in equations(key, steps, DATA):
        if len(p) > 3200:
            break
        p = p // p.term_content()
        a, b, c = signs(p)
        plus |= a
        minus |= b
        finite_fibre |= c
        if plus and minus:
            return 'impossible', []
        polys.append(p)
    if not finite_fibre:
        return 'skip', []
    polys.sort(key=lambda q: (q.degrees()[0]+1)*(q.total_degree()+1))
    return 'project', polys


def eliminants(polys):
    q = []
    for p in polys:
        if p.degrees()[0] == 0:
            yield p
        else:
            q.append(p)
    for i in range(1, len(q)):
        for j in range(i):
            p = q[j].resultant(q[i], 0)
            if p:
                yield p // p.term_content()


def finite(polys):
    common = None
    for p in eliminants(polys):
        if common is None:
            common = p
            continue
        common = common.gcd(p)
        if signs(common)[0]:
            return True
        if len(common) <= 65 and all(signs(f)[0] for f, _ in common.factor()[1]):
            return True
    return False


def cost(polys):
    if len(polys) < 3:
        return 10**12
    return sum((q.degrees()[0]+1)*(q.total_degree()+1) for q in polys[:3])


def solve(s):
    g = graph(s)
    options = sorted(starts(g, 3), key=estimate)
    chosen = []
    for option in options:
        if estimate(option)[0] > 400:
            continue
        tag, polys = prepare(g, option)
        if tag == 'impossible':
            return 'sign', option[0]
        if tag == 'skip':
            continue
        chosen.append((cost(polys), option[0], polys))
        if cost(polys) < 120:
            break
    for _, key, polys in sorted(chosen)[:2]:
        if finite(polys):
            return 'finite', key
    return 'unknown', None


def add_edge(s, i, j):
    i, j = sorted((i, j))
    k, offset = divmod(j*(j-1)//2+i, 6)
    bit = 1 << (5-offset)
    assert not (ord(s[k+1])-63) & bit
    return s[:k+1]+chr(ord(s[k+1])+bit)+s[k+2:]


def exceptions(s, key):
    # If u or w is the missing third axis, a four-ray path suffices.
    # An existing path of length three rules out this new perpendicular.
    g = graph(s)
    a, b, u, w, v = key
    for i in (u, w):
        if not any(g[j] & g[b] for j in g[i]):
            yield add_edge(s, i, b)


if __name__ == '__main__':
    counts = Counter()
    for line in sys.stdin:
        tag, s = line.split()
        assert tag in ('0', '6')
        if tag == '6':
            continue
        answer, key = solve(s)
        if key is not None:
            for t in exceptions(s, key):
                print(t)
                counts['exception'] += 1
        else:
            print('Unknown', s, file=sys.stderr)
        counts[answer] += 1
    print(counts, file=sys.stderr)
