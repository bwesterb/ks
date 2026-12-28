"""check.py : colours every set here in all ways.  Which rays are always 1, which never?  Does a base fit on three rays that are always 1?  Colourings in whole numbers; no libraries."""
import glob, itertools, math, os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
def cross(a, b): return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0])
def unit(a): l = math.sqrt(sum(x * x for x in a)); return [x / l for x in a]
def frames(w1, w2, w3):
    """bases a, b, c with a, b, c perpendicular to w1, w2, w3: with a = cos t p + sin t q, solve (a.w2)(a.w3) = w2.w3"""
    dot = lambda a, b: sum(x * y for x, y in zip(a, b))
    p = unit(cross(w1, unit((.3, .7, .64)))); q = cross(w1, p); p2, q2, p3, q3 = dot(p, w2), dot(q, w2), dot(p, w3), dot(q, w3)
    c, s = (p2 * p3 - q2 * q3) / 2, (p2 * q3 + q2 * p3) / 2; x = (dot(w2, w3) - (p2 * p3 + q2 * q3) / 2) / math.hypot(c, s)
    if abs(x) > 1 + 1e-9: return
    d = math.acos(max(-1, min(1, x)))
    for e in ((d, -d) if d > 1e-6 else (d,)):
        t = (math.atan2(s, c) + e) / 2; a = [math.cos(t) * u + math.sin(t) * v for u, v in zip(p, q)]; b = unit(cross(a, w2)); yield a, b, cross(a, b)
for f in sorted(glob.glob('*-1-on-*.txt')):
    R = [tuple(map(int, l.split())) for l in open(f) if l.strip() and l[0] != '#']; n = len(R); dot = lambda a, b: sum(x * y for x, y in zip(a, b))
    A = [{j for j in range(n) if j != i and dot(R[i], R[j]) == 0} for i in range(n)]; T = [t for t in itertools.combinations(range(n), 3) if t[1] in A[t[0]] and t[2] in A[t[0]] and t[2] in A[t[1]]]
    C = []
    def go(one, zero, i):
        while i < len(T) and one & set(T[i]): i += 1
        if i == len(T): C.append(one); return
        for v in T[i]:
            if v not in zero: go(one | {v}, zero | A[v], i + 1)
    go(frozenset(), frozenset(), 0); C = set(C)   # a ray in no base may be 1 whenever its neighbours are all 0
    W = [v for v in range(n) if all(v in c for c in C)]; N = [v for v in range(n) if not any(v in c or not A[v] & c for c in C)]
    def fits(a, b, c):   # cosines x, y, z: x^2 + y^2 + z^2 + 2xyz <= 1, in whole numbers up to a square root
        aa, bb, cc = dot(a, a), dot(b, b), dot(c, c); ab, ac, bc = dot(a, b), dot(a, c), dot(b, c)
        return ab * ab * cc + ac * ac * bb + bc * bc * aa + 2 * ab * ac * bc <= aa * bb * cc
    k = sum(fits(*(R[v] for v in t)) for t in itertools.combinations(W, 3)); loose = 0
    U = [[x / math.sqrt(dot(r, r)) for x in r] for r in R]
    for t in itertools.combinations(W, 3):
        for B in frames(*(U[v] for v in t)):          # do the three rays lie outside the set, with no other right angle to it?
            z = [abs(dot(b, u)) for b in B for u in U]; loose += max(z) < 1 - 1e-9 and sum(x < 1e-7 for x in z) == 3
    print(f, n, 'rays', sum(map(len, A)) // 2, 'pairs', len(T), 'bases;', len(C), 'colourings; always 1:', [R[v] for v in W], '; never 1:', len(N), '; triples on which a base fits:', k, '; bases of three new rays with only these three right angles:', loose)
