"""107za. The square-root-six obstruction and the completions of its marks."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[1]
Z = (0, 0)
T = (0, 1)  # t^2 = 4t+2
MASKS = [133376, 9476, 65602, 10384, 32840, 132288, 52, 808, 643,
         20864, 6178, 5129, 19968, 147466, 143872, 196624, 163844, 122913]
LISTS = [(0,), (1, 2), (3, 4), (5, 6), (9, 12, 14), (7, 8, 9),
         (10, 11, 12), (13, 14, 17), (15, 16, 17)]


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c+2*b*d, a*d+b*c+4*b*d


def dot(x, y):
    a, b, c = (mul(u, v) for u, v in zip(x, y))
    return add(add(a, b), c)


def cross(x, y):
    return tuple(sub(mul(x[i-2], y[i-1]), mul(x[i-1], y[i-2])) for i in range(3))


def vec(*a):
    return tuple((v, 0) if isinstance(v, int) else v for v in a)


def support():
    V = [
        vec(1,-1,1), vec(1,1,-1), None, vec(1,1,1), None, vec(-1,1,1), None,
        vec(0,1,-1), vec(0,1,1), vec(1,0,0), vec(1,0,1), vec(1,0,-1),
        vec(0,1,0), vec(1,-1,0), vec(0,0,1), vec(1,-1,T),
        vec(T,(0,-1),-2), vec(1,1,0)
    ]
    for v, i, j in [(2,1,16), (4,3,15), (6,2,4)]:
        V[v] = cross(V[i], V[j])
    return V


def graph(V):
    A = [set() for _ in V]
    for i, j in combinations(range(len(V)), 2):
        assert cross(V[i], V[j]) != (Z,Z,Z)
        if dot(V[i], V[j]) == Z:
            A[i].add(j)
            A[j].add(i)
    B = [(i,j,k) for i,j,k in combinations(range(len(V)), 3)
         if j in A[i] and k in A[i] & A[j]]
    return A,B


def colouring(A, B, S):
    for b in B:
        if S.isdisjoint(b):
            break
    else:
        return S
    for v in b:
        if not A[v] & S:
            result = colouring(A, B, S | {v})
            if result:
                return result
    return None


def main():
    read = runpy.run_path(str(ROOT/'flat-data/check.py'))['read']
    lines = (ROOT/'flat-data/flat13.txt').read_text().splitlines()
    V = support()
    A, B = graph(V)
    assert [sum(1 << u for u in a) for a in A] == MASKS
    assert B == sorted(LISTS[4:])
    weights = Counter(v for b in LISTS for v in b)
    assert all(weights[i] == 1+int(i in {9,12,14,17}) for i in range(18))
    nums = Counter()

    def visit(i, S, s):
        if i == 18:
            nums[s] += 1
            return
        visit(i+1, S, s)
        if A[i].isdisjoint(S):
            visit(i+1, S | {i}, s+weights[i])
    visit(0, set(), 0)
    assert max(nums) == 7 and nums[7] == 84
    print('weight counts', sorted(nums.items()))
    N = V + [cross(V[i], V[i+1]) for i in (1, 3, 5)]
    examples = Counter()
    for i, j in combinations(range(18, 21), 2):
        k = 18+19+20-i-j
        x = cross(N[i], N[j])
        p = cross(N[0], x)
        q = cross(N[0], p)
        y = cross(q, N[k])
        W = N + [x, p, q, y]
        C, D = graph(W)
        assert D == sorted(B + [(0,22,23), (1,2,18), (3,4,19), (5,6,20)])
        assert C[21] == {i,j,22} and C[24] == {k,23}
        assert all(not C[v] & ({18,19,20,22,23}-{v}) for v in (18,19,20))
        assert not C[0] & {18,19,20}
        pairs = [(r,v) for r in (21,24) for v in sorted(C[r])]
        common = cross(x,y)
        enlarged = W + [common, cross(x,common), cross(y,common)]
        enlarged += [cross(W[v], W[r]) for r,v in pairs]
        G, _ = graph(enlarged)
        assert G[25] == {21,24,26,27}
        assert G[26] == {21,25} and G[27] == {24,25}
        assert all(G[h] == {u,v} for h,(u,v) in enumerate(pairs,28))
        for skip in (i, j, 22, k, 23):
            R = W + [cross(W[v], W[r]) for r in (21,24) for v in sorted(C[r]) if v != skip]
            E, F = graph(R)
            assert all(len(E[a]) == 2 for a in range(25, 29))
            assert len(F) == 13 and [b for b in F if {21,24}.isdisjoint(b)] == D
            colour = colouring(E, F, set())
            assert colour
            assert all(len(colour.intersection(b)) == 1 for b in F)
            assert all(not colour & E[u] for u in colour)
            if skip in (k, 23):
                examples['threefold'] += 1
                continue
            r = Counter(v for b in F for v in b)
            assert Counter(r.values()) == {1: 19, 2: 10}
            assert all(E[i] & E[j] for i,j in combinations(range(29),2)
                       if r[i] == r[j] == 2 and i in E[j])
            line = ' '.join(','.join(map(str, b)) for b in F)
            pattern = 406 if skip == 22 else 360
            assert read(line, 13, 29) == read(lines[pattern-1], 13, 29)
            examples[pattern] += 1
    assert examples == {360: 6, 406: 3, 'threefold': 6}
    print('colourable completions', dict(examples))


if __name__ == '__main__':
    main()
