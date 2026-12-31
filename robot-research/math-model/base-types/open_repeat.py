"""056bp19 and 056bp20. Generate one-repeat miss sets and their symmetries."""
from itertools import permutations, product, combinations
import sys

N = range(7)
PAIRS = list(combinations(N, 2))


def frames(mask, extra, miss, mode):
    # Delete one X basis. Three remaining misses require all
    # slots to participate and the misses to form a matching.
    size = len(mask) + len(miss)
    if size < 3:
        return False
    if size == 3:
        if not mode or len(extra) < 2:
            return False
        if len(mask) > 1 or len(set(sum(miss, ())) | mask) != 2*len(miss) + len(mask):
            return False
    # Delete in addition one singleton. Seven-basis tests.
    for i in N:
        d = int(i in mask) + sum(i in q for q in miss)
        k = len(mask) + len(miss) - d
        if k < 1:
            return False
        if k == 1 and (not extra - {i} or d < 2):
            return False
    return True


def generate(mode):
    # Modes 1 and 2 fix the target of an extra from x in row 2.
    start = int(bool(mode))
    for j in ((4, 5, 6), (4,), (4, 5))[mode]:
        for a, b in product(range(j - 2), repeat=2):
            if a + b > j - 1 or b > a:
                continue
            for z in range(b + 1):
                aa = set(range(start, start + a))
                bb = set(range(start, start + z)) | set(range(start + a, start + a + b - z))
                sym = []
                for p in permutations(N):
                    if mode and p[0]:
                        continue
                    a1 = {p[i] for i in aa}
                    b1 = {p[i] for i in bb}
                    if a1 == aa and b1 == bb:
                        sym.append((0,) + p)
                    if a1 == bb and b1 == aa:
                        sym.append((1,) + p)
                seen = set()
                for miss in combinations(PAIRS, j - a - b):
                    if miss in seen:
                        continue
                    if not frames(aa, bb, miss, mode) or not frames(bb, aa, miss, mode):
                        continue
                    # Seven singletons. In the equality case each
                    # further X basis must miss at least two of them.
                    if len(miss) == 1 and (a < 2 or b < 2):
                        continue
                    stabilizer = []
                    for h in sym:
                        p = h[1:]
                        image = tuple(sorted(tuple(sorted((p[i], p[k])))
                                             for i, k in miss))
                        seen.add(image)
                        if image == miss:
                            stabilizer.append(h)
                    edges = ([(0, i+2) for i in aa] + [(1, i+2) for i in bb]
                             + [(i+2, k+2) for i, k in miss])
                    yield j, edges, stabilizer


if __name__ == "__main__":
    assert sys.argv[1:] in ([], ["partners"])
    for mode in ((2,) if sys.argv[1:] else (0, 1)):
        for j, miss, s in generate(mode):
            print(mode, j, *(x for q in miss for x in q), len(s),
                  *(x for q in s for x in q))
