"""Generate repeated-interior blocks for six side centres."""
from itertools import permutations, product, combinations

E = list(combinations(range(4), 2))
Star = [tuple(i for i, e in enumerate(E) if j in e) for j in range(4)]
Actions = [tuple(E.index(tuple(sorted((p[u], p[v])))) for u, v in E)
           for p in permutations(range(4))]


def patterns():
    options = []
    for star in Star:
        pairs = list(combinations(star, 2))
        options.append([tuple(x for i, x in enumerate(pairs) if m >> i & 1)
                        for m in range(8)] + [(star,)])
    for choice in product(*options):
        blocks = sorted(sum(choice, ()))
        if any(sorted(tuple(sorted(j[x] for x in t)) for t in blocks) < blocks
               for j in Actions):
            continue
        yield [(h, sum(1 << x for x in t)) for h, row in enumerate(choice) for t in row]


if __name__ == '__main__':
    for w in patterns():
        print(len(w), *(i for b in w for i in b))
