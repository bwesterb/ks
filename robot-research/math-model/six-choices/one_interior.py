"""097d. An independent set of five blockers and one interior."""
from itertools import permutations, product, combinations, combinations_with_replacement
import sys

# The first three edges encode negative blockers at labels 1,2,3.
# The other three encode positive blockers at labels 3,2,1.
E = list(combinations(range(4), 2))
P = [(0,) + p for p in permutations((1, 2, 3))]


def trans(e, p):
    return E.index(tuple(sorted(p[v] for v in E[e])))


def label(e):
    a, b = E[e]
    return a ^ b


def forms(t, minimum):
    degrees = [u for u in product(range(minimum, t-9), repeat=6) if sum(u) == t-1]
    for tail in combinations_with_replacement(range(6), 2):
        X = tuple(sorted((3, 4, 5) + tail))
        if min(tuple(sorted(trans(e, p) for e in X)) for p in P) < X:
            continue
        for R, Q in product(degrees, product((0, 1), repeat=5)):
            # Every label needs a side at a positive blocker.
            if any(not any(label(e) == i and e >= 3 and m > q for e, m, q in zip(X, R, Q))
                   for i in range(1, 4)):
                continue
            if any(sum(q for e, q in zip(X, Q) if label(e) == i) > t-11
                   for i in range(1, 4)):
                continue
            # A lists the labels of sides at the selected interior D.
            # O lists the omitted octants of entirely interior triples at D.
            for H in range(8):
                A = tuple(i+1 for i in range(3) if H >> i & 1)
                if len(A) > R[5]:
                    continue
                for O in combinations_with_replacement(range(1, 4), R[5]-len(A)):
                    if any(i not in A and i-1 not in X and
                           any(j != i and j not in O for j in range(1, 4))
                           for i in range(1, 4)):
                        continue
                    choices = [[-1] + [i for i, (e, q) in enumerate(zip(X, Q))
                                       if e >= 3 and label(e) == a and q] for a in A]
                    for old in product(*choices):
                        if R[5] == 1 and -1 in old:
                            continue
                        K = tuple((e, q, int(i in old), R[i])
                                  for i, (e, q) in enumerate(zip(X, Q)))
                        shape = K, A, O
                        acts = []
                        # X was minimised first. Compare decorated lists
                        # only under permutations preserving X.
                        for pi in P:
                            tr = (tuple(sorted((trans(e, pi), q, d, m) for e, q, d, m in K)),
                                  tuple(sorted(pi[a] for a in A)),
                                  tuple(sorted(pi[o] for o in O)))
                            if tuple(x[0] for x in tr[0]) == X and tr < shape:
                                break
                            if tr == shape:
                                acts.append(pi)
                        else:
                            yield K, A, O, acts


def rows(k, a, o):
    # Centre, D-side label or 0, unassigned interior slots.
    r = []
    for i, (e, q, d, m) in enumerate(k):
        for _ in range(m-q):
            r.append((i, 0, E[e]))
    for h in a:
        r.append((5, h, (h,)))
    for h in o:
        r.append((5, 0, tuple(j for j in range(1, 4) if j != h)))
    return r


def maps(k, r, acts):
    groups = sorted(set(r))
    target = {z: tuple(j for j, x in enumerate(r) if x == z) for z in groups}
    for pi in acts:
        trk = tuple((trans(e, pi), q, d, m) for e, q, d, m in k)
        for p in permutations(range(5)):
            if any(k[p[i]] != trk[i] for i in range(5)):
                continue
            pp = p + (5,)
            trr = tuple((pp[i], pi[h], tuple(sorted(pi[u] for u in w))) for i, h, w in r)
            assert sorted(trr) == sorted(r)
            source = [tuple(j for j, x in enumerate(trr) if x == z) for z in groups]
            for batch in product(*(permutations(target[z]) for z in groups)):
                row = [0]*len(r)
                for src, dst in zip(source, batch):
                    for i, j in zip(src, dst):
                        row[i] = j
                yield pi, tuple(row)


def emit(t):
    count = 0
    assert t in (12, 13, 14)
    for k, a, o, acts in forms(t, 2 if t == 14 else 1):
        r = rows(k, a, o)
        images = list(maps(k, r, acts))
        assert images[0] == (tuple(range(4)), tuple(range(len(r))))
        print(len(r), *(x for item in k for x in item))
        for i, h, w in r:
            print(i, h, ''.join(str(u) for u in w))
        print(len(images))
        for pi, v in images:
            print(*pi, *v)
        count += 1
    print(count, file=sys.stderr)


if __name__ == '__main__':
    emit(int(sys.argv[1]))
