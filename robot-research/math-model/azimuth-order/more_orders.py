"""057zg. Circular orders of five untouched triples with up to five pairs."""
from itertools import combinations, product
from shared_orders import partitions


def rotate_min(sig):
    return min(sig[i:] + sig[:i] for i in range(len(sig)))


def layouts(q):
    for sizes in product(range(6), repeat=q):
        if sizes[0] != min(sizes):
            continue
        singles = 15 - sum(sizes)
        if singles < 0:
            continue
        # A paired group with weight zero or one requires both
        # horizontals to occur again. At most two repetitions.
        lower = 2*q + 4*sizes.count(0) + 3*sizes.count(1)
        if lower > 14 + min(sizes.count(5), 2):
            continue
        # Gap i counts the singleton positions AFTER pair i.
        for cuts in combinations(range(singles+q-1), q-1):
            div = (-1,) + cuts + (singles+q-1,)
            sig = tuple((w, j-i-1) for i, j, w in zip(div, div[1:], sizes))
            if rotate_min(sig) < sig:
                continue
            rev = tuple((w, sig[i-1][1]) for i, (w, _) in enumerate(sig))[::-1]
            if rotate_min(rev) < sig:
                continue
            groups = sum(([w] + [1]*gap for w, gap in sig), [])
            for _, triples in partitions(groups):
                yield sig, triples


if __name__ == '__main__':
    for q in range(1, 6):
        for sig, triples in layouts(q):
            print(q, *sum(sig, ()), *sum(triples, ()))
