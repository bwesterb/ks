"""107zze. Count possible missed bases in the three standard controls."""
from sector_controls import graph, rows, system


def counts(name):
    g,bases,_ = system() if name == 'cubic' else graph(name)
    assert not any(rows(g,bases))
    def private_three(x):
        return g[x].bit_count() == 3 and sum(bool(x&b) for b in bases) == 1
    exceptional = [b for b in bases if all(private_three(x) for x in g if b&x)]
    singles = {b: len(set(rows(g,[a for a in bases if a != b]))) for b in bases}
    gcount = sum(b not in exceptional and n > 0 for b,n in singles.items())
    print(name,len(bases),sum(singles.values()),len(exceptional),gcount,min(singles.values()))
    return gcount


if __name__ == '__main__':
    for name in ('ck31','peres33','cubic'):
        counts(name)
