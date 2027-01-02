"""107zm. Count compatible singles at all planes of three controls."""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "base-types"))
from profiles import example, graph, rows
from cubic import product, seeds, system


def quadratic_zero(terms):
    c = [0,0]
    for x,y,z,d in terms:
        a = x*y*z*d
        if not a:
            continue
        # A nonzero x represents sign(x) times sqrt(2)^(|x|-1).
        b,r = divmod(abs(x)+abs(y)+abs(z)-3, 2)
        c[r] += (1 if a > 0 else -1)*(1 << b)
    return not any(c)


def cubic_zero(terms):
    c = [0,0,0]
    for x,y,z,d in terms:
        for i,t in enumerate(product(product(x,y),z)):
            c[i] += t*d
    return not any(c)


def planes(pts, zero):
    def common(x,y,z):
        return zero((x[i],y[(i+a)%3],z[(i-a)%3],a)
                    for i in range(3) for a in [-1,1])
    return {sum(1 << i for i,z in enumerate(pts) if common(x,y,z))
            for x,y in combinations(pts,2)}


def counts(name):
    if name == "cubic":
        g,bases,_ = system()
        pts = [v[-i:]+v[:-i] for v in seeds.values() for i in range(3)]
        zero = cubic_zero
    else:
        g,bases,_ = graph(name)
        pts = sorted(example(name))
        zero = quadratic_zero
    assert not any(rows(g,bases))
    singles = {s for f in bases for s in rows(g,[a for a in bases if a != f])}
    p = planes(pts,zero)
    internal = set(g.values())
    assert len(internal) == len(g) and internal <= p
    internal_min = min(sum(bool(x & s) for s in singles) for x in g)
    external_min = min(sum(not (m & s) for s in singles) for m in p-internal)
    result = len(bases),len(singles),internal_min,len(p-internal),external_min
    print(name,*result)
    return result


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions")
    assert counts("ck31") == (17,66,16,116,14)
    assert counts("peres33") == (16,200,58,184,50)
    assert counts("cubic") == (16,1096,244,363,307)
