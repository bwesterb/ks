"""Directed angular checks and integer budgets for 031e."""
from check_triangles import centre_budget  # also adds flat-winners to the path
from check import A, B, table, report
from check_centres import quarter
from check_33 import single, K
from enclosures import f, pi, S

SUR = 34100
WEAK = 122370


def budgets():
    rows = centre_budget()
    assert len(rows) == 6
    keep = []
    for m, k, cc, v, d, dmax in rows:
        print(m, k, cc, v, d, dmax)
        assert d == dmax
        if cc or min(k) < 3:
            continue
        v -= d*(A-B)
        v -= k[:2].count(3)*(530500-461580-2*SUR)
        v -= k[2:].count(3)*(540480-437450-3*SUR)
        keep.append((m, d, 14-sum(m)+d, v))
    print('after tightening', keep)
    assert keep == [((2, 2, 3, 3), 0, 4, 20220),
                    ((2, 2, 4, 4), 1, 3, 3148),
                    ((2, 3, 3, 4), 1, 3, 13118)]


def plain_single(n, r, s, cap):
    h = table(n, r, s)
    base = [e[0] for e in table(n, 1000, 1000)]
    m = [max(base[i], base[i-n]) for i in range(2*n)]
    upper = max(sum(max(0, h[j-2*i][1]-m[j]) for j in range(2*n))
                for i in range(n//4+1))
    report('plain single', n, upper, 0, cap)


def adaptive(n):
    assert n % 40 == 0
    base = table(n, 1000, 1000)
    strong = table(n, 1040, 1000)
    m = [max(base[i][0], base[i-n][0]) for i in range(2*n)]

    def gain(i, h):
        return [max(0, h[j-2*i][1]-m[j]) for j in range(2*n)]

    def pair(x, y):
        return sum(map(max, x, y))

    end, cut = n//2, n//40
    ordinary = [gain(i, base) for i in range(end+1)]
    inside = range(cut, end+1-cut)
    boosted = [gain(i, strong) for i in inside]
    near = max(pair(x, y) for x in ordinary[:cut+1] for y in ordinary)
    one = max(pair(x, ordinary[j]) for x in boosted for j in inside)
    two = max(pair(x, y) for i, x in enumerate(boosted) for y in boosted[i:])
    report('near', n, near, 0, 163000)
    report('one', n, one, 0, 209060)
    report('two', n, two, 0, 233000)


def centres():
    # Raw sample bounds in 026 and 031b. Recompute with their samplers,
    # applying the improved curvature correction of 031e.
    import check
    import check_anchor

    def tighter(name, n, samples, central, allow):
        assert central
        raw = -(-samples*check.UNIT//(2*n*check.SCALE))
        error = -(-25000000//(n*n))
        cap = {438000: 437450, 462180: 461580}.get(allow, allow)
        print(name, raw, '+', error, '<=', cap)
        assert raw+error <= cap

    check.report = check_anchor.report = tighter
    try:
        check.shared(224)
        check_anchor.anchor(320, 1037, (337500, 462180))
    finally:
        check.report = check_anchor.report = report


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    budgets()
    centres()
    plain_single(1280, 1037, 1000, A+SUR)
    plain_single(768, 1000, 1040, WEAK)
    single(2048, 1000, 1000, A)
    single(1280, 1037, 1000, A+SUR)
    single(1024, 1000, 1040, WEAK)
    quarter(400, 1037, 1, 2, 207000)
    adaptive(400)
    assert (4*f(pi/8)-f(pi/2)).hi*10**7 <= 190765*S
    assert min(2*WEAK-A-B, WEAK+A+SUR-207000) >= K
    assert A+B+SUR-207000 >= 8864
    assert A+B-163000 >= 8864
    assert A+B+(A-WEAK)-209060 >= 5850
    assert A+B+2*(A-WEAK)-233000 >= 8864
    assert 2*5850+8864 > 20220
    assert 150*K//1000-40 > 20220-2*5850
