"""Finite rational certificate for 024c. Run python3 -B paths.py.

P, Q and S are the three orderings in the note. Digits in a word
are *positions* in one ordering. No coordinates of KS examples used.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import gcd


P, Q, S = (0, 1, 2), (0, 2, 1), (1, 0, 2)
MIXED = {'01', '11', '12'}
ORDERS = (P, Q, S)


def mul(*factors):
    """Multiply monomials by adding exponent vectors."""
    return tuple(map(sum, zip(*factors)))


def inv(f):
    return tuple(-a for a in f)


def primitive(f):
    """Equivalent equality to one, since all factors are positive."""
    g = gcd(*f)
    if not g:
        return f
    reduced = tuple(a // g for a in f)
    return min(reduced, inv(reduced))


# Factors r, t, 1+r, 1+t, 1+rt, 1+r+rt.
r, t, plus_r, plus_t, plus_rt, total = (
    tuple(int(i == j) for j in range(6)) for i in range(6))
numer = ((0,) * 6, r, mul(r, t))
complement = (mul(r, plus_t), plus_rt, plus_r)


def half_exponents(f):
    # On r = 1/(1+t), use t, 1+t, 2+t, 1+2t, 2.
    a, b, c, d, e, f = f
    return (b, d-a-c-e, c, e, f)


def parameters(order):
    i, j, k = order
    h = [mul(complement[l], inv(numer[l])) for l in order]
    d = {
        (0, 1): mul(numer[k], total, inv(complement[i]), inv(complement[j])),
        (0, 2): mul(numer[i], numer[k], inv(complement[i]), inv(complement[k])),
        (1, 2): mul(numer[i], total, inv(complement[j]), inv(complement[k]))
    }
    return h, d


def path(order, seq):
    h, d = parameters(order)
    x = h[seq[0]]
    steps = []
    for a, b in zip(seq, seq[1:]):
        x = mul(x, d[min(a, b), max(a, b)])
        steps.append(x)
    return mul(x, h[seq[-1]]), steps[:-1]


@cache
def words(order, half, cap):
    """All candidates up to reversal. Each interior letter costs at least one."""
    assert not half or order[0] == 0
    h, _ = parameters(order)

    def convert(k):
        return primitive(half_exponents(k) if half else k)

    out = {}
    for length in range(2, cap + 3):
        for seq in product(range(3), repeat=length):
            if seq > seq[::-1] or any(a == b for a, b in zip(seq, seq[1:])):
                continue
            word = ''.join(map(str, seq))
            ends = word[0] + word[-1]
            if ends == '02' or (half and ends not in MIXED):
                continue
            collision, xs = path(order, seq)
            discounts = [(convert(mul(x, h[b])), convert(mul(x, inv(h[b]))))
                         for b, x in zip(seq[1:-1], xs)]
            out[word] = convert(collision), discounts
    return out


class Box:
    """Closed rational intervals. The true parameters are strictly positive."""

    def __init__(self, lo, hi, w):
        self.half = len(lo) == 1
        self.point = lo == hi
        self.lo = lo
        self.hi = hi
        self.w = w

        def factors(point):
            if self.half:
                y, = point
                return (y, w+y, 2*w+y, w+2*y, 2)
            x, y = point
            return (x, y, w+x, w+y, w*w+x*y, w*w+w*x+x*y)

        self.low = factors(lo)
        self.high = factors(hi)
        self.degrees = (1, 1, 1, 1, 0) if self.half else (1, 1, 1, 1, 2, 2)
        self.memo = {}

    def compare(self, k, upper=False, num=1, den=1):
        # Sign of an integer cross product for lower or upper bound vs num/den.
        a, b = (self.high, self.low) if upper else (self.low, self.high)
        degree = sum(e*d for e, d in zip(k, self.degrees))
        left = den * self.w ** max(0, -degree)
        right = num * self.w ** max(0, degree)
        for power, x, y in zip(k, a, b):
            if power > 0:
                left *= x ** power
            elif power < 0:
                right *= y ** (-power)
        return left - right

    def possible(self, k):
        if k not in self.memo:
            self.memo[k] = self.compare(k) <= 0 <= self.compare(k, True)
        return self.memo[k]

    def feasible(self, data, cap):
        """Necessary conditions using the least possible cost in this box."""
        for word, (collision, discounts) in data.items():
            if not self.possible(collision):
                continue
            costs = []
            for ch, (a, b) in zip(word[1:-1], discounts):
                if self.half and ch == '0':
                    # The intrinsic pair is already represented by a root.
                    if not any(a) or (self.point and self.possible(a)):
                        break
                    costs.append(2)
                else:
                    costs.append(1 if self.possible(a) or self.possible(b) else 2)
            else:
                if sum(costs) <= cap:
                    yield word, tuple(costs)

    def inside(self, outer):
        return all(a*outer.w >= b*self.w for a, b in zip(self.lo, outer.lo)) and \
               all(a*outer.w <= b*self.w for a, b in zip(self.hi, outer.hi))


def survivors(half, depth):
    def descend(lo, w, lists):
        box = Box(lo, tuple(x+1 for x in lo), w)
        next_lists = []
        for data in lists:
            passed = {word: data[word] for word, _ in box.feasible(data, 6)}
            ends = {word[0] + word[-1] for word in passed}
            if not ends & MIXED:
                return
            if not half and (not ends & {'00', '11', '01'} or
                             not ends & {'22', '11', '12'}):
                return
            next_lists.append(passed)
        if w == 2**depth:
            yield box
            return
        for offsets in product(range(2), repeat=len(lo)):
            child = tuple(2*x+b for x, b in zip(lo, offsets))
            yield from descend(child, 2*w, next_lists)

    orders = (P, Q) if half else ORDERS
    yield from descend((0,) if half else (0, 0), 1,
                       [words(p, half, 6) for p in orders])


def locate(boxes, half, depth):
    counts = Counter()
    for cell in survivors(half, depth):
        matches = [key for key, box in boxes.items() if cell.inside(box)]
        assert len(matches) == 1, (cell.lo, matches)
        counts[matches[0]] += 1
    print('depth', depth, 'surviving cells', dict(sorted(counts.items())))


def verify_words(box, order, cap, expected, mixed=True):
    data = words(order, box.half, cap)
    got = {word: ''.join(map(str, costs)) for word, costs in box.feasible(data, cap)
           if not mixed or word[0]+word[-1] in MIXED}
    assert got == expected, (box.lo, order, cap, got, expected)


def prefix(order, word, position):
    return path(order, tuple(map(int, word)))[1][position-1]


def verify_boxes():
    boxes = {
        'I': Box((666, 499), (667, 501), 1000),
        'II': Box((707, 999), (708, 1000), 1000),
        'III': Box((999, 618), (1000, 619), 1000),
        'IV': Box((999, 839), (1000, 840), 1000),
    }
    locate(boxes, False, 15)
    a, b, c, d = boxes.values()

    verify_words(a, Q, 6, {'202': '1', '0201': '12', '10202': '211'}, mixed=False)
    eqs = [path(Q, tuple(map(int, word)))[0] for word in ('202', '0201', '10202')]
    assert eqs[0] == mul(eqs[2], inv(eqs[1])) == inv(mul(complement[0], complement[0]))

    for order in (P, Q):
        verify_words(b, order, 8, {'1021': '22'})
        assert not b.possible(prefix(order, '1021', 2))
    verify_words(b, S, 6, {'101': '2', '121': '2'})

    verify_words(c, Q, 6, {'10201': '222', '12021': '222'})
    for order in (P, S):
        verify_words(c, order, 8, {'101': '2'})

    for order in (P, S):
        verify_words(d, order, 6, {'10121': '222'})
        # The smaller squared norm in pair 1 is < 4/5. In pair 2 it is > 4/5.
        x = prefix(order, '10121', 1)
        y = prefix(order, '10121', 2)
        assert d.compare(x, False, 5, 4) > 0
        assert d.compare(y, False, 4, 5) > 0 and d.compare(y, True, 5, 4) < 0
    print('nonhalf boxes verified')


def verify_half():
    boxes = {
        'V': Box((499,), (501,), 1000),
        'VI': Box((780,), (781,), 1000),
    }
    locate(boxes, True, 16)
    a, b = boxes.values()
    verify_words(a, P, 6, {'01': '', '101': '2', '102': '2'})
    assert all(words(P, True, 6)[s][0] == (-1, 0, 0, 0, -1)
               for s in ('01', '101', '102'))
    point = Box((1,), (1,), 2)
    verify_words(point, Q, 6, {'0201': '12'})
    for i, den in ((1, 2), (2, 4)):
        x = half_exponents(prefix(Q, '0201', i))
        assert point.compare(x, False, 1, den) == 0
    verify_words(b, Q, 6, {'10201': '222'})
    verify_words(b, P, 8, {'1021': '22'})
    print('half boxes and forced Conway-Kochen lengths verified')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify_boxes()
    verify_half()
