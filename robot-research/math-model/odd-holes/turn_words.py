"""052k. Check the three angle words and an integer bound for the edge count."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import factorial


def sine(a):
    # Nonnegative arguments below pi/2. Use classical bounds for pi.
    def terms(pi, count):
        x = a*pi/180
        return sum((-1)**k * x**(2*k+1) / factorial(2*k+1)
                   for k in range(count))

    return terms(Fraction(333, 106), 6), terms(Fraction(355, 113), 7)


def check_angles():
    angles = [(27, 33), (42, 48), (54, 66), (69, 81)]
    sin = [sine(i) for i in range(90)]
    lo, hi = [z[0] for z in sin], [z[1] for z in sin]

    # Exclude an angle at least 84, then test the product on every turn.
    assert hi[6] < lo[27]**2

    def valid(i, j, k):
        a, b = angles[i]
        c, d = angles[j]
        e, f = angles[k]
        return lo[a]*lo[c] <= hi[90-e] and hi[b]*hi[d] >= lo[90-f]

    def canonical(s):
        return min(v[j:]+v[:j] for v in (s, s[::-1]) for j in range(5))

    words = {canonical(''.join(map(str, s)))
             for s in product(range(4), repeat=5)
             if all(valid(s[i], s[i-1], s[i-3]) for i in range(5))}
    assert words == {'00232', '01331', '11122', '11222'}
    # cot(48)/cos(42) > tan(48), sin(27) sin(42) > cos(73),
    # and tan(57) sin(42) > 1, respectively.
    assert lo[42]**2 > hi[48]**3
    assert lo[27]*lo[42] > hi[17]
    assert lo[57]*lo[42] > hi[33]


# Each key dr gives degree and number of bases. Letters mark slots around
# a vertex in cyclic order. Paired slots have their mate 90 degrees away.
STARS = {'41': 'abab', '42': 'cccc', '51': 'dedff',
         '61': 'ghhghh', '62': 'ijiiji', '63': 'kkkkkk'}
OWNER = {slot: kind for kind, word in STARS.items() for slot in word}
PAIRED = 'acdgik'
V = dict(zip('abcdefghijk',
             [59192, 55543, 57367, 51087, 36177, 36177, 12712, 31370,
              36157, 42420, 38245]))
V = {x: v+18 for x, v in V.items()}
T = dict(zip(PAIRED, [8280, 4912, 13823, 15696, 8798, 8535]))
W = {'aa': 12568, 'ac': 14291, 'ad': 13823, 'ag': 15696, 'ai': 12690,
     'ak': 12105, 'cc': 25461, 'cd': 13823, 'cg': 25461, 'ci': 11312,
     'ck': 11927, 'dd': 14647, 'dg': 15488, 'di': 12690, 'dk': 13534,
     'gg': 15696, 'gi': 12979, 'gk': 13534, 'ii': 8798, 'ik': 9177,
     'kk': 10764}
BONUS = {'51': 4*4697, '61': 2*39289}
CHARGE = {'00232': 4697, '01331': 4*4697, '11222': 39289}
Z = {
    'ab1-ii0': 3309, 'ab1-kk0': 2724, 'ba1-hh2': 469, 'df0-df2': 14375,
    'df0-df0': 5356, 'df2-gh0': 10797, 'df0-gh2': 8622, 'de1-ii0': 3309,
    'df2-ij0': 6305, 'df2-ii0': 11673, 'df0-ij2': 5310, 'df0-ii0': 7292,
    'de1-kk0': 4153, 'df2-kk0': 12535, 'df0-kk0': 8117, 'ef3-hg2': 5444,
    'ef3-ji2': 5960, 'fe3-hg2': 6593, 'fe3-hh2': 1149, 'fd0-hg0': 1421,
    'fd0-hh2': 1725, 'fe3-ji2': 7109, 'fd0-ji0': 3116, 'ff0-ji0': 1695,
    'gh0-gh2': 4412, 'gh0-ij2': 1180, 'gh2-ii0': 5368, 'gh2-kk0': 5942,
    'hg0-hg0': 5840, 'hg0-hh2': 9842, 'hg0-ji0': 7535, 'hh0-ji0': 1695,
    'hh2-ji0': 5125, 'ii0-ij2': 672, 'ii0-ii0': 7292, 'ij0-kk0': 360,
    'ij2-kk0': 1069, 'ii0-kk0': 7652, 'ji0-ji0': 9230, 'kk0-kk0': 9220,
}


def edge(x, y):
    return ''.join(sorted((x, y)))


def weight(a, b):
    return Z.get('-'.join(sorted((a, b))), 0)


def lists():
    # For each slot x, record each possible second slot y and turn t.
    turns = {}
    for kind, word in STARS.items():
        d = len(word)
        p = [0, 45, 90, 120, 150] if d == 5 else [180*j//d for j in range(d)]
        for i, x in enumerate(word):
            options = []
            for j, y in enumerate(word):
                a = abs((p[j]-p[i]+90) % 180-90)
                if 0 < a < 90:
                    options.append(x+y+str((a-30)//15))
            assert Counter(turns.setdefault(x, options)) == Counter(options)
    return turns

def check_words(turns):
    options = {t: sorted({a[:2] for v in turns.values() for a in v if a[2] == t})
               for t in '0123'}
    count = 0
    for word, charge in CHARGE.items():
        for path in product(*(options[t] for t in word)):
            if any((path[j-1][1] in PAIRED) != (path[j][0] in PAIRED)
                   for j in range(5)):
                continue
            if word == '11222' and 'hh' not in (path[2], path[4]):
                continue
            w = cost = 0
            for j in range(5):
                x, y = path[j-1]
                a, b = path[j]
                w += W.get(edge(y, a), 0)
                cost += weight(y+x+word[j-1], a+b+word[j])
            assert w <= cost + charge, (word, path, w, cost, charge)
            count += 1
    print('Pentagon choices', count)


def check_balance(turns):
    d = {x: int(k[0]) for x, k in OWNER.items()}
    r = {x: int(k[1]) for x, k in OWNER.items()}
    pole = {x: next(y for y in STARS[k] if y in PAIRED)
            for x, k in OWNER.items()}

    def value(x, y):
        used = sum(weight(a, b) for a in turns[x] for b in turns[y])
        return (V[x]+V[y]-used +
                T[pole[x]]*(r[x]-(x in PAIRED))*(d[y]-4) +
                T[pole[y]]*(r[y]-(y in PAIRED))*(d[x]-4))

    other = sorted(set(V)-set(PAIRED))
    for x, y in combinations_with_replacement(other, 2):
        assert value(x, y) >= 100000, (x, y, value(x, y))

    for triple in combinations_with_replacement(PAIRED, 3):
        cap = min(W[edge(triple[j-1], triple[j])] for j in range(3))
        best = max(sum(t*(4*d[x]-2*r[x]-15)
                       - 2*(d[x]-2)*max(0, T[x]-t) for x in triple)
                   for t in (0, cap, *T.values()) if 0 <= t <= cap)
        total = sum(value(triple[j-1], triple[j]) for j in range(3))
        assert total+best >= 300000, (triple, total, best)

    cost = {k: sum(V[x] for x in word)+BONUS.get(k, 0)
            for k, word in STARS.items()}
    print('Per ray', cost)
    assert max(cost.values())*30 < 69*100000


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_angles()
    turns = lists()
    check_words(turns)
    check_balance(turns)
