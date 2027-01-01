"""Count how the frame bound acts on the 29-ray, 14-basis archive."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'flat-cost'))
import after


def profile(line):
    maximum, stage = after.classify(line)
    if stage != 3:
        return 'prior'
    bases = [tuple(map(int, w.split(','))) for w in line.split()[3:]]
    r = Counter(x for b in bases for x in b)
    assert len(bases) == 14 and len(r) == 29
    z = Counter()
    k = Counter()
    heavy = []
    for b in bases:
        a = sum(r[x] for x in b)
        if a > 7:
            return 'basis sum'
        if a == 7:
            heavy.append(b)
        for x in b:
            z[x] += sum(r[y] >= 2 for y in b if y != x)
            k[x] += a-r[x]-2
    if maximum == 4 and z[next(x for x in r if r[x] == 4)] < 3:
        return 'fourfold'
    if not heavy:
        return 'flat' if maximum == 2 else 'at most six'
    for x in k:
        # Use only the basic reservation from 046f for the comparison.
        k[x] += r[x] == 1 or z[x] <= 1
    gap = 17 - max(sum(k[x] for x in b) for b in heavy)
    group = '4' if maximum == 4 else ('331' if any(
        sum(r[x] == 3 for x in b) == 2 for b in heavy) else '322')
    return group, gap


def count(path):
    c = Counter(map(profile, path.open()))
    print('all', sum(c.values()))
    for reason in ('prior', 'basis sum', 'fourfold', 'flat', 'at most six'):
        print(reason, c[reason])
    for group in ('4', '331', '322'):
        a = [c[group, j] for j in range(10)]
        print(group, sum(a), sum(a[:3]), a)
    assert sum(c.values()) == 280530
    assert sum(c.values())-sum(c[x] for x in ('prior','basis sum','fourfold')) == 100135
    assert sum(c[g,j] for g in ('4','331','322') for j in range(3)) == 2382


if __name__ == '__main__':
    count(after.LISTS/'s29.14')
