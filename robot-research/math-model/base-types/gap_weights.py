"""Recheck both monotone gap tables of 056by10 with integer arithmetic."""
from itertools import product
from pathlib import Path
from common_gaps import check, check_pi, gap_costs

HERE = Path(__file__).resolve().parent


def read(name):
    path = HERE / name
    L, _, C, P = check(path)
    G = gap_costs(path, 3)
    print('one side', *G)

    def cost(labels, marks):
        remaining = 2 * (P - (9 - sum(labels)) * (P - L))
        for i, t in enumerate(marks):
            remaining -= G[labels[i // 2] - t]
        return -(-remaining // (2 * C))

    return cost


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_pi()
    tables = [read('gaps_pair.txt'), read('gaps_three.txt')]
    target = {
        (3,): (16, 26, 38),
        (3, 1): (13, 22, 33),
        (2, 2): (9, 20, 33),
        (3, 1, 1): (10, 19, 29),
        (2, 2, 1): (6, 17, 29),
        (2, 2, 2): (9, 20, 32),
        (3, 2): (16, 26, 38),
        (3, 2, 1): (13, 22, 32),
    }
    for labels, claimed in target.items():
        values = [10**9] * 3
        for marks in product(range(3), repeat=2 * len(labels)):
            f = sum(marks)
            if f > 2 or any(t > labels[i // 2] for i, t in enumerate(marks)):
                continue
            bound = max(table(labels, marks) for table in tables)
            values[f] = min(values[f], bound)
        print(labels, *values)
        assert tuple(values) == claimed


if __name__ == '__main__':
    main()
