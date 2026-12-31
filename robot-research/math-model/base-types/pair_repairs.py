"""Check the two modified arc costs for 056aa."""
from pathlib import Path
import sys

ARC = Path(__file__).resolve().parent.parent/'zero-arcs'
sys.path.insert(0, str(ARC))
from check import check, check_pi, certificate

TABLES = {
    3: 5726800000,
    4: 5605600000,
    5: 5392300000,
}


def costs(k, D):
    file = ARC/f'arcs{k}.txt'
    L, B, cap, P = check(file)
    N, rows, Q = certificate(file)
    assert all(2*e < N for e, p, w in rows)

    def verify_grid(i, j, d):
        # Twice the ordinary upper bound plus twice the extra loss.
        s = 2*Q[i, j]
        for e, p, w in rows:
            x = p-w[N-i]
            y = p-w[N-j] if d == 2 else w[j]
            if min(i, j) < e:
                continue
            # Largest sum obtained by replacing at least one width
            # by the complement of the opposite slot's width.
            t = x+y
            if d == 2:
                t = max(t, x+w[j], w[i]+y)
            s += max(0, t-w[i]-w[j], 2*(t-p))
        return s

    for d in (1, 2):
        peak = max(verify_grid(i, j, d)
                   for i in range(N+1) for j in range(N-i+1))
        assert peak <= 2*(cap+d*D)
        print(d, peak)

    return L, B, cap, P, D


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_pi()
    tables = [costs(k, D) for k, D in TABLES.items()]
    for b in range(10):
        result = []
        for f in range(min(3, b)+1):
            # Mark f pair contexts, each at an endpoint of one contact.
            raw = [(9-b)*L + (b-f)*B - (8-f)*P - f*D for L, B, C, P, D in tables]
            result.append(max(-(-a//data[2]) for a, data in zip(raw, tables)))
        if b >= 3:
            assert result[3] > 36
        print(b, result)


if __name__ == '__main__':
    main()
