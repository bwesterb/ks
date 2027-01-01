"""Rational check of 064zm2 section 4. No third-party dependencies."""

from collections import Counter
from fractions import Fraction


def certify(p, P, d, D, c, C, g, G):
    # Lowercase and uppercase are lower and upper endpoints of
    # p, d, c, G respectively in the note.
    if c > P or d**3 > P or G < p:
        return 'domain'
    k, K = 1-P*P, 1-p*p                    # k squared
    a, A = p+d, P+D                         # P in the note
    w = max(0, 1-P*C-C*G*(1+D*C))
    W = 1-p*c-c*g*(1+d*c)
    if W <= 0 or c*g >= 1:
        return 'row'
    # Exclude by (4). If p-C is negative the comparison fails safely.
    if 4*p*(p-C)*a*g*(1-P*C) > K*K*W:
        return 'axis'
    # Upper bounds on X,Y and a lower bound on U_0.
    X = 1+2*P*D+D*D
    Y = P+2*D+P*D*D
    u = 1+p*d-P*D*D*(P+D)
    # Certify (3). The left bound is nonnegative, so acceptance
    # implies a positive lower bound for each bracket on the right.
    if (P-c)*(X*A+D*Y*G*W) < (k*w+a*g*(1-P*C))*(u+k*d*d*g*w/A):
        return 'ACE'
    # Exclude by (5).
    if (G-p)*(K*W+A*G)*A < k*g*p*w*w:
        return 'AD'
    return None


def main():
    stats = Counter()
    region = ('2/5', '4/5', 0, '0.94', 0, '4/5', '2/5', 16)
    todo = [(tuple(map(Fraction, region)), 0)]
    depth = 0
    while todo:
        b, j = todo.pop()
        depth = max(j, depth)
        label = certify(*b)
        if label:
            stats[label] += 1
            continue
        if j >= 60:
            raise RuntimeError(f'unproved box {b}')
        weights = (2, 1, 1, Fraction(1) / max(1, b[6]))
        i = max(range(0, 8, 2),
                key=lambda h: (b[h+1]-b[h])*weights[h//2])
        mid = ((b[i+1]+b[i])/2,)
        todo.append((b[:i]+mid+b[i+1:], j+1))
        todo.append((b[:i+1]+mid+b[i+2:], j+1))
    print(sum(stats.values()), 'boxes, maximum depth', depth)
    print(dict(sorted(stats.items())))


if __name__ == '__main__':
    main()
