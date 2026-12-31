"""Disjoint simple shortest-turn rings in three systems. See 060g."""
from itertools import product as assignments
from pentagons import sign, read, mul, product, seeds


def polygons(g, length):
    """No repeated pivot and no repeated frame, one orientation and start."""
    def extend(path):
        x = path[0]
        if len(path) == length:
            if (x in g[path[-1]] and x not in g[path[-2]]
                    and path[1] not in g[path[-1]] and path[1] < path[-1]):
                yield path
            return
        ok = g[path[-1]] - set(path)
        if len(path) > 1:
            ok -= g[path[-2]]
        for y in ok:
            if y > x:
                yield from extend(path + [y])
    for i in range(len(g)):
        yield from extend([i])


def system(name):
    if name == 'cubic':
        rays = [v[-i:]+v[:-i] for v in seeds.values() for i in range(3)]
        times = product
    else:
        rays, _ = read(name+'.txt')
        times = mul
    n = len(rays)

    def dot(i, j):
        return tuple(map(sum, zip(*(times(x, y) for x, y in zip(rays[i], rays[j])))))

    def step(v, a, b):
        # Sign of sin(2 phi), with phi the angle from a to b around v.
        def entry(i):
            j, k = (i+1) % 3, (i+2) % 3
            f, h = times(rays[a][j], rays[b][k]), times(rays[a][k], rays[b][j])
            return times(rays[v][i], tuple(x-y for x, y in zip(f, h)))
        det = tuple(map(sum, zip(*map(entry, range(3)))))
        return sign(det)*sign(dot(a, b))

    def double(i, j):
        # Numerator and denominator of cos(2 phi).
        p, q = times(dot(i, j), dot(i, j)), times(dot(i, i), dot(j, j))
        return tuple(2*x-y for x, y in zip(p, q)), q

    g = [{j for j in range(n) if not any(dot(i, j))} for i in range(n)]
    frames = {}
    turns = {}
    ties = {}

    def frame(v, a):
        key = tuple(sorted({v, a} | (g[v] & g[a])))
        return 1 << (n+frames.setdefault(key, len(frames)))

    def nearer(a, b, c):
        # Is c's frame strictly closer to a's than b's is?
        p, q = double(a, b)
        r, s = double(a, c)
        t = times(r, q)
        u = times(p, s)
        return sign(tuple(x-y for x, y in zip(times(t, t), times(u, u)))) > 0

    for v in range(n):
        for a in g[v]:
            for b in g[v] - {a} - g[a]:
                x = min({a} | (g[v] & g[a]))
                y = min({b} | (g[v] & g[b]))
                key = (v, min(x, y), max(x, y))
                k = sign(double(a, b)[0])
                bit = None if k else ties.setdefault(key, len(ties))
                opt = {}
                for use_B in ((k < 0,) if k else (False, True)):
                    direction = step(v, a, b)*(-1 if use_B else 1)
                    assert direction
                    touched = frame(v, a) | frame(v, b)
                    for c in g[v]:
                        if frame(v, c) & touched or not nearer(a, b, c):
                            continue
                        way = step(v, a, c)*sign(double(a, c)[0])
                        if way == direction:
                            touched |= frame(v, c)
                    goal = int(use_B == ((a == x) == (b == y)))
                    opt[use_B] = bit, goal, touched
                turns[v, a, b] = opt
    for (v, a, b), opt in turns.items():
        assert opt == turns[v, b, a]
    return g, turns, len(ties)


def candidates(g, turns, bits, length, continuous):
    full = (1 << (1 << bits))-1
    mask = [sum(1 << x for x in range(1 << bits) if x >> i & 1) for i in range(bits)]
    options = {}
    A, B = (1, 0, 2), (2, 0, 1)
    for c in polygons(g, length):
        ops = [turns[v, c[j-1], c[(j+1) % length]] for j, v in enumerate(c)]
        for word in assignments(*ops):
            slot = [0, 1, 2]
            for t in word:
                f = B if t else A
                slot = [f[j] for j in slot]
            if any(j == k for j, k in enumerate(slot)):
                continue
            active = full
            touched = sum(1 << i for i in c)
            for op, b in zip(ops, word):
                i, value, points = op[b]
                if i is not None:
                    active &= mask[i] if value else full ^ mask[i]
                if continuous:
                    touched |= points
            if active:
                options[touched] = options.get(touched, 0) | active
    return options


def packing(table, n, k, bits):
    full = (1 << (1 << bits))-1
    found = 0
    length = {s: (s & ((1 << n)-1)).bit_count() for s in table}
    order = sorted(table, key=lambda s: (length[s], -table[s].bit_count()))

    def visit(group, left, need, live):
        nonlocal found
        for j, c in enumerate(group):
            if need*length[c] > left:
                break
            active = live & table[c] & ~found
            if not active:
                continue
            if need == 1:
                found |= active
            else:
                rest = [s for s in group[j+1:] if not s & c and table[s] & active]
                if len(rest) >= need-1:
                    visit(rest, left-length[c], need-1, active)
            if found == full:
                return

    visit(order, n, k, full)
    return found.bit_count()


def run(name, k, bit_count, continuous):
    g, turns, bits = system(name)
    n = len(g)
    assert bits == bit_count
    all_cases = 1 << bits
    table = {}
    print(name, n, 'ties', bits)
    for m in range(5, 8):
        table.update(candidates(g, turns, bits, m, True))
        row = tuple(packing(table, n, j, bits) for j in range(k-2, k+1))
        print('point disjoint through', m, row)
        assert row == continuous[m-5]

    table = {}
    # At most k-1 disjoint pentagons. If there are k+1 disjoint rings,
    # their first k therefore use at least 5(k-1)+6 pivots.
    limit = n-5*(k-1)-6
    for m in range(5, limit+1):
        table.update(candidates(g, turns, bits, m, False))
        if m <= 7:
            assert packing(table, n, k-1, bits) == all_cases
            count = packing(table, n, k, bits)
            print('pivot disjoint through', m, count, 'have', k, 'rings')
            assert count == (all_cases if m == 7 else 63 if m == 6 and k == 5 else 0)
    print('upper test through', limit, len(table), 'possible sets')
    assert packing(table, n, k+1, bits) == 0


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    run('ck31', 4, 3, [(8,8,0), (8,8,0), (8,8,8)])
    run('peres33', 4, 9, [(512,512,0), (512,512,0), (512,512,512)])
    run('cubic', 5, 6, [(56,0,0), (64,56,0), (64,64,0)])
