"""Small subcubic matching checks for 041f. Python 3.10+ standard library."""
from functools import cache
from itertools import combinations


def bits(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask - 1


def graphs(d, q):
    """Degree-two vertices first. Build the neighbourhoods in label order."""
    degree = [2]*q + [3]*(d-q)
    adj = [0]*d

    def vertex(i):
        if i == d:
            yield tuple(adj)
            return
        blocked = (1 << (i+1)) - 1
        # Existing paths of length at most three forbid an edge.
        for x in bits(adj[i]):
            blocked |= adj[x]
            for y in bits(adj[x]):
                blocked |= adj[y]
        possible = [j for j in range(i+1, d) if not blocked & (1 << j)
                    and adj[j].bit_count() < degree[j]]

        def neighbours(to_add, choices):
            if to_add == 0:
                yield from vertex(i+1)
                return
            seen = set()
            for index, j in enumerate(choices):
                # Interchangeable vertices among the as-yet unprocessed ones.
                key = (degree[j], adj[j])
                if key in seen:
                    continue
                seen.add(key)
                adj[i] |= 1 << j
                adj[j] |= 1 << i
                rest = [v for v in choices[index+1:]
                        if not (adj[j] & (1 << v) or adj[j] & adj[v])]
                yield from neighbours(to_add-1, rest)
                adj[i] ^= 1 << j
                adj[j] ^= 1 << i

        yield from neighbours(degree[i]-adj[i].bit_count(), possible)

    yield from vertex(0)


def exposed(graph, omitted):
    adj = list(graph)
    for u, v in omitted:
        adj[u] ^= 1 << v
        adj[v] ^= 1 << u

    @cache
    def perfect(remaining):
        if not remaining:
            return True
        u = next(bits(remaining))
        return any(perfect(remaining ^ (1 << u) ^ (1 << v))
                   for v in bits(remaining & adj[u]))

    all_vertices = (1 << len(graph))-1
    return {i for i in range(len(graph)) if perfect(all_vertices ^ (1 << i))}


def check(d, q):
    boundary = set(range(q))
    total = critical = tests = exceptions = 0
    for graph in graphs(d, q):
        total += 1
        if len(exposed(graph, ())) != d:
            continue
        critical += 1
        edges = [(i,j) for i in range(d) for j in bits(graph[i]) if j > i]
        for pair in combinations(edges, 2):
            tests += 1
            if boundary & exposed(graph, pair):
                continue
            exceptions += 1
            if d == 7 and all(set(e) <= boundary for e in pair):
                continue
            if d != 9 or not any(len(boundary & exposed(graph, [e])) >= 4
                                 for e in pair):
                raise ValueError((graph, pair))
    print(d, q, total, critical, tests, exceptions)


if __name__ == '__main__':
    print('d q graphs factor_critical edge_pairs exceptions')
    for row in ((7,5),(9,5),(9,7),(9,9),(11,3)):
        check(*row)
