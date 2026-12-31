"""057zzbf. Enumerate exact old neighbour sets for the eight 25-ray lists."""
import sys
from itertools import combinations
from pair_fields import verify, charts


# A specialization theta -> r mod p of each monogenic order.
maps = {
    5: (1000000007, -25826847),
    6: (1000000007, -24860196),
    7: (1000000009, -493338478),
    8: (1000000093, -31628357),
    9: (1000000007, 457883044),
    10: (1000000007, -377052386),
    11: (1000000009, -136069348),
    16: (1000000007, -21125785),
}


def emit(i,w):
    K,B,E,old = verify(i,w)
    p,r = maps[i]

    def value(a):
        return sum(t*r**k for k,t in enumerate(a))%p

    def vector(v):
        return tuple(value(a) for a in v)

    assert not value(K.q)
    V = list(map(vector,K.V))
    G,A = vector(K.metric),vector(K.adj)
    assert all(G) and all(A)

    def perp(u,v):
        return not sum(a*b*c for a,b,c in zip(u,v,G))%p

    def normal(u,v):
        w = tuple(m*(u[k-2]*v[k-1]-u[k-1]*v[k-2])%p for k,m in enumerate(A))
        assert any(w)
        return w

    def contacts(u):
        return sum(1<<j for j,v in enumerate(V) if perp(u,v))

    old_adj = [contacts(u) for u in V]
    for j,k in combinations(range(25),2):
        normal(V[j],V[k])
        assert perp(V[j],V[k])==K.orthogonal(K.V[j],K.V[k])
    assert all(not (q>>j&1) for j,q in enumerate(old_adj))

    # Every old pair with no old common neighbour gives one candidate.
    # Reduction proves nonzero for most tests. Check all remaining
    # incidences exactly over the number field before merging masks.
    available = {}
    for j,k in combinations(range(25),2):
        if old_adj[j]&old_adj[k]:
            continue
        u = normal(V[j],V[k])
        q = contacts(u)
        assert q>>j&1 and q>>k&1
        if q.bit_count()>2:
            z = K.cross(K.V[j],K.V[k])
            assert vector(z)==u
            for t in range(25):
                if q>>t&1:
                    assert K.orthogonal(z,K.V[t])
        if q not in available:
            for v in V+list(available.values()):
                normal(u,v)
            available[q] = u

    print(i,len(old),len(available))
    print(*old)
    print(*old_adj)
    print(*available.keys())
    # For every two candidate normals the low 25 bits give all
    # possibly coplanar old rays, and bit 25 allows perpendicularity.
    # Only nonzero residues reject. False modular zeros are harmless.
    for u,v in combinations(available.values(),2):
        print(contacts(normal(u,v)) + (int(perp(u,v))<<25))


if __name__ == '__main__':
    assert __debug__
    W = sys.stdin.read().splitlines()
    assert len(W)==20
    for i in charts:
        emit(i,W[i])
