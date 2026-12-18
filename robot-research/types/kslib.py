import itertools
def g6dec(s):
    n = ord(s[0]) - 63
    bits = []
    for c in s[1:]:
        x = ord(c) - 63
        bits += [(x >> i) & 1 for i in range(5, -1, -1)]
    edges, k = [], 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: edges.append((i, j))
            k += 1
    return n, edges
def g6enc(n, edges):
    E = set((min(a,b),max(a,b)) for a,b in edges)
    bits = [1 if (i,j) in E else 0 for j in range(1,n) for i in range(j)]
    while len(bits) % 6: bits.append(0)
    return chr(63+n) + ''.join(chr(63+int(''.join(map(str,bits[i:i+6])),2)) for i in range(0,len(bits),6))
def adjm(n, edges):
    a = [0]*n
    for u,v in edges: a[u] |= 1<<v; a[v] |= 1<<u
    return a
def triangles(n, a):
    return [(u,v,w) for u in range(n) for v in range(u+1,n) if a[u]>>v&1 for w in range(v+1,n) if a[u]>>w&1 and a[v]>>w&1]
def colourings(n, edges):
    """yield all 010-colourings as bitmask of the 1-set (independent set meeting every triangle)."""
    a = adjm(n, edges)
    tris = [ (1<<u)|(1<<v)|(1<<w) for u,v,w in triangles(n,a)]
    # triangles checked when their max vertex is assigned
    bytop = [[] for _ in range(n)]
    for t in tris: bytop[t.bit_length()-1].append(t)
    out = []
    def rec(v, T):
        if v == n:
            out.append(T); return
        for c in (0,1):
            if c and (a[v] & T): continue
            T2 = T | (c<<v)
            if all(t & T2 for t in bytop[v]): rec(v+1, T2)
    rec(0,0)
    return out
def typ(n, edges, boundary):
    """type as bitmask over patterns p = sum c(v_i)<<i"""
    t = 0
    for T in colourings(n, edges):
        p = sum(((T>>v)&1)<<i for i,v in enumerate(boundary))
        t |= 1<<p
    return t
def squarefree(n, edges):
    a = adjm(n, edges)
    return all(bin(a[u]&a[v]).count('1') <= 1 for u in range(n) for v in range(u+1,n))
def tstr(t, k):
    return '{' + ','.join(''.join(str(p>>i&1) for i in range(k)) for p in range(1<<k) if t>>p&1) + '}'
