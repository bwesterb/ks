"""Exact metric and type of the sixteen-active configuration in 053b."""
from fractions import Fraction
from itertools import combinations

from coplanar import type_counts, sixteen, normal, add, neg

def mul(x,y):
    a,b = x
    c,d = y
    return a*c+13*b*d,a*d+b*c

def graph():
    # Squared lengths of the orthogonal frame. A pair encodes a + b sqrt(13).
    D = ((2,1),(8,2),(6,0))
    V = [None]*22
    for j,v in [(0,(1,0,0)),(2,(0,1,0)),(4,(0,0,1)),(3,(1,0,1)),(6,(0,1,1))]:
        V[j] = tuple((q,0) for q in v)

    def perp(x,y):
        a,b = [[mul(c,d) for c,d in zip(v,D)] for v in (x,y)]
        return normal([add(mul(a[i-2],b[i-1]),neg(mul(a[i-1],b[i-2]))) for i in range(3)])

    for i,j,k in [(10,0,6),(11,3,10),(8,3,11),(12,10,11),(5,4,12),
                  (13,5,12),(9,8,13),(14,9,13),(7,6,14),(15,7,14),
                  (1,0,15),(16,0,1),(17,2,3),(18,4,5),(19,6,7),(20,8,9),(21,17,18)]:
        V[i] = perp(V[j],V[k])
    for u,v in combinations(V,2):
        perp(u,v)

    def dot(i,j):
        a,b,c = [mul(mul(x,y),d) for x,y,d in zip(V[i],V[j],D)]
        return add(add(a,b),c)

    for i,j in combinations(range(16,21),2):
        a,b = mul(dot(i,j),dot(i,j))
        c,d = mul(dot(i,i),dot(j,j))
        print(i,j,'squared cosine',Fraction(a*c-13*b*d,c*c-13*d*d),
              '+ sqrt(13) *',Fraction(b*c-a*d,c*c-13*d*d))
    return [{j for j in range(22) if dot(i,j) == (0,0)} for i in range(22)]

if __name__ == '__main__':
    adj = graph()
    assert [sum(1<<j for j in v) for v in adj] == sixteen.target()
    c = type_counts([v-{21} for v in adj[:21]],list(range(16,21)))
    print('Counts',sorted(c.items()))
    missing = [f'{r:05b}' for r in range(32) if f'{r:05b}' not in c]
    print('Missing',missing)
    assert missing == ['00000', '00011', '00101', '01001', '01100', '10111',
                       '11011', '11100', '11101', '11110', '11111']
    for i,j in combinations(range(5),2):
        assert len({(word[i],word[j]) for word in c}) == 4
