"""056bp21. Eliminate four sign survivors by integer polynomial identities."""
from sys import stdin


def check(g,x,y,second):
    # Rows (1,0,2), (8,9,10), linked by 1 perpendicular to 8.
    r={1:(1,0,0),0:(0,1,0),2:(0,0,1),
       8:(0,1,1),9:(1,1,-x),10:(-1,y,-x*y)}
    G=x*y*(x+1),x,1

    def dot(i,j):
        return sum(t*a*b for t,a,b in zip(G,r[i],r[j]))

    def put(k,i,j,p):
        assert k not in r and i in r and j in r
        r[k]=p
        assert any(p) and (g[k]>>i)&(g[k]>>j)&1
        assert dot(k,i)==dot(k,j)==0

    a=x+1
    b=y+1
    L=a*b*b+y
    u=x*y+x+2*y+1
    put(3,0,9,(-1,0,-y*a))
    put(4,0,3,(-1,0,x))
    if second:
        w=x*y+x+y
        put(21,10,4,(1,a*b,y*a))
        put(20,2,21,(-b,y,0))
        put(5,8,20,(-1,-a*b,x*a*b))
        put(7,0,5,(b,0,y))
        put(25,9,7,(1,-a*w,-x*a*b))
        put(23,2,25,(w,y,0))
        put(24,4,25,(1,-y,y*a))
        assert g[24]>>23&1
        assert dot(24,23)==x*x*y*u
    else:
        put(24,10,4,(1,a*b,y*a))
        put(23,2,24,(-b,y,0))
        put(25,24,23,(-y,-y*a*b,x*L))
        put(7,0,25,(L,0,y*y*a))
        put(22,9,25,(u,-y*a*a*b*b,-y*y*a*(x*y+x+y)))
        put(5,10,7,(y,-x*a*b*b+y,-x*L))
        put(20,2,22,(a*b*b,u,0))
        put(21,4,20,(-u,y*a*a*b*b,-y*a*u))
        put(6,7,20,(-y*u,y*y*a*a*b*b,x*u*L))
        assert g[21]>>22&1 and g[6]>>5&1
        assert x*y*dot(21,22)-(2*y+1)*a*dot(6,5)==x*x*a*b*L**3


def main():
    rows=[list(map(int,q.split()[3:])) for q in stdin if q.startswith('left ')]
    assert len(rows)==4
    p=[0,3,4,1,2,5,6,7,9,8,10,12,11,13,15,14,16,18,17,19,21,20,22,24,23,25]
    assert sorted(p)==list(range(26))
    for k in range(2):
        g,h=rows[2*k:2*k+2]
        assert len(g)==len(h)==26
        for i in range(26):
            for j in range(26):
                assert (g[i]>>j)&1==(h[p[i]]>>p[j])&1
        for i,j,t in ((1,0,2),(8,9,10)):
            assert (g[i]>>j)&(g[i]>>t)&(g[j]>>t)&1
        assert (g[1]>>8)&1
        for x in range(1,13):
            for y in range(1,13):
                check(g,x,y,k)
    print('two isomorphisms and 288 evaluations verified')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
