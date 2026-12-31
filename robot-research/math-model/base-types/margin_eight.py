"""056bp36. A height margin on eight arbitrary listed bases."""
from pathlib import Path
from side_repairs import ARC, check, check_pi, certificate

DEN=464
LIMIT=(66,66,119,395,464,463,231,158,128)


def main():
    check_pi()
    tables=(('margin2',range(3)), ('margin4',[3,4]),
            ('arcs_margin_five',[5]), ('arcs5',range(6,9)))
    for name,cases in tables:
        directory=Path(__file__).parent if name=='arcs_margin_five' else ARC
        table=directory/(name+'.txt')
        L,B,C,P=check(table)
        N,rows,Q=certificate(table)
        U=[sum(w[i] for e,p,w in rows) for i in range(N+1)]

        def a(i,j):
            return U[i]+U[j]-Q[i,j]

        def score(k,m,d):
            assert d>=max(N,66)
            floor=d*B
            # A height <= 1/N would leave the other slot at >= 32/33.
            skip=int(33*(d+N)<=N*d)
            for i in range(skip,N-skip):
                x=min(a(i,N-i),a(i+1,N-1-i))
                y=a(i,N-1-i)
                floor=min(floor,(d-N)*x+N*y)
            return d*((8-k)*L-m*C-7*P)+k*floor

        for k in cases:
            m=26 if k==0 else 25 if k<4 else 24
            d=LIMIT[k]
            margin=score(k,m,d)
            assert d<=DEN and margin>0
            print(k,m,d,margin)

    # At z=2.66 degrees in radians, sin(z) <= z - z^3/7.
    # This upper bound increases on [0,1].
    from check import PI,S
    from fractions import Fraction
    z=Fraction(266*(PI+1),18000*S)
    assert 0<z<1 and DEN*(z-z**3/7)**2<1


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    main()
