"""056bp22. A monotone arc table for three pair contexts."""
from pathlib import Path
from side_repairs import certificate,check,check_pi

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_pi()
    table=Path(__file__).with_name('arcs_three_pairs.txt')
    N,rows,Q=certificate(table)
    assert N==60 and len(rows)==30
    for e,p,w in rows:
        assert 2*e<N and w==sorted(w)
    L,B,C,P=check(table)
    for k,target in enumerate((37,34,30),1):
        m=-(-((9-k)*L+(k-1)*B-7*P)//C)
        assert m==target
        print(k,m)
