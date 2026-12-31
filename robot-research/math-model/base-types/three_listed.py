"""056bp33. A monotone arc table for three pairs on nine listed bases."""
from pathlib import Path
from side_repairs import certificate, check, check_pi


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    check_pi()
    table=Path(__file__).with_name('arcs_three_listed.txt')
    N,rows,Q=certificate(table)
    assert N==72 and len(rows)==36
    for e,p,w in rows:
        assert 2*e<N and w==sorted(w)
    L,B,C,P=check(table)
    for k,target in enumerate((39,35,31),1):
        m=-(-((9-k)*L+(k-1)*B-7*P)//C)
        assert m==target
        print(k,m)
