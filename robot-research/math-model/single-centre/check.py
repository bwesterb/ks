PRICES = {'apart': [{'k5': 52480, 'v4': 262400, 'x5': 34987, 'y5': 122453},
           {'gy': 262400, 'k5': 52480, 'v4': 262400, 'v4.': 515220, 'x5': 34987},
           {'gx': 262400, 'k5': 52480, 'v4x': 262400, 'v4x,y,.': 515220, 'y5': 34987}],
 'joined': [{'k5': 52480, 'v4': 262400, 'v5': 122453, 'x5': 13120, 'y5': 21867},
            {'g.': 262400, 'gxy': 262400, 'v4.': 777620},
            {'gx': 26240, 'gxy': 1292840, 'gy': 1082920, 'k5': 52480, 'v4': 262400, 'v5': 157440},
            {'gx': 262400, 'k5': 52480, 'v4': 262400, 'x5': 144320, 'y5': 13120},
            {'gy': 262400, 'k5': 52480, 'v4': 262400, 'v5': 109333, 'x5': 13120, 'y5': 34987},
            {'k4': 37486, 'k5': 44983, 'v4.': 74971, 'v5': 179931, 'x5': 11246, 'y5': 18743},
            {'g.': 262400, 'gxy': 1030440, 'v4.': 524800}]}

from contacts import UNIT, cases, rows, score
from wings import verify


def check(family):
    worst=uses=count=0
    for state in cases(family):
        count+=1
        system=rows(state,False)
        q=min(score(system,p) for p in PRICES[family])
        if q>=UNIT and state[4]['v']==2:
            uses+=1
            q=min(score(rows(state,True),p) for p in PRICES[family])
        assert q<UNIT, (state,q)
        worst=max(worst,q)
    print(family,count,'cases in price check,',uses,'using wing loss, worst',worst)
    return count,uses,worst


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    verify()
    check('apart')
    check('joined')
