"""Price and degree calculations for 056w. Standard Python 3."""
from collections import defaultdict
from io import StringIO
from itertools import combinations, product
import subprocess
import sys

from blocked_candidates import (A, JOINT, UNIT, allowed, data, family,
                                pressure, price, savings)
from pentagon_prices import ODD, angles, charges, samples, splits


def joint_rows(slots,codes,moves,d,tree):
    """The three extra ends at a deleted loose base, equation (5) of 056t."""
    for j in range(4):
        for who in combinations(range(6),j):
            if any(not moves[i] for i in who):
                continue
            if any(len(set(who)&set(s))>1 for s in slots):
                continue
            new = tuple(m-(i in who) for i,m in enumerate(moves))
            cost = sum(price(t,m) for t,m in zip(codes,new))
            k = sum(codes[i]<20 for i in who)
            residual = cost+A*(d-6+j)+JOINT[k]-UNIT
            if tree:
                yield residual
            elif residual>=0:
                yield (residual,-1)+angles(codes,new,[0]*6)+(0,)*5


def setup(tree):
    if tree:
        slots = [[0,1,2],[0,3,4],[2,5],[1],[3],[4],[5]]+[[]]*5
        codes = (22,20,21,20,20,10)
    else:
        slots = [[0,1,5],[1,2],[2,3],[3,4],[4,0],[5]]+[[]]*6
        codes = (21,21,11,11,11,20)
    keys = tuple(tuple(sorted(codes[i] for i in s)) for s in slots)
    h = [{i for i,t in enumerate(slots) if j!=i and set(r)&set(t)}
         for j,r in enumerate(slots)]
    assert data(h)==(tuple(sorted(keys)),tuple(sorted(codes)),int(not tree))
    assert data(h)==data(list(family(30))[26 if tree else 21])
    assert sum(t//10+t%10 for t in codes)==14
    return slots,codes,keys,h


def tree_check():
    slots,codes,keys,h = setup(True)
    out = []
    for E,M,H,D,p,q in allowed(30,h,True):
        if E>26:
            break
        assert E==26 and H==0 and D==M-4
        d = 52-M
        values = []
        for moves in splits(6,M):
            if not moves[5]:
                continue
            cost = sum(price(t,m) for t,m in zip(codes,moves))
            raw = cost+A*d-UNIT
            R = sum(min(m,2) for m in moves[:5])
            mixed = (25*145450*d+17*cost
                     +8*(446582*M+122963*14-57000*R)-25*UNIT)
            if raw<savings(keys,0,3)[D] or mixed<17*savings(keys,1,3)[D]:
                continue
            assert moves[0]==0
            if D==3:
                assert max(joint_rows(slots,codes,moves,d,True))<0
            if raw>=savings(keys,0,2)[D] and mixed>=17*savings(keys,1,2)[D]:
                values.append(mixed-17*savings(keys,1,2)[D])
        assert max(values)<8*3*57000
        out.append((M,len(values),max(values)))
    print('Tree residuals',out,flush=True)
    assert out==[(4,22,630845),(5,26,711402),(6,35,1172623),(7,13,1253180)]


def distributions(delta):
    for ring in product(range(2),repeat=4):
        for j in range(3):
            rest = delta-sum(ring)-j
            if rest<0:
                continue
            for a in range(rest+1):
                for b in range((rest-a)//2+1):
                    c,r = divmod(rest-a-2*b,3)
                    if r or a+b+c>6:
                        continue
                    yield (0,)+ring+(j,)+(1,)*a+(2,)*b+(3,)*c+(0,)*(6-a-b-c)


def angle_rows():
    slots,codes,keys,h = setup(False)
    rows = defaultdict(set)
    for E,M,H,D,_,_ in allowed(30,h,True):
        if E>26:
            break
        assert E==26
        d = 52-M
        for counts in distributions(D):
            one,two = map(sum,zip(*(pressure.D[k][i-1] if i else (0,0)
                                    for k,i in zip(keys,counts))))
            q = tuple(sum(i in s and bool(j) for s,j in zip(slots,counts))
                      for i in range(6))
            for moves in splits(6,M):
                total = sum(price(t,m) for t,m in zip(codes,moves))
                raw = A*d-129284*H+total-UNIT-one
                if raw<0:
                    continue
                weights,rebate = charges(slots,codes,moves)
                mixed = (25*145450*d-63500*H+17*(total-two)
                         +8*(446582*M+122963*14+ODD-rebate)-25*UNIT)
                if mixed<0:
                    continue
                record = (H,moves,counts)
                if 3 in counts:
                    for row in joint_rows(slots,codes,moves,d,False):
                        rows[row].add(record)
                else:
                    rows[(raw,mixed)+angles(codes,moves,q)+weights].add(record)
    assert len(rows)==1523
    return rows


def survivors(exe):
    rows = angle_rows()
    stream = StringIO()
    samples(stream)
    print(len(rows),file=stream)
    for row in sorted(rows):
        print(*row,file=stream)
    run = subprocess.run([exe],input=stream.getvalue(),text=True,
                         check=True,capture_output=True)
    fields = run.stdout.splitlines()
    print(*fields[:2],sep='\n',flush=True)
    result = []
    for text in fields[2:]:
        assert len(text)==len(rows) and set(text)==set('01')
        result.append(set().union(*(rows[q] for q,flag in zip(sorted(rows),text)
                                    if flag=='1')))
    ordinary,triple = result
    assert (len(ordinary),len(triple))==(844,83) and triple<=ordinary
    assert {H for H,_,_ in ordinary}=={0,1}
    print('Pentagon profiles',len(ordinary),'triple possible',len(triple),flush=True)
    return ordinary,triple


def core(type_id):
    slots,_,_,_ = setup(False)
    frame = [s[:] for s in slots[:6]]
    for i in range(1,5):
        frame[i].append(5+i)
    frame[5].extend([10,11])
    extra = {0:set(),1:{7,10},2:{3,10}}[type_id]
    selections = []
    for bits in product(range(2),repeat=12):
        if any(sum(bits[x] for x in s)!=1 for s in frame):
            continue
        if sum(bits[x] for x in extra)<=1:
            selections.append([i for i,v in enumerate(bits) if v])
    return extra,selections


def capacity_rows(ordinary,triple):
    """Expand heavy private rays and internal pairs. The loose rays stay unlabelled."""
    rows = {}
    for typ in range(3):
        extra,selections = core(typ)
        for record in ordinary:
            H,moves,counts = record
            for a in range(2):
                b = counts[5]-a
                if b not in (0,1):
                    continue
                total = list(moves)+[2-j for j in counts[1:5]]+[2-a,2-b]
                for heavy in range(5,12 if H else 6):
                    if heavy>5 and total[heavy]<2:
                        continue
                    cap = [x+(heavy>5 and heavy==i)-(i in extra) for i,x in enumerate(total)]
                    if min(cap)<0:
                        continue
                    if any(sum(cap[i] for i in S)<3 or
                           sum(cap[i]>0 for i in S)<2 for S in selections):
                        continue
                    # The reflection exchanges f2 and f3. In type 1, f2 is fixed.
                    if typ!=1:
                        cap = min(cap,[cap[i] for i in (1,0,4,3,2,5,9,8,7,6,10,11)])
                    if typ==0:
                        cap[10:] = sorted(cap[10:])
                    u = 26-bool(extra)-sum(cap)
                    h = H-(heavy>5)
                    triple_ok = record in triple and all(cap[i] for i in (2,4,5))
                    key = (u,h,typ,*cap)
                    rows[key] = max(rows.get(key,False),triple_ok)
    return sorted((*key,int(flag)) for key,flag in rows.items())


if __name__ == '__main__':
    if not __debug__ or len(sys.argv)!=3:
        raise SystemExit('Run python3 -B pentagon_profiles.py /tmp/prices /tmp/crossings')
    tree_check()
    rows = capacity_rows(*survivors(sys.argv[1]))
    for h in (0,1):
        block = [row for row in rows if row[1]==h]
        print('Loose excess',h,'rows',len(block),flush=True)
        stream = StringIO()
        print(len(block),file=stream)
        for row in block:
            print(*row,file=stream)
        subprocess.run([sys.argv[2]],input=stream.getvalue(),text=True,check=True)
