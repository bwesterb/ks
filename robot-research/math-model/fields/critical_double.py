"""049zzn. All proper-three-colouring obstructions through twenty intersect."""
from collections import Counter
import os
from subprocess import check_output
import sys

from critical_fifteen import graph, Y, check, match
from critical_seventeen import X, Y as varY, Z, R, x, y, z, chart, reduce_system, HERE
from path_polynomials import equations


def parse(row):
    n,*data=map(int,row.split())
    assert len(data)>=n
    return data[:n],tuple(data[n:])


def encode(g):
    return " ".join(map(str,[len(g)]+g))+"\n"


def unit_ideal(g,key):
    _,steps=chart(g,key)
    eqs=[f.as_expr() for f in equations(key,steps,(R.zero,R.one,z,x,y))]
    return reduce_system(eqs,(Z,X,varY))==[1]


def graphs(n):
    if n==13:
        return [graph(Y)]
    if n==15:
        return [check()]
    if n==18:
        rows=sys.stdin
    else:
        f={16:"critical_sixteen.txt",17:"critical_seventeen.txt"}[n]
        rows=(HERE/f).read_text().splitlines()
    result=[parse(h)[0] for h in rows]
    assert len(result)=={16:38,17:210,18:2402}[n]
    assert all(len(g)==n for g in result)
    return result


def geng(flags,n):
    return check_output([os.environ.get("GENG","geng"),flags,str(n)],text=True)


def main(exe):
    cert=[parse(row) for row in (HERE/"critical_double.txt").read_text().splitlines()]
    assert all(unit_ideal(g,key) for g,key in cert)
    hits=Counter()
    for n in (13,15,16,17,18):
        D="".join(map(encode,graphs(n)))
        for k in range(1,21-n):
            data=geng("-qf",k)+"END\n"+D
            print("extension",n,k,flush=True)
            result=check_output([exe,str(k)],text=True,input=data)
            for row in result.splitlines():
                h,_=parse(row)
                assert len(h)==n+k
                old=[t&((1<<n)-1) for t in h[:n]]
                i=next(i for i,(g,key) in enumerate(cert)
                       if len(g)==n and match(old,g))
                hits[i]+=1
    print("prefixes",sorted(hits.items()),flush=True)
    data="".join(geng("-qfd3D"+str(d),19-d) for d in (6,5,4))
    assert not check_output([exe],text=True,input=data)


def twenty_one(exe):
    # 049zzo. The order-15 source additionally checks all common normals.
    for n in (13,15):
        k=21-n
        data=geng("-qf",k)+"END\n"+encode(graphs(n)[0])
        assert not check_output([exe,str(k)],text=True,input=data)


if __name__=="__main__":
    if sys.argv[2:]==["--21"]:
        twenty_one(sys.argv[1])
    else:
        main(sys.argv[1])
