"""An ordinary extra pair on 29 or 30 covered rays, extending ordinary_pair.py."""
import argparse
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path
import subprocess
import sys
import tempfile

import ordinary_pair as q
from ordinary_pair import K, SIGNS, TRIPLES, label, replace_once, slots

CASES = {
    "large": ((1, 2, 0), (1, 2, 1), (2, 2, 0)),
    "small": ((1, 1, 0), (1, 1, 1), (1, 1, 2)),
}


def skeletons(case, order=29):
    for s in CASES[case]:
        g = 8-sum(s)
        for channels in product(*(slots(t,k) for t,k in zip(s,K))):
            h = tuple(sum(y >= 0 for _,y in group) for group in channels[:2])
            if order == 29 and case == "large" and min(h) > 0:
                continue  # 066g
            delta = sum(len(group)-len(set(y for _,y in group if y < 0))
                        for group in channels)
            sides = tuple(SIGNS[i][t] for i,channel in enumerate(channels,1)
                          for t,v in channel)
            ns = (None,)*g+tuple(v for group in channels for _,v in group)
            for interior in combinations_with_replacement(TRIPLES,g):
                if len(set(interior)) == 4:
                    yield s, interior+sides, ns, delta


def forms(case, order=29):
    assert order in (29, 30)
    seen = set()
    for s, words, ns, delta in skeletons(case, order):
        key, maps = q.orbit(words, ns)
        if key in seen:
            continue
        seen.add(key)
        sub = set()
        for rep in q.p.repeat(s, words, ns, 34-order-delta):
            least = min(tuple(sorted((f[i],tuple(sorted(tau[j] for j in a)))
                                     for i,a in rep)) for f,tau in maps)
            if least in sub:
                continue
            sub.add(least)
            rec = q.encode(words,ns,rep,order)
            if rec is None:
                continue
            yield (*s,11), rec
            if s[2] == 2:
                # The two normals in H3 can themselves form an extra pair.
                v = rec.split()
                if set(v[5:5+int(v[3])-int(v[2])]) >= {'3','-3'}:
                    v[1] = '12'
                    yield (*s,12), ' '.join(v)+'\n'


def source(case, order=29):
    s = q.source()
    # 066e, then 066g for all added edges.
    s = replace_once(s, 'if(r[x]==3)need', '''if(r[x]==2 && !z && N==29)need[x]=2;
            if(r[x]==3)need''')
    s = replace_once(s, '        if(a>cap[x]', '''        if(N==29 && r[x]==2 && r[y]==2 && k0[x] && k0[y] && (a>3||b>3))return false;
        if(a>cap[x]''')
    s = replace_once(s, '            cap[z]=min<int>(cap[z],8-a);', '''            cap[z]=min<int>(cap[z],8-a);
            if(N==29 && r[x]==2 && r[z]==2 && k0[x] && k0[z]){
                cap[x]=min<int>(cap[x],3);cap[z]=min<int>(cap[z],3);
            }''')
    if case == "small":
        s = replace_once(s, '        logs.fill();', '''        if(kind==12){
            int a=start_axes-2,b=start_axes-1;
            assert(plane[a]==3 && plane[b]==3 && positive[a]!=positive[b]);
            assert(mate[a]<0 && mate[b]<0);
            if(!ok({a,b}))return false;
            push({a,b});mate[a]=b;mate[b]=a;
        }
        logs.fill();''')
        s = replace_once(s, 'kind==11 &&', '(kind==11||kind==12) &&')
        s = replace_once(s, '        records++;',
                         '        records++;if(records%25000==0)cerr<<"progress "<<records<<" nodes "<<nodes<<" leaves "<<leaves<<endl;')
    if order == 30:
        # Keep the optional perpendicular pair even when building for the
        # large case. The tests conditional on N == 29 do not apply.
        if case == "large":
            return source("small", 30)
        s = replace_once(s, 'r[x]==2 && !z && N==29', 'r[x]==2 && !z && N<=30')
    return s


def emit(case, f, order=29):
    count = Counter()
    for tag, rec in forms(case, order):
        f.write(rec)
        count[tag] += 1
    print(case, sorted(count.items()), file=sys.stderr)
    expected = {29: {"large":1045307, "small":1198817},
                30: {"large":299024, "small":330329}}
    assert sum(count.values()) == expected[order][case]


def main():
    if not __debug__:
        raise SystemExit("Use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=CASES)
    parser.add_argument("--emit", action="store_true", help="write the input records only")
    parser.add_argument("--order", type=int, choices=(29,30), default=29)
    args = parser.parse_args()
    if args.emit:
        emit(args.case,sys.stdout,args.order)
        return
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        q.build(work,source(args.case,args.order))
        with (work/"records").open("w+", encoding="ascii") as f:
            emit(args.case,f,args.order)
            f.seek(0)
            subprocess.run([work/"flat"],stdin=f,check=True)
    print("All checks passed")


if __name__ == "__main__":
    main()
