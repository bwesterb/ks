"""Components of maximum degree two on flat12 lines. See 087c and 087e."""
import argparse
from itertools import combinations_with_replacement, product
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'flat-cycles'))
import rooted
from ordinary_pair import replace_once, slots

# Counts before the restriction to fifteen interiors. The final
# column counts forms removed by the restriction if used here.
CASES={
    5:(22427,0), 6:(33059,0), 8:(19275,0), 17:(6327,0),
    24:(74088,0), 25:(99751,0), 26:(165067,0),
    30:(72131,0), 31:(158334,0), 32:(190770,0), 33:(42809,0),
    40:(1206201,381), 41:(575070,0), 44:(927031,355),
    45:(65789,30), 49:(1749712,6618), 53:(493207,1987),
}


def code(line):
    b=[set(map(int,q.split(','))) for q in line.split()]
    assert len(b)==12
    a=[{j for j in range(12) if i!=j and b[i]&b[j]} for i in range(12)]
    if max(map(len,a))>2:
        return None
    left=set(range(12))
    components=[]
    while left:
        group={min(left)}
        while (new:=group.union(*(a[i] for i in group)))!=group:
            group=new
        left-=group
        cycle=all(len(a[i])==2 for i in group)
        components.append(len(group)+12*cycle)
    return ''.join('0123456789ABCDEFGHIJKLMNO'[k] for k in sorted(components,reverse=True))


def patterns():
    lines=(HERE.parent/'flat-data'/'flat12.txt').read_text().splitlines()
    out={i:k for i,line in enumerate(lines,1) if (k:=code(line))}
    assert set(out)==set(CASES) and len(set(out.values()))==len(CASES)
    return out


def short_channels(pattern):
    # The longest component is a path on three bases. Neither
    # neighbouring basis has a further ordinary ray. Use 066j.
    for a,b in combinations_with_replacement(range(1,4),2):
        for c in range(1,4):
            for groups in product(slots(a,0),slots(b,0),slots(c,0)):
                if len(set(groups[0]))==a and len(set(groups[1]))==b:
                    yield groups


def words(pattern,out):
    if pattern!=49:
        rooted.emit(pattern,out)
        return
    original=rooted.path_channels
    try:
        rooted.path_channels=short_channels
        rooted.SIZES[49]=(240,None)
        rooted.emit(pattern,out)
    finally:
        del rooted.SIZES[49]
        rooted.path_channels=original


def build(work):
    s=(rooted.HERE/'rooted.cpp').read_text()
    i=s.index('    bool desired()')
    j=s.index('    void emit(){',i)
    s=s[:i]+(HERE/'components.hpp').read_text()+s[j:]
    s=replace_once(s,'struct Record{','string target;\nstruct Record{')
    s=replace_once(s,'assert(argc==3);','assert(argc==4);target=argv[3];')
    s=replace_once(s,'pattern==0||pattern==33','pattern==49||pattern==33')
    (work/'chains.cpp').write_text(s)
    subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++20',
                    work/'chains.cpp','-o',work/'chains'],check=True)


def solver(tight):
    s=rooted.source(33)
    if tight:
        s=replace_once(s,'r[y]==2 && (a>3||b>3)','r[y]==2')
    return s


def matching_solver():
    # For paths at order 29. Choose a middle vertex on a longest path
    # maximising the sum of k over such vertices.
    sys.path.insert(0,str(HERE.parent/'matching-cuts'))
    import strongest
    s=strongest.solver()
    return replace_once(s,'    lower(h);','    lower(h);\n'+(HERE/'matching.hpp').read_text())


def generate(work,key,order,f):
    pattern={'3':49,'4':41}.get(key[0],33)
    with (work/'words').open('w+',encoding='ascii') as g:
        words(pattern,g)
        g.seek(0)
        subprocess.run([work/'chains',str(pattern),str(order),key],stdin=g,stdout=f,check=True)
    f.seek(0)


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('line',type=int,choices=sorted(CASES))
    parser.add_argument('--emit',action='store_true',help='only output the forms used')
    parser.add_argument('--matching',action='store_true',
                        help='compare equivalent path roots and impose matching bounds')
    args=parser.parse_args()
    if args.matching and args.line not in (25,26,31,32):
        parser.error('Use --matching on paths 25,26,31,32')
    i=args.line
    key=patterns()[i]
    tight=i in (40,44,45,49,53)
    print('line',i,'components',key,file=sys.stderr)
    with tempfile.TemporaryDirectory() as td:
        work=Path(td)
        build(work)
        with (work/'raw').open('w+',encoding='ascii') as raw, \
             (work/'data').open('w+',encoding='ascii') as data:
            generate(work,key,29,raw)
            n=d=0
            for line in raw:
                n+=1
                if tight and int(line.split(None,3)[2])<15:
                    d+=1
                else:
                    data.write(line)
            assert (n,d)==CASES[i], (n,d)
            data.seek(0)
            if args.emit:
                for line in data:
                    sys.stdout.write(line)
            else:
                rooted.link.q.build(work,matching_solver() if args.matching else solver(tight))
                subprocess.run([work/'flat'],stdin=data,check=True)


if __name__=='__main__':
    main()
