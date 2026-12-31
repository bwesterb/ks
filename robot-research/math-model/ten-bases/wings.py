"""One or two wings at a proposed forced one on ten geometric bases."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from itertools import combinations_with_replacement,product
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'flat-cycles'))
import rooted
from ordinary_pair import INTERIOR, TRIPLES, SIGNS, replace_once, slots

def lists(wings):
    rows=10-wings
    for a,b in combinations_with_replacement(range(3-wings,8-wings),2):
        # Choose the wing touching the most rows.
        if not 4<=a+b<=rows:
            continue
        for c in range(min(rows-6,rows-a-b)+1):
            t=rows-c
            for channels in product(slots(a,0),slots(b,0),slots(c,0)):
                d=tuple(len(set(x)) for x in channels)
                if d[2]!=c or min(d[:2])<3-wings:
                    continue
                # Variation around the pole, in the four directed
                # positions of its two mates in the frame.
                count = [sum(i==j for i,v in z) for j in (0,1) for z in channels[:2]]
                if wings==2 and sum(x>0 for x in count)<3:
                    continue
                if sum(abs(i-j) for i,j in zip(count,count[1:]+count[:1]))>2*(t-4):
                    continue
                delta=a+b+c-sum(d)
                sides = tuple(SIGNS[i][j] for i,x in enumerate(channels,1) for j,v in x)
                ns = (None,)*(rows-a-b-c)+tuple(v for x in channels for j,v in x)
                for interior in combinations_with_replacement(TRIPLES,rows-a-b-c):
                    if any(all(u in v for v in interior) and
                           any(all(u in SIGNS[i][j] for j,v in group)
                               for i,group in enumerate(channels[:2],1))
                           for u in '0123'):
                        continue
                    yield (a,b,c),interior+sides,ns,delta

def emit(wings,out):
    seen=set()
    for s,words,ns,delta in lists(wings):
        key,maps=rooted.orbit(words,ns,False)
        if key in seen:continue
        seen.add(key)
        print(*s,delta,*words,*(i or 0 for i in ns),len(maps),file=out)
        for f,t in maps:
            print(*f,*t,file=out)
    assert len(seen)=={1:1127,2:423}[wings]


FORMS = {1:{26:4066239,27:714531,28:89642,29:7600,30:396},
         2:{25:754165,26:176367,27:27648,28:2751,29:163}}


def build(work, forms_only):
    cmd = [os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++20','-I',work]
    subprocess.run([*cmd,HERE/'wing_forms.cpp','-o',work/'forms'],check=True)
    if forms_only:
        return
    header = (INTERIOR/'log_order.hpp').read_text()
    for old,new in [('static_assert(Limit<=14);','static_assert(Limit<=24);'),
                    ('0x55555555','0x5555555555555555ULL'),
                    ('0xaaaaaaaa','0xaaaaaaaaaaaaaaaaULL'),
                    ('MaxEdges=45','MaxEdges=80')]:
        header = replace_once(header,old,new)
    (work/'log_order.hpp').write_text(header)
    subprocess.run([*cmd,HERE/'wing_search.cpp','-o',work/'search'],check=True)


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('wings',type=int,choices=(1,2))
    parser.add_argument('order',type=int)
    parser.add_argument('--emit',action='store_true',help='only output the forms')
    args = parser.parse_args()
    w,n = args.wings,args.order
    if n not in FORMS[w]:
        parser.error('Choose an order in '+str(sorted(FORMS[w])))
    config = [str(w),str(n)]
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        build(work,args.emit)
        with (work/'words').open('w+',encoding='ascii') as f:
            emit(w,f)
            f.seek(0)
            with (work/'data').open('w+',encoding='ascii') as g:
                subprocess.run([work/'forms',*config],stdin=f,stdout=g,check=True)
                g.seek(0)
                assert sum(1 for _ in g)==FORMS[w][n]
                g.seek(0)
                if args.emit:
                    for line in g:
                        sys.stdout.write(line)
                else:
                    subprocess.run([work/'search',*config],stdin=g,check=True)


if __name__=='__main__':
    main()
