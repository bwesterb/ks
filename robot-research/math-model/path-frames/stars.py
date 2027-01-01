"""An ordinary frame on 29 rays with three or four ordinary interiors."""
import argparse
from collections import defaultdict
from pathlib import Path
import subprocess
import sys
import tempfile

import chains
import ordinary_frame
from ordinary_link import q, replace_once, source


def lines():
    # Minimum number of edges after removing a vertex of degree
    # three and its immediate neighbours. Skip paths and cycles.
    data = defaultdict(list)
    flat = chains.HERE.parent/'flat-data'/'flat12.txt'
    for i,line in enumerate(flat.read_text().splitlines(),1):
        bases = [set(map(int,b.split(','))) for b in line.split()]
        assert len(bases)==12
        graph = [{k for k in range(12) if j!=k and a & bases[k]}
                 for j,a in enumerate(bases)]
        if max(map(len,graph))<3:
            continue
        def remaining(j):
            keep=set(range(12))-graph[j]-{j}
            return sum(len(graph[k]&keep) for k in keep)//2
        data[min(remaining(j) for j,a in enumerate(graph) if len(a)==3)].append(i)
    assert sum(map(len,data.values()))==53-len(chains.patterns())
    return dict(sorted(data.items()))


def solver(p):
    s=source('large')
    s=replace_once(s,'kind==11','kind==10')
    s=replace_once(s,'axis[3]<0','r[axis[3]]==2')
    s=replace_once(s,'k0[x] && k0[y] && ','')
    s=replace_once(s,' && k0[x] && k0[z]','')
    if p==4:
        s=replace_once(s,'r[y]==2 && (a>3||b>3)','r[y]==2')
    return s


def emit(p,out):
    total=0
    for tag,form in ordinary_frame.forms(p,[29]):
        row=ordinary_frame.encode(*form)
        if row:
            total+=1
            out.write(row)
    print('forms',p,total,file=sys.stderr)
    assert total=={3:268168,4:434711}[p]


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('p',type=int,choices=(3,4))
    parser.add_argument('--emit',action='store_true',help='emit the forms alone')
    args=parser.parse_args()
    print(lines(),file=sys.stderr)
    if args.emit:
        emit(args.p,sys.stdout)
        return
    with tempfile.TemporaryDirectory() as td:
        w=Path(td)
        q.build(w,solver(args.p))
        with (w/'records').open('w+',encoding='ascii') as f:
            emit(args.p,f)
            f.seek(0)
            subprocess.run([w/'flat'],stdin=f,check=True)


if __name__=='__main__':
    main()
