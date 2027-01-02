"""Nineteen active rays at eleven and more contexts, with arbitrary horizontal additions."""
import argparse
from collections import Counter
import lzma
import os
from pathlib import Path
import re
import subprocess
import tempfile

import ten_at_equality as ten
from ten_at_equality import seventeen, sixteen, small_contexts, nineteen_active
import ten_pole as base


def build(work, kind):
    """kind = 11 means exactly eleven. kind = 12 means twelve or more."""
    assert kind in (11,12)
    high = kind == 12
    h = (base.HERE/'active_filters.hpp').read_text()
    h = re.sub(r'\b18\b','19',h)
    h = h.replace('[27]','[29]').replace('paths<27>', 'paths<29>')
    h = h.replace('k>=5 && k<=8','k>=0 && k<=9').replace('5<=k && k<=8','0<=k && k<=9')
    assert '[29]' in h and 'paths<29>' in h and 'h>>27' in h
    if high:
        h = h.replace('T==TOTAL','T>=12').replace('#include "domains.hpp"','')
        h = h.replace('static support::Test test;', 'static cosine::Test test;')
        h = h.replace('if(test.refuted(pole+1,h,8))', 'if(test.refuted(pole+1,h,6))')
    else:
        d = base.domains(10).replace('[27]','[29]').replace('n<=27','n<=29')
        d = d.replace('1024','2048').replace('1023','2047').replace('[10]','[11]')
        d = d.replace('t<10','t<11').replace('t==10','t==11')
        assert 'on[2048]' in d and 'force[11]' in d and 't==11' in d
        (work/'domains.hpp').write_text(d)
    (work/'active_filters.hpp').write_text(h)
    s = base.source().replace('active_limit = 18','active_limit = 19')
    s = s.replace('assert(n==18)','assert(n==19)')
    if high:
        a = s.index('        if (count==TOTAL) {')
        b = s.index('        Mask far[',a)
        s = s[:a]+'''        if (count>=12 && !isolated) Cover(g,n,k,stats);
'''+s[b:]
    s = s.replace('    std::cout << "n bare','    std::cout.exceptions(std::ios::badbit|std::ios::failbit);\n    std::cout << "n bare')
    s = s.replace('++stats.nodes;', '''++stats.nodes;
        if(stats.nodes%25000000==0)std::cerr<<"inside "<<stats.bare<<" "<<stats.nodes<<" "<<stats.tests<<" "<<signs<<" "<<stats.left<<std::endl;''')
    s = s.replace('++stats.bare;', '''++stats.bare;
        if(stats.bare%500==0)std::cerr<<stats.bare<<" "<<stats.nodes<<" "<<stats.tests<<" "<<stats.left<<std::endl;''')
    if high:
        s = s.replace('if(stats.bare%500==0)','if(stats.bare%20000==0)')
    src = work/'check.cpp'
    src.write_text(s)
    exe = work/'check'
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-march=native',
                    '-std=c++20','-DKS_ENUM18','-DTOTAL=11',
                    '-I',work,'-I',base.HERE,'-I',base.ROOT,'-I',base.ROOT/'base-types',
                    src,'-o',exe],check=True)
    return exe


def load(work, path, kind, k):
    if path.suffix=='.xz':
        with lzma.open(path,'rt') as f:
            lines = f.read().splitlines()
    else:
        lines = path.read_text().splitlines()
    result = work/'raw'
    assert lines[-1].startswith('frames ')
    result.write_text('\n'.join(lines[:-1])+'\n')
    observed, graphs = seventeen.read([result],19)
    unique = {}
    counts = Counter()
    for g in graphs:
        p,t = small_contexts.signature(g,19)
        assert k==p and min(t,12)==kind
        counts[t] += 1
        unique.setdefault(seventeen.relabel(g,19),g)
    print('pairs',k,'by size',sorted(counts.items()),'grouped',len(unique),flush=True)
    return observed,list(unique.values())


def strengthen(g,exe):
    """030j. Test individual events, then branch on the minimal conflict rows."""
    trial = nineteen_active.Trial(g,exe,ten.NoPriorRestrictions())
    total = 0
    for depth in (1,4,12,24):
        trial.possible_pairs(depth)
        rows = trial.rows()
        if not rows:
            return 'pairs',total
        opts = set().union(*rows)
        built = {x:h for x in opts if (h := trial.make([x])) is not None}
        trial.proved.update(opts - trial.test(built,depth))
        rows = trial.rows()
        rows = sorted((r for r in rows if not any(w < r for w in rows)),
                      key=lambda r:(len(r),sorted(map(repr,r))))
        trial.nodes = 0
        solved = not rows or trial.close(rows)
        total += trial.nodes
        if solved:
            return 'filtered',total
    return 'open',total


def extend(g,exe):
    trial = nineteen_active.Trial(g,exe,ten.NoPriorRestrictions())
    if trial.run('base'):
        result = 'solved'
    elif trial.witness(1) is not None:
        result = 'uniform'
    elif trial.witness(6) is not None:
        result = 'deeper'
    elif not sixteen.survivors(exe,[g],64):
        result = 'intervals'
    else:
        result,extra = strengthen(g,exe)
        return result, trial.nodes+extra
    return result, trial.nodes


def verify(work, path, kind, k, exe):
    observed, graphs = load(work,path,kind,k)
    counts = Counter()
    for i, g in enumerate(graphs):
        tag, nodes = extend(g,exe)
        counts[tag] += 1
        counts['nodes'] += nodes
        if tag == 'open':
            print('open',path,i,*g,flush=True)
        if i%50 == 49:
            print(i+1,dict(counts),flush=True)
    print('done',kind,k,observed,len(graphs),dict(counts),flush=True)
    assert not counts['open']


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kind',type=int,choices=[11,12])
    parser.add_argument('pairs',nargs='+',type=int,choices=range(2,10))
    parser.add_argument('--logs',nargs='+',type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        exe = ten.nine.interval_filter(work)
        if args.logs:
            assert len(args.logs)==len(args.pairs)
        else:
            search = build(work,args.kind)
        for i,k in enumerate(args.pairs):
            path = args.logs[i] if args.logs else work/f'k{k}'
            if not args.logs:
                with path.open('w') as f:
                    subprocess.run([search,'19',str(k),str(k)],stdout=f,check=True)
            verify(work,path,args.kind,k,exe)


if __name__ == '__main__':
    main()
