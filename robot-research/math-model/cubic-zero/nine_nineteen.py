"""091w. At most nine contexts on nineteen active rays."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

import ten_pole as base
import small_contexts
import seventeen
import sixteen

# bare graphs, nodes, minimal edge covers, deletion tests passed, first survivors
STATS = {
    5: (28,2189746390,31923560,31068444,37),
    6: (8,1125223845,6282343,6230073,8),
}


def build(work, total=9):
    root = base.ROOT
    h = (base.HERE/'active_filters.hpp').read_text()
    h = re.sub(r'\b18\b','19',h)
    h = h.replace('[27]','[28]').replace('paths<27>', 'paths<28>')
    assert '[28]' in h and 'paths<28>' in h
    assert 'h>>27' in h
    (work/'active_filters.hpp').write_text(h)
    domains = base.domains(total).replace('[27]','[28]').replace('n<=27','n<=28')
    (work/'domains.hpp').write_text(domains)
    s = base.source().replace('active_limit = 18','active_limit = 19')
    s = s.replace('assert(n==18)','assert(n==19)')
    assert 'active_limit = 19' in s and 'assert(n==19)' in s
    s = s.replace('++stats.nodes;', '''++stats.nodes;
        if(stats.nodes%25000000==0)std::cerr<<"inside "<<stats.bare<<" "<<stats.nodes<<" "<<stats.tests<<" "<<signs<<" "<<stats.left<<std::endl;''')
    s = s.replace('++stats.bare;', '''++stats.bare;
        if(stats.bare%25==0)std::cerr<<stats.bare<<" "<<stats.nodes<<" "<<stats.tests<<" "<<stats.left<<std::endl;''')
    src = work/'check.cpp'
    src.write_text(s)
    exe = work/'check'
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-march=native',
                    '-std=c++20','-DKS_ENUM18',f'-DTOTAL={total}',
                    '-I',work,'-I',base.HERE,'-I',root,'-I',root/'base-types',
                    src,'-o',exe],check=True)
    return exe


def interval_filter(work):
    exe = work/'filter'
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                    '-DKS_WIDE_INTERVALS',base.ROOT/'active-extension'/'filter.cpp',
                    '-o',exe],check=True)
    return exe


def verify(work, exe, path, k):
    lines = path.read_text().splitlines()
    result = work/'raw'
    assert lines[-1].startswith('frames ')
    result.write_text('\n'.join(lines[:-1])+'\n')
    counts, graphs = seventeen.read([result],19)
    assert tuple(counts) == STATS[k]
    unique = {}
    for g in graphs:
        assert small_contexts.signature(g,19)==(k,9)
        unique.setdefault(seventeen.relabel(g,19),g)
    assert len(unique)=={5:34,6:8}[k]
    left = sixteen.survivors(exe,list(unique.values()),64)
    print(k,'grouped',len(unique),'after intervals',len(left),flush=True)
    assert not left


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--logs',nargs=2,type=Path,help='k=5 and k=6 logs in order')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        exe = interval_filter(work)
        if args.logs:
            paths = args.logs
        else:
            search = build(work)
            paths = [work/f'k{k}' for k in (5,6)]
            for k,log in zip((5,6),paths):
                with log.open('w') as f:
                    subprocess.run([search,'19',str(k),str(k)],stdout=f,check=True)
        for k,log in zip((5,6),paths):
            verify(work,exe,log,k)


if __name__ == '__main__':
    main()
