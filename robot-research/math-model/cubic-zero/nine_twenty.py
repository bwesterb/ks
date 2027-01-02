"""091x. Nine requirements on twenty active rays, three prescribed pairs."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

import ten_pole as base

def build(work, total):
    root = base.ROOT
    h = (base.HERE/'active_filters.hpp').read_text()
    h = re.sub(r'\b18\b','20',h)
    h = h.replace('k>=5 && k<=8','k>=3 && k<=6').replace('5<=k && k<=8','3<=k && k<=6')
    assert '[27]' in h and 'paths<27>' in h
    assert 'h>>27' in h
    (work/'active_filters.hpp').write_text(h)
    (work/'domains.hpp').write_text(base.domains(total))
    s = base.source().replace('active_limit = 18','active_limit = 20')
    s = s.replace('assert(n==18)','assert(n==20)')
    assert 'active_limit = 20' in s and 'assert(n==20)' in s
    s = s.replace('    std::cout << "n bare','    std::cout.exceptions(std::ios::badbit|std::ios::failbit);\n    std::cout << "n bare')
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


def verify(output):
    rows = output.splitlines()
    assert len(rows) == 3 and rows[0] == 'n bare nodes covers tests survivors'
    assert list(map(int, rows[1].split())) == [20,119,5264377982,98136842,97481258,0]
    assert rows[-1].startswith('frames ')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    with tempfile.TemporaryDirectory() as td:
        exe = build(Path(td), 9)
        result = subprocess.check_output([exe,'20','3','3'], text=True)
        print(result, end='')
        verify(result)
