"""101zo. Extend the order-29 external pole checker through order 30."""
import os
from pathlib import Path
import subprocess
import sys

import build_fourteen

HERE = Path(__file__).resolve().parent


def build(work):
    build_fourteen.build(work)
    s = (HERE/'fourteen_orders.hpp').read_text()

    def replace(a, b):
        nonlocal s
        assert s.count(a) == 1
        s = s.replace(a, b)

    # Reversing the orientation exchanges the two parities.
    line = '        for(int b:{0,2})if(g[0].rel & bit(b))do {'
    replace(line, line+'\n            if(a[0]%2)continue;')
    (work/'reduced_orders.hpp').write_text(s)

    s = (work/'fourteen_edges.cpp').read_text()
    replace('101zk. Input comes from fourteen_frames.py.',
            '101zo. Input comes from groups14.py.')
    replace('external_paths.hpp', 'fourteen_paths.hpp')
    replace('    cin>>NT>>H;\n', '')
    replace('        cin>>bases[j];\n', '')
    a = s.index('    for(int x=0;x<N;x++)cin>>fixed_edges[x];')
    b = s.index('    for(int x=0;x<N;x++){', a)
    s = s[:a]+s[b:]
    replace('#include "fourteen_orders.hpp"',
            '#include "reduced_orders.hpp"\n#include "groups14.hpp"')
    a = s.index('        records++;')
    b = s.index('    assert(cin.eof()', a)
    s = s[:a]+r'''        Inputs q;
        auto before=records;
        q.run();
        cerr<<"graph "<<q.p<<" records "<<records-before
            <<" total "<<records<<" schedules "<<schedules<<" nodes "<<nodes<<'\n';
    }
'''+s[b:]
    (work/'groups14.cpp').write_text(s)
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3',
                    '-march=native', '-I', work, '-I', HERE,
                    work/'groups14.cpp', '-o', work/'groups14'], check=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    build(Path(sys.argv[1]).resolve())
