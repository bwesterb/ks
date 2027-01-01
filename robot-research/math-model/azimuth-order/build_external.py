"""101zj. Compile the external pole check using the contact search in 101m."""
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MODEL = HERE.parent
sys.path.insert(0, str(MODEL / 'frame-quartics'))

import build_box


def build(work):
    build_box.build(work)
    s = (MODEL/'frame-quartics/box_edges.cpp').read_text()

    def replace(a, b):
        nonlocal s
        assert s.count(a) == 1
        s = s.replace(a, b)

    replace("// Contact search for the rectangular box alternative in 101h.\n"
            "// Input comes from box_frames.py. Build with build_box.py.",
            "// 101zj. Input comes from external_frames.py.")
    replace("box_signs.hpp", "external_paths.hpp")
    replace("// 092 uses a reservation array. Here all lower bounds are zero.",
            "// 046f gives the reservations for a ray-critical family.")
    replace("constexpr int need[30]{};", "int need[30]; Mask H;")
    replace("cap[x]=NT-6-r[x];", """cap[x]=NT-6-r[x];
            int mates=0;
            for(RaySet t=adj[x];t;t&=t-1)mates+=r[low(t)]>1;
            need[x]=(r[x]==1 || mates<=1);""")
    replace("cin>>NT;", "cin>>NT>>H;")
    replace("26<=N && N<=30 && 15<=NT && NT<=24", "29<=N && N<=30 && NT==15")
    a = s.index("    // Reserved columns")
    b = s.index("\n}\n\nint main()", a)
    s = s[:a] + """    return true;
}

#include "external_orders.hpp"
""" + s[b:]
    replace("||!signs.start(root.adj,N)", "")
    replace("solve(root,0);", "Orders order; order.run(root);")
    replace('<<" leaves "<<leaves', '<<" schedules "<<schedules<<" roots "<<roots'
            '<<" leaves "<<leaves')
    # Test the path products for prospective edges at every step.
    choices = (work/'box_choices.hpp').read_text()
    assert choices.count('if(depth%4==0)') == 1
    choices = choices.replace('if(depth%4==0)', '')
    (work/'external_choices.hpp').write_text(choices)
    replace("box_choices.hpp", "external_choices.hpp")
    (work/'external_edges.cpp').write_text(s)
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3',
                    '-march=native', '-I', work, '-I', HERE,
                    work/'external_edges.cpp', '-o', work/'external_edges'],
                   check=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    build(Path(sys.argv[1]).resolve())
