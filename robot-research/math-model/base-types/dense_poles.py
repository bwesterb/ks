"""056bp21. Count colourings of the eight 30-contact arrangements at any pole."""
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'frame-cliques'))
import rigid_nine
from rigid_nine import BASES,geometry,graph,normal,dot


def run(c,s,E):
    geom=geometry(c,s,E)
    if not geom:
        assert c==2
        return
    G,I,z=geom

    rows=[set(r) for r in BASES]
    nbr=[set() for i in range(27)]
    for i,j in E:
        nbr[i].add(j)
        nbr[j].add(i)

    def visit(todo,unavailable,out):
        if not todo:
            yield out
            return
        i=min(todo,key=lambda j:len(rows[j]-unavailable))
        for x in rows[i]-unavailable:
            yield from visit(todo-{i},unavailable|nbr[x],out|{x})

    seen={frozenset([i]) for i in range(27)}
    for i,j in combinations(range(27),2):
        t=normal(I,z[i],z[j])
        assert any(t)
        blocked=frozenset(k for k in range(27) if not dot(G,t,z[k]))
        assert i in blocked and j in blocked
        seen.add(blocked)
    cols=list(visit(set(range(9)),set(),set()))
    least=min(sum(r.isdisjoint(t) for r in cols) for t in seen)
    assert least>=9
    print(c,len(cols),len(seen),least)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    lines=Path(rigid_nine.__file__).with_name('nine_classes.txt').read_text().splitlines()
    assert len(lines)==9
    for c,line in enumerate(lines):
        s=line.split()[int(c==7)]
        run(c,s,graph(s))
