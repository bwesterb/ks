"""057zzbe and 057zzbh. Obstructions for pair supports through 31 rays."""
import sys
from binary_pair import graph
from singleton_obstructions import Extension


if __name__ == '__main__':
    assert __debug__
    mode, = sys.argv[1:]
    through31 = mode.endswith('31')
    if through31:
        mode = mode[:-2]
    assert mode in ('one','dual','closed')
    seen = set()
    states = count = 0
    for line in sys.stdin:
        # In a KS set on at most 30 rays the terminal pair 0,1
        # of this parity witness cannot be perpendicular by 057zzbc.
        w,*pairs = line.split()
        if mode=='dual' and through31:
            signs, = pairs
            g,_ = graph(w)
            assert len(g)==29 and len(signs)==29*28//2
            pairs = [f'{i},{j}' for i in range(29) for j in range(i)
                     if signs[i*(i-1)//2+j] in '?0' and j not in g[i]]
        assert '0,1' not in pairs
        e = Extension(' '.join([w]+[q for q in pairs if through31 or q!='1,0']))
        count += 1
        if mode=='one':
            assert e.n in (28,29,30)
            graphs = e.match(e.initial,e.old,0,0)
        elif mode=='dual':
            assert e.n in (28,29)
            graphs = e.two_matchings(e.initial+[0],e.old,0,0,0)
        else:
            assert e.n in (30,31)
            graphs = e.block_all(e.initial,e.old,0,0)
        for g in graphs:
            if g not in seen:
                seen.add(g)
                print(g)
        states += len(e.visited)
    print('assignments',count,'states',states,'partial graphs',len(seen),file=sys.stderr)
