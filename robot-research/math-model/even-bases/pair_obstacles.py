"""057zzbe. Apply 057zzbc to 28-, 29- and 30-ray pair lists."""
import sys
from singleton_obstructions import Extension


if __name__ == '__main__':
    assert __debug__
    mode, = sys.argv[1:]
    assert mode in ('one','dual','closed')
    seen = set()
    states = count = 0
    for line in sys.stdin:
        # In a KS set on at most 30 rays the terminal pair 0,1
        # of this parity witness cannot be perpendicular by 057zzbc.
        w,*pairs = line.split()
        assert '0,1' not in pairs
        e = Extension(' '.join([w]+[q for q in pairs if q!='1,0']))
        count += 1
        if mode=='one':
            assert e.n in (28,29)
            graphs = e.match(e.initial,e.old,0,0)
        elif mode=='dual':
            assert e.n==28
            graphs = e.two_matchings(e.initial+[0],e.old,0,0,0)
        else:
            assert e.n==30
            graphs = e.block_all(e.initial,e.old,0,0)
        for g in graphs:
            if g not in seen:
                seen.add(g)
                print(g)
        states += len(e.visited)
    print('assignments',count,'states',states,'partial graphs',len(seen),file=sys.stderr)
