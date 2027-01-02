"""097k. Exclude the possibility that all minimum selections miss the same exception."""
from collections import Counter
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent/'loose-thirteen'), str(HERE.parent/'flat-cost')]
from matching import cases
import choices


def amend(main):
    replace = choices.bench.replace
    t = '    // Experiment under the additional hypothesis that every selected'
    replace(main, t, (HERE/'exception.inc').read_text() + '\n' + t)
    # Forbid every optimum that misses a basis other than F.
    t = 'for(int j=0;j<5;j++)\n                    for(mask a=w'
    replace(main, t, t.replace('j++)', 'j++)if(w[j]!=F)'))
    t = 'if(!(mode&(1<<__builtin_popcount(w[j]))))continue;'
    replace(main, t, 'if(w[j]==F)continue;')
    # Preserve the distinguished three rays setwise.
    t = '        ptn[n - 1] = 0; ptn[tot - 1] = 0;'
    replace(main, t, t+'''
        int z=0;
        for(int p: {0,1}){
            for(int v=0;v<n;++v)if(int(F>>v&1)==p)lab[z++]=v;
            ptn[z-1]=0;
        }
        assert(z==n);
''')


def check(program=None):
    counts = Counter()
    total = 0
    for i, line, f, k, _ in cases():
        if k == 6:
            continue
        assert k in (4, 5)
        bases = [set(map(int, row.split(','))) for row in line.split()]
        mult = Counter(x for b in bases for x in b)
        iso = sum(all(mult[x] == 1 for x in b) for b in bases)
        if not iso:
            continue
        counts[k, f] += 1
        if program:
            env = dict(LEVEL='-1', C7='14' if k == 5 else '16')
            conflicts, cap, _, n = choices.run(
                program, 'S 29 13 '+line+'\n', env, 12000000, True)
            print(i, f, k, iso, conflicts, cap, n, flush=True)
            if cap or n:
                raise RuntimeError('unresolved')
            total += conflicts
    assert sum(counts.values()) == 36
    print(sorted(counts.items()))
    if program:
        print('conflicts', total)


if __name__ == '__main__':
    if len(sys.argv) == 1:
        check()
    else:
        prefix = Path(sys.argv[1]).resolve()
        work = Path.home()/'tmp'
        work.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=work) as directory:
            check(choices.build(Path(directory), prefix, amend))
