"""107zu. Search weight 23 with maximum weight two."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess as sp

from weight23 import source as high


def source():
    s = high()
    hook = 'int minr,maxr;'
    assert s.count(hook) == 1
    s = s.replace(hook, '''bool independent(Mask x,int t){
    if(t==0)return true;
    while(popcount(x)>=t){
        int i=first(x);
        x&=x-1;
        if(independent(x&~A[i],t-1))return true;
    }
    return false;
}
int minr,maxr;''')
    hook = '    all=bit(n)-1;'
    assert s.count(hook) == 1
    s = s.replace(hook,hook+'\n    if(independent(all,8-minr))return;')
    hook = '    if(ct.refuted(n,A.data(),6))return;\n'
    assert s.count(hook) == 1
    return s.replace(hook,'')


def run(geng, solver):
    total = [0,0,0]
    for n in range(3, 16):
        with sp.Popen([geng, '-qfd2', str(n)], stdout=sp.PIPE) as gen:
            result = sp.run([solver, '2', '2'], stdin=gen.stdout,
                            capture_output=True, check=True)
            gen.stdout.close()
            assert gen.wait() == 0
        data = result.stderr.decode().splitlines()
        assert not result.stdout
        print(n, *data, flush=True)
        assert data[0].startswith('inputs ')
        for row in data[1:]:
            _, full, signs, intervals = map(int, row.split())
            for j, count in enumerate([full, signs, intervals]):
                total[j] += count
    print('total', *total)
    assert total == [1931,1,0]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--solver', type=Path)
    parser.add_argument('--run', nargs=2, metavar=('GENG', 'SOLVER'))
    args = parser.parse_args()
    if args.solver:
        args.solver.write_text(source())
    elif args.run:
        run(*args.run)
    else:
        parser.error('specify --solver or --run')
