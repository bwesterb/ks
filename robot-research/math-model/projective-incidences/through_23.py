"""Bounds and replay for 104g. Use assertions. The default checks the ranges."""
import argparse
import subprocess as sp
from dense import NEXT, check_example


MAX = {12:21, 13:24, 14:26, 15:28, 16:31, 17:33, 18:36}
# Ranges can be a little wider than necessary to share the graph input.
BUCKET = {12:(18,21), 13:(20,22), 14:(22,25), 15:(24,28),
          16:(26,31), 17:(29,33)}
COUNT = {12:57, 13:476, 14:6003, 15:90736, 16:1637997, 17:30732447}
FULL = {
    (19,5):2909, (19,6):170,
    (20,5):40228, (20,6):3047,
    (21,5):552928, (21,6):64302,
    (22,5):7604398, (22,6):1569077,
    (23,5):26101301, (23,6):49112782, (23,7):110902,
}


def cases():
    maximum = MAX.copy()
    examples = check_example(NEXT)
    keys = set()
    for n in range(19,24):
        m = 3*n-17
        assert maximum[n-1] == m-4 and examples[n] == m-1
        for d in range((2*m+n-1)//n,(n-1)//3+1):
            r = n-d-1
            es = {m-d-a-b for a in range(d//2+1)
                  for b in range(3*d-2*a,min(r,d*(d-1)-2*a)+1)
                  if 4*r-b <= 2*(m-d-a-b) <= d*r-b
                  and m-d-a-b <= maximum[r]}
            if not es:
                assert (n,d) == (22,7)
                continue
            if d == 7:
                lo, hi, count = 27,27,8280
                flag = '-fd3'
            else:
                lo, hi = BUCKET[r]
                count = COUNT[r]
                flag = '-fd3D6'
            assert lo <= min(es) and max(es) <= hi
            keys.add((n,d))
            yield n, m, d, r, flag, f'{lo}:{hi}', count
        maximum[n] = m-1
    assert keys == FULL.keys()


def trial(geng, extend, n, m, d, r, flag, interval, count):
    # The r=17 bucket was run as the two disjoint classes 0/2 and 1/2.
    # Only the total over these two classes is relevant.
    read = full = 0
    for extra in ([['0/2'], ['1/2']] if r == 17 else [[]]):
        with sp.Popen([geng,flag,str(r),interval,*extra],stdout=sp.PIPE) as gen:
            result = sp.run([extend,str(n),str(m),str(d),'4'],
                            stdin=gen.stdout,capture_output=True,check=True)
            gen.stdout.close()
            assert gen.wait() == 0
        assert not result.stdout
        row = list(map(int,result.stderr.splitlines()[-1].split()))
        print('checked', *row, flush=True)
        assert len(row) == 10 and row[:4] == [n,m,d,4] and row[-1] == 0
        read += row[4]
        full += row[-2]
    assert (read,full) == (count,FULL[n,d])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--geng', help='path to geng for a full replay')
    parser.add_argument('--extend', default='./extend_star')
    parser.add_argument('--through', type=int, default=23, choices=range(19,24))
    opt = parser.parse_args()
    for item in list(cases()):
        if item[0] <= opt.through:
            print('input', *item, flush=True)
            if opt.geng:
                trial(opt.geng, opt.extend, *item)
