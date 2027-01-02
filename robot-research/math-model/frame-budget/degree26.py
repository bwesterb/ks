"""Replay the flat cases in 048g and 048h under the supplied directory."""
from argparse import ArgumentParser
from pathlib import Path
import re
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'flat-cost'))
import choices


def build(root, prefix, order=26):
    assert order in (26, 27)
    def amend(main):
        src = main.read_text()
        a = src.index('    // Only for the covered 29-ray')
        b = src.index('    // Symmetry breaking: lex-leader', a)
        code = (HERE/'degree26.inc').read_text()
        if order == 27:
            # Deleting two private slots now leaves 25 rays.
            assert code.count('n==26') == code.count('z<2') == 1
            code = code.replace('n==26', 'n==27').replace('z<2', 'z==0')
        main.write_text(src[:a]+code+'\n'+src[b:])
    return choices.build(root, prefix, amend)


def structure(line, t, order=26):
    """Expand ordinary rays in graph6 bit order, then fill private slots."""
    assert ord(line[0])-63 == t and len(line) == 1+(t*(t-1)//2+5)//6
    bases = [[] for _ in range(t)]
    m = 0
    for j in range(1, t):
        for i in range(j):
            a = j*(j-1)//2+i
            if (ord(line[1+a//6])-63) >> (5-a % 6) & 1:
                bases[i].append(m)
                bases[j].append(m)
                m += 1
    for basis in bases:
        while len(basis) < 3:
            basis.append(m)
            m += 1
        assert len(basis) == 3
    assert m == order
    return f"S {m} {t} "+' '.join(','.join(map(str, b)) for b in bases)+'\n'


def run(prog, data, order=26, cap=3000000):
    opts = (f'{order} -T -ri 50 -lo 1 -lt 1000 -M {cap} -4 6 -ring 30,12 -pick 3 '
            '-mc 3,12 -req 3,5,99 -reqf 1,1,300,0,7,16 -s 10').split()
    p = sp.run([prog, *opts, '-f', '/dev/stdin'], text=True, input=''.join(data),
               env={'LC_ALL':'C', 'CHAIN':'1'}, capture_output=True)
    if p.returncode:
        raise RuntimeError(p.stderr[-500:])
    summary, = [s for s in p.stderr.splitlines() if s.startswith(f'n={order} ')]
    assert f' structures={len(data)} ' in summary and ' hard=0 ' in summary
    rows = p.stdout.splitlines()
    assert all(row.startswith('CAND ') for row in rows)
    assert f' candidates={len(rows)} ' in summary
    work = int(re.search(r'^WORK conf=(\d+)', p.stderr, re.MULTILINE)[1])
    return p.stdout, work


def main():
    parser = ArgumentParser()
    parser.add_argument('work', type=Path)
    parser.add_argument('prefix', type=Path)
    parser.add_argument('geng')
    parser.add_argument('rows', type=int, nargs='*')
    parser.add_argument('--order', type=int, choices=[26, 27], default=26)
    args = parser.parse_args()
    n = args.order
    args.work.mkdir(exist_ok=True, parents=True)
    prog = build(args.work, args.prefix, n)
    test = args.work/'check'
    sp.run(['g++', '-O3', '-std=c++20', '-I', HERE.parent,
            HERE/'degree_check.cpp', '-o', test], check=True)
    sizes = {26: [1962, 7926, 16182, 10984, 972],
             27: [1346, 7551, 26294, 40397, 16138, 455]}[n]
    for t in args.rows or range(12+len(sizes), 12, -1):
        assert 13 <= t <= 12+len(sizes)
        g = sp.check_output([args.geng, '-qtfD3', str(t), str(3*t-n)], text=True)
        data = [structure(line, t, n) for line in g.splitlines()]
        assert len(data) == sizes[t-13]
        batch, cap = 250, 3000000
        if n == 27:
            batch, cap = (5, 30000000) if t == 13 else (150, 15000000)
        conflicts = 0
        out = args.work/f'cases{t}'
        with out.open('w') as stream:
            for j in range(0, len(data), batch):
                candidates, work = run(prog, data[j:j+batch], n, cap)
                stream.write(candidates)
                conflicts += work
        with out.open() as stream:
            p = sp.run([test, '1'], stdin=stream, text=True, capture_output=True, check=True)
        cnt, survivors = map(int, p.stderr.split())
        assert cnt == len(out.read_text().splitlines())
        assert not survivors and not p.stdout
        print(t, len(data), conflicts, cnt, survivors, flush=True)


if __name__ == '__main__':
    main()
