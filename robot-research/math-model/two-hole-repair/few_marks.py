"""107v. Search for a failure of the five-mark matching condition."""
import argparse
from collections import Counter
from pathlib import Path
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
MOD = HERE.parent
sys.path[:0] = [str(MOD/'flat-cost'), str(MOD/'loose-thirteen')]
import choices
from matching import cases
from chain_search import bench


def build(root, prefix):
    root.mkdir(exist_ok=True, parents=True)
    choices.c.build(root, prefix, False)
    main = root/'solver/kbH.cpp'
    line = '    // Symmetry breaking: lex-leader for generators of Aut(structure).'
    bench.replace(main, line, (HERE/'few_marks.inc').read_text() + '\n' + line)
    flags = ['-O3', '-march=native', '-std=c++20', '-I', prefix/'include',
             '-I', bench.HERE, '-I', root, '-I', MOD/'flat-cost']
    lib = prefix/'lib'
    if (lib/'x86_64-linux-gnu/libnautyL1.a').exists():
        lib /= 'x86_64-linux-gnu'
    sp.run(['g++', *flags, main, lib/'libnautyL1.a', lib/'libcadical.a',
            '-o', root/'low'], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work', type=Path)
    parser.add_argument('--build', type=Path, metavar='PREFIX')
    parser.add_argument('--limit', type=int, choices=range(9))
    parser.add_argument('--cap', type=int, default=6000000)
    parser.add_argument('--only', type=int, nargs='+')
    args = parser.parse_args()
    root = args.work.resolve()
    if args.build:
        build(root, args.build.resolve())
    if args.limit is None:
        if not args.build:
            parser.error('specify --limit or --build')
        return
    selected = set(args.only or [])
    done, conflicts = Counter(), Counter()
    unresolved = []
    for i, line, f, k, _ in cases():
        if k == 6 or selected and i not in selected:
            continue
        t = 'S 29 13 '+line+'\n'
        env = {'BOUNDARY': str(args.limit)}
        c, h, us, a = choices.run(root/'low', t, env, args.cap, True)
        print(i, f, k, c, h, a, round(us/1e6, 2), flush=True)
        if h or a:
            unresolved.append(i)
        done[f, k] += 1
        conflicts[f, k] += c
    assert sum(done.values()) == (len(selected) or 60)
    if unresolved:
        raise RuntimeError(('unresolved lines', unresolved))
    for group in sorted(done):
        print('full, matching', *group, 'lines', done[group],
              'conflicts', conflicts[group])


if __name__ == '__main__':
    main()
