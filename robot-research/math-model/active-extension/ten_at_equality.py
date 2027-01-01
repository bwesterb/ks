"""030g. Check nineteen active rays with at most ten retained contexts."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/'cubic-zero'), str(ROOT/'large-stars')]
import four_nineteen as four
import nine_nineteen as nine
import nineteen_active
import seventeen
import sixteen
import small_contexts

# Bare, nodes, minimal covers, passing deletions, first survivors.
COUNTS = {
    5: (861,6149735625,239110056,213692226,197),
    6: (168,3476504632,90277057,81379310,19),
    7: (33,653981283,8634912,8143271,0),
    8: (6,34556732,205566,203867,0),
}


class NoPriorRestrictions:
    omit = set()
    proved = set()


def extend(graphs, exe):
    """Test putting the pole at zero, even with additional pair requirements."""
    nodes = depth = 0
    for i, g in enumerate(graphs):
        state = nineteen_active.Trial(g, exe, NoPriorRestrictions())
        if not state.run('base') and state.witness(1) is None:
            raise RuntimeError(f'unresolved graph {i}: {g}')
        nodes += state.nodes
        depth = max(depth, state.longest)
    print('extensions',len(graphs),'nodes',nodes,'max depth',depth,flush=True)


def check(work, exe, path, k, total, counts):
    lines = path.read_text().splitlines()
    result = work/'raw'
    assert lines[-1].startswith('frames ')
    result.write_text('\n'.join(lines[:-1])+'\n')
    observed, graphs = seventeen.read([result],19)
    if counts is not None:
        assert tuple(observed) == counts
    unique = {}
    for g in graphs:
        assert small_contexts.signature(g,19) == (k,total)
        unique.setdefault(seventeen.relabel(g,19),g)
    left = sixteen.survivors(exe,list(unique.values()),64)
    print('pairs',k,'grouped',len(unique),'after intervals',len(left),flush=True)
    extend(left,exe)
    return len(unique),len(left)


def generate(directory):
    directory.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        for k in range(4,9):
            if k == 4:
                search = four.base.build(work)
            elif k == 5:
                search = nine.build(work,10)
            with (directory/f'k{k}').open('w') as f:
                subprocess.run([search,'19',str(k),str(k)],stdout=f,check=True)


def verify(work, paths):
    exe, left = four.residual(work,paths[0])
    extend(left,exe)
    for k,path in enumerate(paths[1:],5):
        _, retained = check(work,exe,path,k,10,COUNTS[k])
        assert retained == {5:11,6:3,7:0,8:0}[k]


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--logs',nargs=5,type=Path,help='complete k=4 through 8 logs in order')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        if args.logs:
            paths = args.logs
        else:
            generate(work)
            paths = [work/f'k{k}' for k in range(4,9)]
        verify(work,paths)


if __name__ == '__main__':
    main()
