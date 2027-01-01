"""Identify the residual adjacency matrices in 091u."""
import argparse
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile

import four_nineteen as first
import golden
import other_cubic
from marked import dot
import sixteen


TABLE = [
    'AG CN DQ EN FG FQ HO KR PS',
    'CQ DG EQ FG HN HR KO PS',
    'CG DQ EG FQ HN HR KO PS',
    'CG DQ EG FQ HN KO KR PS',
    'CN DQ EG FQ GO HR KP KS',
    'CQ DN EQ FN GO HR KP OS',
    'CQ DN EQ FN GO HR KS PR',
    'ACI BJK DLM INO JNP QRS BE CG DP DQ EG FL FO HJ HM KR NS',
    'ACI BJK ILM JLN MOP QRS BE CG CQ DN DO EG FM FR HJ HS KP',
]


def pattern(i):
    edges = TABLE[i]
    if i < 7:
        edges += ' ACI BEJ IKL JKM NOP QRS DM FL'
    g = [0]*19
    for word in ('AB CD EF GH '+edges).split():
        for a,b in combinations(word,2):
            sixteen.join(g,ord(a)-65,ord(b)-65)
    return sixteen.augment(g,4)


def check(left):
    expected = [pattern(i) for i in range(len(TABLE))]
    assert sorted(left) == sorted(expected)
    golden.check()
    other_cubic.check()
    for g,V in zip(expected[7:],other_cubic.cases(),strict=True):
        assert all(not dot(V[i],V[j]) for i,j in combinations(range(24),2)
                   if g[i]>>j&1)


def main():
    if not __debug__:
        raise SystemExit('Use assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log',type=Path,help='complete 19 4 4 classifier output')
    path = parser.parse_args().log
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        if path is None:
            exe = first.base.build(work)
            path = work/'result'
            with path.open('w') as f:
                subprocess.run([exe,'19','4','4'],stdout=f,check=True)
        exe,left = first.residual(work,path)
        check(left)


if __name__ == '__main__':
    main()
