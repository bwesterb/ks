"""Replay the 011 row with the transposed incidence index of 094e."""
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'eight-off'))
import run


def solver():
    s = run.source()
    i = s.index('void solve(State h')
    j = s.index('void read_input()')
    s = s[:i] + '\n' + (HERE/'packed.inc').read_text() + '\n' + s[j:]
    assert s.count('void prepare(') == s.count('    n_rows+=rows.size();') == 1
    assert s.count('conflicts(root);prepare(root);') == 1
    s = s.replace('void prepare(', 'int frequency[MAXE];\nvoid prepare(')
    s = s.replace('    n_rows+=rows.size();', '''    n_rows+=rows.size();
    fill(frequency,frequency+count_edges,0);
    for(auto q:rows)while(!q.empty())frequency[q.take()]++;
    for(int e=0;e<count_edges;e++)frequency[e]=100*frequency[e]/(1+rows.size());''')
    return s.replace('conflicts(root);prepare(root);',
                     'conflicts(root);prepare(root);index_rows();')


def build(work):
    work.mkdir(parents=True, exist_ok=True)
    s = (HERE/'flat.cpp').read_text()
    test = 'loose<0 ? isolated>=-loose : isolated<loose'
    assert s.count(test) == 1
    (work/'exact.cpp').write_text(s.replace(test, 'isolated!=loose'))
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-march=native',
                    work/'exact.cpp', '-o', work/'exact'], check=True)
    run.seven.source = solver
    run.seven.build(work, 13)


if __name__ == '__main__':
    build(Path(sys.argv[1]).resolve())
