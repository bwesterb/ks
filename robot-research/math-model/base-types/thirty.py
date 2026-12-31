"""Finite check for 056k, a three-centre path on thirty rays."""
from collections import Counter
from itertools import combinations_with_replacement, product
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import star
from last import SIDES, TRIPLES
from six import encode, replace_once

HERE = Path(__file__).resolve().parent


def words(count):
    # The first word is the marked side in plane 2.
    for p in SIDES[1]:
        k = [count[0], count[1]-1, count[2]]
        for a, b, c in product(*(combinations_with_replacement(z, n)
                                 for z, n in zip(SIDES, k))):
            for gs in combinations_with_replacement(TRIPLES, 8-sum(count)):
                if any(all(u in v for v in gs) and
                       any(all(u in v for v in s) for s in (a, (p,)+b, c))
                       for u in '0123'):
                    continue
                w = (p, *sorted(a+b+c+gs))
                least = True
                for d in (1, 2, 3):
                    m = [''.join(sorted(str(int(c) ^ d) for c in x)) for x in w]
                    if (m[0], *sorted(m[1:])) < w:
                        least = False
                if least:
                    yield w


def graph(w):
    vertices = [(int(c), j) for c in '0123' for j, v in enumerate(w) if c in v]
    adj = {(x, y) for x, (_, a) in enumerate(vertices)
           for y, (_, b) in enumerate(vertices) if x < y and a == b}
    colour = ''.join(str(c) for c, _ in vertices)
    p = next(i for i, (_, a) in enumerate(vertices) if a == 0)
    return f'{encode(len(vertices), adj)} {colour} {p}\n'


def compile_check(work):
    shutil.copyfile(HERE/'thirty.hpp', work/'star.hpp')
    shutil.copyfile(HERE/'thirty_search.hpp', work/'star_search.hpp')
    star.compile_star(work)
    # Descendants only need rows unsatisfied at their parent.
    src = work/'star.cpp'
    s = src.read_text()
    s = replace_once(s, 'void search(const Pattern& p, State state){', '''
vector<int> frontier[4*Bits+2];
void descend(const Pattern& p,State state,int level){
    auto &next=frontier[level+1];
    next.clear();''')
    old = '''for(const Set& r:rows){
        if(!(r&state.used).empty())continue;'''
    assert s.count(old) == 2
    s = s.replace(old, '''for(int j:frontier[level]){
        const Set& r=rows[j];
        if(!(r&state.used).empty())continue;
        next.push_back(j);''')
    s = replace_once(s, 'search(p,child);', 'descend(p,child,level+1);')
    s = replace_once(s, 'void Pattern::solve(){', '''
void search(const Pattern& p,State state){
    frontier[0].clear();
    for(int j=0;j<int(rows.size());j++)frontier[0].push_back(j);
    descend(p,state,0);
}

void Pattern::solve(){''')
    src.write_text(s)
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                    '-DKS_INTERIORS=18', '-DKS_SIGNED_ORDERS', '-DKS_PROGRESS', '-I', HERE,
                    src, '-o', work/'star'], check=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    counts = sorted((t for t in product((1, 2, 3), repeat=3) if 6 <= sum(t) <= 8),
                    key=sum, reverse=True)
    data = [(t, [graph(w) for w in words(t)]) for t in counts]
    assert Counter({t: len(records) for t, records in data if records}) == {
        (2, 3, 3): 2, (3, 2, 3): 2, (3, 3, 2): 2,
        (2, 2, 3): 4, (2, 3, 2): 4, (3, 2, 2): 4,
        (1, 2, 3): 2, (1, 3, 2): 2, (2, 1, 3): 1,
        (2, 2, 2): 9, (2, 3, 1): 2, (3, 1, 2): 1, (3, 2, 1): 2,
    }
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        compile_check(work)
        for tag, records in data:
            if records:
                print(tag, 'graphs', len(records), flush=True)
                out = subprocess.check_output([work/'star'], input=''.join(records).encode('ascii'))
                if out:
                    print(out[:2000].decode('ascii'))
                    raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__ == '__main__':
    main()
