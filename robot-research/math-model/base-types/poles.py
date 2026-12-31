"""Twelve bases with an extra pair between rays of multiplicity three.
Reuse the projection and transversal checker of 056n, changing the frame.
"""
from itertools import combinations, product
from pathlib import Path
import os
import subprocess
import tempfile

from six import INTERIOR, replace_once

HERE = Path(__file__).resolve().parent


def identify():
    # The first two words are the sides. The other four form a
    # prescribed list, one interior triple missing each octant.
    words = [(0, 1), (0, 2)] + list(combinations(range(4), 3))
    positions = [(j, a) for j, word in enumerate(words) for a in word]
    groups = [[] for _ in words]
    used = []

    def visit(i):
        if len(used)+len(positions)-i < 12:
            return
        if i == len(positions):
            yield ''.join(str(a) for a, _ in used), list(map(tuple, groups))
            return
        j, a = positions[i]
        for x, (c, J) in enumerate(used):
            if a != c or len(J) >= 3:
                continue
            # At either pole no ray repeats three times in untouched
            # bases. Two bases cannot share two rays.
            if len(J) == 2 and J != [0, 1]:
                continue
            if any(set(groups[j]).intersection(groups[k]) for k in J):
                continue
            groups[j].append(x)
            J.append(j)
            yield from visit(i+1)
            J.pop()
            groups[j].pop()
        groups[j].append(len(used))
        used.append((a, [j]))
        yield from visit(i+1)
        used.pop()
        groups[j].pop()

    yield from visit(0)


def forms():
    for c, group in identify():
        n = len(c)
        # One unpaired normal in each plane indicated by a or b.
        for a, b in product(range(2), repeat=2):
            N = n+14+a+b
            x, y = N-2, N-1
            normal = [n+12 if a else n+1, n+12+a if b else n+7]
            sides = [group[i]+(normal[i],) for i in range(2)]
            axes = [x]*3+[y]*3
            wings = [(z, n+2*i, n+2*i+1) for i, z in enumerate(axes)]
            bases = wings+sides+group[2:]
            adj = [set() for _ in range(N)]
            edges = [(x, y)]
            if a:
                edges.append((x, normal[0]))
            if b:
                edges.append((y, normal[1]))
            for B in bases:
                edges.extend(combinations(B, 2))
            for u, v in edges:
                adj[u].add(v)
                adj[v].add(u)
            if any(len(adj[u] & adj[v]) > 1 for u, v in combinations(range(N), 2)):
                continue
            if sum(bool(adj[u] & adj[v]) for u, v in edges) != 36:
                continue
            yield N, ' '.join(map(str, (N, n, c, *sum(bases, ()))))+'\n'


def source():
    s = (HERE/'high_frame.cpp').read_text()
    # Two axes and twelve paired normals. No basis can be omitted.
    s = s.replace('N-3', 'N-2').replace('n+8', 'n+12')
    s = replace_once(s, 'fewer=(u[1]==7||u[2]==7||u[3]==7);', 'fewer=false;')
    # Replace the omitted-basis test with the unpaired-normal demands.
    i = s.index('        if(fewer)for')
    j = s.index('        for(int x=0;x<N;x++){', i)
    s = s[:i]+'        for(int h=n+12;h<N-2;h++)need[h]=2;\n'+s[j:]
    # Add the axial extra pair before the other mandatory extra pairs.
    s = replace_once(s, '        for(int h=n+12;h<N-2;h++){\n',
                     '        if(!ok({N-2,N-1}))return false;\n'
                     '        push({N-2,N-1});\n'
                     '        for(int h=n+12;h<N-2;h++){\n')
    # Input has six wings, then six residual bases.
    for old, new in [
            ('N-4+plane[h]', 'N-3+plane[h]'),
            ('14<=n', '12<=n'),
            ('u[i]=7;', 'u[i]=6;'),
            ('if(j>=1&&j<=4){', 'if(j<6){'),
            ('x-N+4', 'x-N+3'),
            ('n+2*(j-1)', 'n+2*j'),
            ('else if(j>=5&&z>=n)', 'else if(z>=n)'),
            ('for(int j=5;j<12;j++)', 'for(int j=6;j<12;j++)')]:
        s = replace_once(s, old, new)
    # Rule 1 at every ray suffices at all orders.
    s = replace_once(s, 'cap[x]=7-r[x]', 'cap[x]=8-r[x]')
    return s.replace('[30]', '[32]').replace('N<=30', 'N<=32')


def compile_check(work):
    # Keep the 19-slot order representation from 056n.
    h = (INTERIOR/'log_order.hpp').read_text()
    h = replace_once(h, 'static_assert(Limit<=14);', 'static_assert(Limit<=19);')
    h = replace_once(h, '0x55555555', '0x5555555555555555ULL')
    h = replace_once(h, '0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL')
    h = replace_once(h, 'MaxEdges=45', 'MaxEdges=60')
    (work/'log_order.hpp').write_text(h)
    (work/'poles.cpp').write_text(source())
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                    '-I', work, work/'poles.cpp', '-o', work/'high'], check=True)


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    data = {n: [] for n in range(26, 33)}
    for N, line in forms():
        data[N].append(line)
    count = {n: len(lines) for n, lines in data.items()}
    print(count, flush=True)
    assert tuple(count.values()) == (2131, 5301, 4445, 1536, 287, 27, 1)
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        compile_check(work)
        for N, lines in data.items():
            print(N, flush=True)
            run = subprocess.run([work/'high'], input=''.join(lines).encode('ascii'),
                                 capture_output=True, check=True)
            print(run.stderr.decode('ascii'), end='', flush=True)
            out = run.stdout
            if out:
                print(out[:2000].decode('ascii'))
                raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__ == '__main__':
    main()
