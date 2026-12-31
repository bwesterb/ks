"""The remaining wings (3,2,1) at twelve geometric bases."""
from collections import Counter
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from mate_projection import instances
from six import INTERIOR, replace_once
from row_priority import order_rows


def source():
    from mate_projection import source as initial
    s = initial()
    s = replace_once(s, 'int partner[30],npairs;', """
int partner[30],npairs,anchor;
RaySet active_ordinary;
""")
    i = s.index('        // Choose a (3,2,1)')
    j = s.index('        for(const auto& B:context){', i)
    s = s[:i]+"""
        // Maximise active ordinary rays perpendicular to the
        // wing, then the sum of k on its two other members.
        for(int i=n;i<n+4;i+=2)if(r[i]+r[i+1]==3){
            int d=popcount((adj[i]|adj[i+1])&active_ordinary);
            if(d>anchor)return false;
            if(d==anchor && k[i]+k[i+1]>k[axis[2]]+k[axis[3]])return false;
        }
""" + s[j:]
    s = replace_once(s, '        logs.fill();', """
        active_ordinary=shared&slots;
        anchor=popcount((adj[axis[2]]|adj[axis[3]])&active_ordinary);
        logs.fill();""")
    s = replace_once(s, 'cap[x]=7-r[x];', 'cap[x]=6-r[x]+(r[x]==3);')
    return order_rows(s)


def build(work):
    h = (INTERIOR/'log_order.hpp').read_text()
    h = replace_once(h, 'static_assert(Limit<=14);', 'static_assert(Limit<=22);')
    h = replace_once(h, '0x55555555', '0x5555555555555555ULL')
    h = replace_once(h, '0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL')
    h = replace_once(h, 'MaxEdges=45', 'MaxEdges=80')
    (work/'log_order.hpp').write_text(h)
    (work/'mate.cpp').write_text(source())
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                    '-I', work, work/'mate.cpp', '-o', work/'mate'], check=True)


def records(h, orders):
    full = instances(h, orders, support=True)
    data = {}
    counts = Counter()
    for tag, lines in full.items():
        n, s1, s2, s3, _, _ = tag
        if max(s1, s2, s3) > 2:
            continue
        data[tag] = lines
        counts[n, s1+1] += len(lines)
    print('Ordinary mates', h, sorted(counts.items()), flush=True)
    if h == 2:
        assert counts == {(29, 2): 68693, (29, 3): 63617,
                          (30, 2): 10419, (30, 3): 10451}
    else:
        assert h == 1
        assert counts == {(30, 2): 131055, (30, 3): 62408}
    return data


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    b = int(sys.argv[1])
    order = int(sys.argv[2]) if len(sys.argv) > 2 else None
    h0 = int(sys.argv[3]) if len(sys.argv) > 3 else None
    assert b in (2, 3)
    assert order in (None, 29, 30) and h0 in (None, 1, 2)
    assert (order, h0) != (29, 1)
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        build(work)
        for h, orders in ((2, (29, 30)), (1, (30,))):
            if order is not None and order not in orders:
                continue
            if h0 is not None and h != h0:
                continue
            for tag, lines in sorted(records(h, orders).items()):
                if tag[1]+1 != b or (order is not None and tag[0] != order):
                    continue
                print(tag, len(lines), flush=True)
                out = subprocess.check_output([work/'mate'], input=''.join(lines).encode('ascii'))
                if out:
                    print(out[:2000].decode('ascii'))
                    raise RuntimeError('Unresolved record')
    print('All checks passed')


if __name__ == '__main__':
    main()
