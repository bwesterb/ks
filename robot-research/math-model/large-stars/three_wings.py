"""057zl. Case G of 057zi with one fewer private wing."""
from collections import Counter
from pathlib import Path
import os
import subprocess
import tempfile

from star_frames import single

HERE = Path(__file__).resolve().parent


def remove_wing(line):
    N, kind, n, first, words, *tail = line.split()
    N, kind, n, first = map(int, (N, kind, n, first))
    assert (N, kind) == (30, 7)
    entries = list(map(int, tail))
    normals, slots = entries[:N-n], entries[N-n:]
    assert normals[-3:] == [1, 2, 3] and len(slots) == 39
    count = Counter(slots)
    drop, = [j for j in range(1, 4)
             if all(count[t] == 1 for t in slots[3*j+1:3*j+3])]
    start = n+2*drop-2
    assert slots[3*drop:3*drop+3] == [first, start, start+1]
    del slots[3*drop:3*drop+3]
    del normals[start-n:start-n+2]
    assert all(t not in (start, start+1) for t in slots)
    base = (28, 7, n, first-2, words, *normals,
            *(t-2 if t > start else t for t in slots))
    return ' '.join(map(str, base))+'\n'


def checker():
    s = (HERE/'star_contacts.cpp').read_text()
    for before, after in [
            ('array<RaySet,13>', 'array<RaySet,12>'),
            ('context[13]', 'context[12]'),
            ('i<n+6', 'i<n+4'),
            ('a+b>9', 'a+b>8'),
            ('a+1+b<=9', 'a+1+b<=8'),
            ('cap[z],9-a', 'cap[z],8-a'),
            ('if(r[x]==4)', 'if(r[x]==3)'),
            ('cap[x]=7-r[x]', 'cap[x]=6-r[x]'),
            ('rbit(13)-1', 'rbit(12)-1'),
            ('j<13', 'j<12'),
            ('r[x]<=4', 'r[x]<=3'),
            ('C.missing=12', 'C.missing=11')]:
        assert before in s
        s = s.replace(before, after)
    return s


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    model = HERE.parent
    h = (model/'interior/log_order.hpp').read_text()
    for before, after in [('Limit<=14', 'Limit<=22'),
                          ('0x55555555', '0x5555555555555555ULL'),
                          ('0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL'),
                          ('MaxEdges=45', 'MaxEdges=80')]:
        assert h.count(before) == 1
        h = h.replace(before, after)
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        (work/'log_order.hpp').write_text(h)
        (work/'check.cpp').write_text(checker())
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                        '-I', work, '-I', model, work/'check.cpp', '-o', work/'check'],
                       check=True)
        lines = sorted({remove_wing(line) for line in single(7)})
        print('frames', len(lines), flush=True)
        subprocess.run([work/'check'], input=''.join(lines).encode('ascii'), check=True)


if __name__ == '__main__':
    main()
