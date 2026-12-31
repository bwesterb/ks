"""Check the equality case of 056d using the arbitrary-list search of 056."""
from itertools import permutations
from pathlib import Path
import subprocess
import tempfile

import six
import profiles
import cubic
from cubic import system, seeds
from profiles import bits
from verify12 import plane_graph


def target_labels():
    """Identify each interior by its octant and the word of its unique residual base."""
    keys = {}
    letters = list(seeds)
    for i in range(3):
        for words in ((('A', i), ('B', i), ('C', (i+1)%3)),
                      (('D', i), ('E', (i-1)%3))):
            colors = [0 if x == 'A' else 1+j for x, j in words]
            for (x, j), c in zip(words, colors):
                key = (c, tuple(sorted(colors)))
                assert key not in keys
                keys[key] = 1 << (3*letters.index(x)+j)
    assert len(keys) == 15
    return keys


def identify(line):
    n, *masks = map(int, plane_graph(line).split())
    assert n == len(masks) == 39
    _, octants, *_ = line.split()
    assert len(octants) == 15
    target, _, axes = system()
    keys = target_labels()
    fixed = sum(keys.values()) | axes
    rest = {adj & fixed: bit for bit, adj in target.items() if not (bit & fixed)}
    assert len(rest) == 21

    def check(p):
        colours = [p[int(y)] for y in octants]
        image = {}
        for i in range(15):
            near = (masks[i] & ((1 << 15)-1)) | (1 << i)
            word = tuple(sorted(colours[b.bit_length()-1] for b in bits(near)))
            image[1 << i] = keys[colours[i], word]
        for j in range(1, 4):
            image[1 << (14+j)] = 1 << (p[j]-1)
        low = (1 << 18) - 1
        for i in range(18, 39):
            support = sum(image[b] for b in bits(masks[i] & low))
            if support not in rest:
                return False
            image[1 << i] = rest[support]
        if len(set(image.values())) != 39:
            return False
        return all(target[image[1 << i]] == sum(image[b] for b in bits(m))
                   for i, m in enumerate(masks))
    return any(check((0,)+p) for p in permutations((1, 2, 3)))


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    cases = sorted(six.incidences(['012', '013', '023', '23', '13', '12']))
    assert len(cases) == 746
    data = ''.join(f'{g} {c}\n' for g, c in cases).encode('ascii')
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        six.compile_check(work)
        output = subprocess.check_output([work/'relations'], input=data)
    records = output.decode('ascii').splitlines()
    assert len(records) == 2 and all(identify(record) for record in records)
    print('Both records contain exactly the 39-ray graph of 056c.')
    for name in ['ck31', 'peres33']:
        profiles.check(name)
    cubic.main()


if __name__ == '__main__':
    main()
