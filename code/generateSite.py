""" Generates the graph pages for the Hugo site under ../site.

Python 3, standard library only.

For each graph in ../graphs/class (small graphs) and ../graphs/candidates it
writes a content page with JSON front matter into ../site/content/<section>/.
A page holds only data: ../site/static/js/graph.js draws the graph in the
browser and writes out the reduce script, which is stored here in a compact
form (see pack_script).  The two pages that the paper cites also hold a plain
version, for readers without JavaScript.
"""

import re
import os
import json
import shutil
import binascii

BASE = os.path.dirname(os.path.abspath(__file__))
GRAPHS = os.path.join(BASE, '..', 'graphs')
SITE = os.path.join(BASE, '..', 'site')


# Cited in the paper, so these also have to work without JavaScript.
CITED = ('49743f49514769444f', '4d4b3f4b3f603f47414641654953625f3f')

DIGITS = '0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'

HEAD = """
load_package redlog;
rlset R;

procedure d(x,y);
    (first x) * (first y) +
    (second x) * (second y) +
    (third x) * (third y);

procedure k(x,y);
    {(second x)*(third y) - (third x)*(second y),
     (third x)*(first y) - (first x)*(third y),
     (first x)*(second y) - (second x)*(first y)};

v0c1 := 1; v0c2 := 0; v0c3 := 0;
v1c1 := 0; v1c2 := 1; v1c3 := 0;
"""


def pack_script(script):
    """ Splits a reduce script into its variable parts.

    n: the number of free vectors v0, v1, ...;  x: the cross products, two
    digits each, which number the factors: first the free vectors, then the
    earlier cross products;  q: the pairs that must not be parallel;  d: the
    pairs that must be orthogonal;  s, g: what fixes further coordinates;
    e: the quantified coordinates. """
    n = len(re.findall(r'^v\d+ := ', script, re.M))
    number = {'v%d' % i: i for i in range(n)}
    products = []

    def index(expr):
        if expr not in number:
            products.append(''.join(DIGITS[index(a)] for a in factors(expr)))
            number[expr] = len(number)
        return number[expr]

    def pairs(kind, rest):
        return ''.join(DIGITS[index(a)] for line in re.findall(
                    kind + r'(\(.*\))' + rest, script, re.M)
                    for a in factors('k' + line))
    q = pairs(r'^neq\d+ := k', '; .*$')
    d = pairs(r'^       d', ' = 0 and $')
    packed = {
        'n': n, 'x': ''.join(products), 'q': q, 'd': d,
        's': re.findall(r'^(v\d+c\d := -?\d+;.*)$', script, re.M)[2:],
        'g': ''.join(re.findall(r'^neq\d+ := .*?; (.*)$', script, re.M)),
        'e': re.findall(r'^     ex\((\w+),', script, re.M)}
    if unpack_script(packed) != script:
        raise ValueError('reduce script does not have the expected form')
    return packed


def factors(expr):
    """ 'k(a,b)' -> a, b """
    depth = 0
    for i, c in enumerate(expr):
        depth += (c == '(') - (c == ')')
        if c == ',' and depth == 1:
            return expr[2:i], expr[i+1:-1]


def unpack_script(p):
    """ The inverse of pack_script; graph.js does the same. """
    exprs = ['v%d' % i for i in range(p['n'])]

    def pairs(code):
        for i in range(0, len(code), 2):
            yield '%s,%s' % tuple(exprs[DIGITS.index(c)]
                                  for c in code[i:i+2])
    for i in range(0, len(p['x']), 2):
        exprs.append('k(%s)' % next(pairs(p['x'][i:i+2])))
    out = HEAD
    for i in range(p['n']):
        out += '\nv%d := {v%dc1, v%dc2, v%dc3}; ' % (i, i, i, i)
    for line in p['s']:
        out += '\n' + line
    for i, pair in enumerate(pairs(p['q'])):
        out += '\nneq%d := k(%s); ' % (i, pair)
    out += p['g'] + '\nphi := '
    for i in range(len(p['q']) // 2):
        out += ('\n       (first neq%d neq 0 or\n        second neq%d neq 0 or'
                '\n        third neq%d neq 0) and ' % (i, i, i))
    for pair in pairs(p['d']):
        out += '\n       d(%s) = 0 and ' % pair
    out += '\n        true;\nrlqe '
    for var in p['e']:
        out += '\n     ex(%s,' % var
    return out + 'phi' + ')' * len(p['e']) + ';\n'


def n_vertices_of(safe_name):
    """ Vertex count straight from the (hex-encoded graph6) filename. """
    return binascii.unhexlify(safe_name)[0] - 63


# In 364 of the embeddings in ../graphs/class two vertices have the same ray,
# because full_grid in vectorsystem.py returns both v and -v if the first
# coordinate is 0.  These replace most of them.
with open(os.path.join(GRAPHS, 'class-embeddings.json')) as _f:
    EMBEDDINGS = json.load(_f)

# The other embeddable graphs have rounded unit vectors, found by
# embeddings.py: graph, number of decimals, coordinates as whole numbers.
# embeddings.py proved that an exact solution lies close by, except where the
# number of decimals has a question mark: there we only have Reduce's answer.
ROUNDED = {}
with open(os.path.join(GRAPHS, 'class-embeddings-rounded.txt')) as _f:
    for _line in _f:
        _name, _digits, *_c = _line.split()
        _c = [int(c) for c in _c]
        ROUNDED[_name] = (int(_digits.rstrip('?')), '?' not in _digits,
                          [_c[i:i+3] for i in range(0, len(_c), 3)])


# Why graphs without a smaller unembeddable part are not embeddable, where we
# know more than the answer of Reduce.  'signs': refuted by the sign test.
# 'sines': equations to multiply, written as [power*]vertices; a minus sign
# means divide.  pqrt:  cos^2(p,t) = sin^2(p,r) sin^2(q,t), for a path p-q-r-t;
# wab:  cos^2(w,a) <= sin^2(w,b), for an edge ab.
with open(os.path.join(GRAPHS, 'class-reasons.json')) as _f:
    REASONS = json.load(_f)


def neighbours(graph6):
    n = ord(graph6[0]) - 63
    bits = [(ord(c) - 63) >> (5 - i) & 1 for c in graph6[1:] for i in range(6)]
    adj = [set() for _ in range(n)]
    for (x, y), joined in zip([(x, y) for y in range(n) for x in range(y)],
                              bits):
        if joined:
            adj[x].add(y)
            adj[y].add(x)
    return adj


def check_sines(graph6, reason):
    """ The product must leave only powers of numbers of at most 1, at least
    one of them below 1, on the side where a number of at least 1 is needed. """
    adj = neighbours(graph6)
    power = {}

    def add(kind, u, v, m):
        if v in adj[u]:
            assert kind == 's', graph6     # the sine of a right angle is 1
            return
        key = kind, min(u, v), max(u, v)
        power[key] = power.get(key, 0) + m
    for token in reason.split():
        m, _, vs = token.rpartition('*')
        if vs[0] == '-':
            m, vs = '-1', vs[1:]
        m, vs = int(m or 1), [DIGITS.index(c) for c in vs]
        assert len(set(vs)) == len(vs)
        if len(vs) == 4:
            p, q, r, t = vs
            assert q in adj[p] and r in adj[q] and t in adj[r], graph6
            add('c', p, t, m)
            add('s', p, r, -m)
            add('s', q, t, -m)
        else:
            w, a, b = vs
            assert m > 0 and b in adj[a] and w not in adj[a] | adj[b], graph6
            add('c', w, a, m)
            add('s', w, b, -m)
    assert all(m <= 0 for m in power.values()), graph6
    # the ends of a path of three edges are not at right angles
    assert any(m < 0 and any(adj[q] & adj[v] - {u} for q in adj[u] - {v})
               for (kind, u, v), m in power.items()), graph6


def check_embedding(graph6, rays, eps):
    """ Joined vertices need orthogonal rays, and no two rays may coincide. """
    n = ord(graph6[0]) - 63
    bits = [(ord(c) - 63) >> (5 - i) & 1 for c in graph6[1:] for i in range(6)]
    pairs = [(x, y) for y in range(n) for x in range(y)]
    assert len(rays) == n
    for (x, y), joined in zip(pairs, bits):
        (a, b, c), (d, e, f) = rays[x], rays[y]
        assert not joined or abs(a*d + b*e + c*f) <= eps, graph6
        assert max(abs(b*f - c*e), abs(c*d - a*f), abs(a*e - b*d)) > 2 * eps, \
            graph6


def write_page(out_path, front_matter):
    """ Writes a Hugo content page with JSON front matter and an empty body. """
    with open(out_path, 'w') as f:
        json.dump(front_matter, f)
        f.write('\n')


def unembeddable_subgraph(result):
    """ [graph6, hex-safe-name, monomorphism] or None. """
    if 'subgraph' not in result:
        return None
    subgraph = result['subgraph']
    safe_name = binascii.hexlify(subgraph.encode('ascii')).decode('ascii')
    return [subgraph, safe_name, result['mono']]


def generate_section(section, source_subdir, max_vertices, extra):
    src = os.path.join(GRAPHS, source_subdir)
    content_dir = os.path.join(SITE, 'content', section)
    os.makedirs(content_dir, exist_ok=True)

    fns = sorted(fn for fn in os.listdir(src) if fn.endswith('.json'))
    fns = [fn for fn in fns if n_vertices_of(fn.split('.')[0]) <= max_vertices]
    for fn in fns:
        with open(os.path.join(src, fn)) as f:
            result = json.load(f)
        safe_name = fn.split('.')[0]
        graph6 = binascii.unhexlify(safe_name)

        front_matter = {
            'title': graph6.decode('ascii'),
            'safe_name': safe_name,
            'n_vertices': n_vertices_of(safe_name),
            'unembeddableSubgraph': unembeddable_subgraph(result),
        }
        extra(result, front_matter)
        if safe_name in CITED:
            front_matter['cited'] = True
        write_page(os.path.join(content_dir, safe_name + '.md'), front_matter)


def candidate_extra(result, front_matter):
    pass


def small_graph_extra(result, front_matter):
    if 'embeddable' in result:
        front_matter['embeddable'] = result['embeddable']
    front_matter['minimally_unembeddable'] = \
        result.get('reason') == 'quantifier-elimination'
    fixed = EMBEDDINGS.get(front_matter['safe_name'], {})
    proved = True
    if front_matter['title'] in ROUNDED:
        digits, proved, rays = ROUNDED[front_matter['title']]
        check_embedding(front_matter['title'], rays, 4 * 10**digits)
        front_matter['embedding'] = rays
        front_matter['decimals'] = digits
    elif 'embedding' in result:
        front_matter['embedding'] = fixed.get('embedding',
                                              result['embedding'])
        check_embedding(front_matter['title'], front_matter['embedding'], 0)
    assert ('embedding' in front_matter) == (result['embeddable'] is True)
    title = front_matter['title']
    if title in REASONS['sines']:
        check_sines(title, REASONS['sines'][title])
        front_matter['why'] = REASONS['sines'][title]
    elif title in REASONS['signs']:
        front_matter['why'] = 'signs'
    assert 'why' not in front_matter or result['embeddable'] is False
    # With coordinates there is nothing left for Reduce to decide.
    if 'reduce-script' in result and not (
            'embedding' in front_matter and proved):
        front_matter['script'] = pack_script(result['reduce-script'])
        if front_matter['safe_name'] in CITED:
            front_matter['reduce_script'] = result['reduce-script']


def copy_static_assets():
    """ Copy the derived static assets (the KS-31 figure lives in ../graphs).

    The stylesheets under ../site/static/css are plain committed assets and are
    not managed here.
    """
    misc_dir = os.path.join(SITE, 'static', 'misc')
    os.makedirs(misc_dir, exist_ok=True)
    shutil.copyfile(os.path.join(GRAPHS, 'ks31.svg'),
                    os.path.join(misc_dir, 'ks31.svg'))


def main():
    print('static assets')
    copy_static_assets()
    # smallGraphs: all squarefree min-degree-3 graphs up to and including 14
    # vertices.  candidates: the start of the ordered list, up to 20 vertices.
    print('smallGraphs')
    generate_section('smallGraphs', 'class', 14, small_graph_extra)
    print('candidates')
    generate_section('candidates', 'candidates', 20, candidate_extra)


if __name__ == '__main__':
    main()
