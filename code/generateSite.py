""" Generates the graph pages for the Hugo site under ../site.

Python 3, standard library only.

For each graph in ../graphs/class (small graphs) and ../graphs/candidates it
writes a content page with JSON front matter into ../site/content/<section>/.
A page holds only data: ../site/static/js/graph.js draws the graph in the
browser and writes out the reduce script, which is stored here in a compact
form (see pack_script).  The two pages that the paper cites are kept as plain
HTML, with the picture that graphviz made for them.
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
# coordinate is 0.  These replace them; 'approximate' ones are numerical.
with open(os.path.join(GRAPHS, 'class-embeddings.json')) as _f:
    EMBEDDINGS = json.load(_f)


def check_embedding(graph6, rays, eps):
    """ Joined vertices need orthogonal rays, and no two rays may coincide. """
    n = ord(graph6[0]) - 63
    bits = [(ord(c) - 63) >> (5 - i) & 1 for c in graph6[1:] for i in range(6)]
    pairs = [(x, y) for y in range(n) for x in range(y)]
    assert len(rays) == n
    for (x, y), joined in zip(pairs, bits):
        (a, b, c), (d, e, f) = rays[x], rays[y]
        assert not joined or abs(a*d + b*e + c*f) <= eps, graph6
        assert max(abs(b*f - c*e), abs(c*d - a*f), abs(a*e - b*d)) > 1e3 * eps, \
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
            front_matter['layout'] = 'cited'
        write_page(os.path.join(content_dir, safe_name + '.md'), front_matter)


def candidate_extra(result, front_matter):
    pass


def small_graph_extra(result, front_matter):
    if 'embeddable' in result:
        front_matter['embeddable'] = result['embeddable']
    front_matter['minimally_unembeddable'] = \
        result.get('reason') == 'quantifier-elimination'
    fixed = EMBEDDINGS.get(front_matter['safe_name'], {})
    if 'embedding' in result:
        embedding = fixed.get('embedding', result['embedding'])
        approximate = fixed.get('approximate', False)
        check_embedding(front_matter['title'], embedding,
                        1e-8 if approximate else 0)
        front_matter['embedding'] = embedding
        if approximate:
            front_matter['approximate'] = True
    if 'reduce-script' in result:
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
