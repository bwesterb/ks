""" Generates the graph pages and SVGs for the Hugo site under ../site.

Python 3, standard library only, plus the graphviz `fdp` binary on $PATH.

For each graph in ../graphs/class (small graphs) and ../graphs/candidates it
renders an SVG (via fdp) into ../site/static/<section>/ and writes a content
page with JSON front matter into ../site/content/<section>/.  Hugo natively
reads a leading {...} object as front matter, which keeps this script free of
any YAML dependency and handles the multi-line reduce scripts cleanly.
"""

import os
import json
import shutil
import binascii
import subprocess

BASE = os.path.dirname(os.path.abspath(__file__))
GRAPHS = os.path.join(BASE, '..', 'graphs')
SITE = os.path.join(BASE, '..', 'site')


def load_graph6(data):
    """ Loads a graph from its graph6 encoding (as bytes). """
    n = data[0] - 63
    if not 0 <= data[0] - 63 <= 62:
        raise NotImplementedError
    bitmap = []
    for i in range(1, len(data)):
        for j in range(6):
            bitmap.append((data[i] - 63) >> (5 - j) & 1 == 1)
    x, y = 0, 1
    g = {v: set() for v in range(n)}
    for value in bitmap:
        if value:
            g[x].add(y)
            g[y].add(x)
        x += 1
        if x == y:
            x = 0
            y += 1
            if y == n:
                break
    return g


def n_vertices_of(safe_name):
    """ Vertex count straight from the (hex-encoded graph6) filename. """
    return binascii.unhexlify(safe_name)[0] - 63


def render_svg(graph, out_path):
    """ Renders an undirected graph to an SVG with fdp. """
    lines = ['graph G {', '  splines=true;']
    for v in graph:
        lines.append('  %s;' % v)
    for v in graph:
        for w in graph[v]:
            if v < w:
                lines.append('  %s -- %s;' % (v, w))
    lines.append('}')
    dot = '\n'.join(lines).encode('ascii')
    subprocess.run(['fdp', '-Tsvg', '-o', out_path], input=dot, check=True)


def write_page(out_path, front_matter):
    """ Writes a Hugo content page with JSON front matter and an empty body. """
    with open(out_path, 'w') as f:
        json.dump(front_matter, f, indent=2)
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
    svg_dir = os.path.join(SITE, 'static', section)
    os.makedirs(content_dir, exist_ok=True)
    os.makedirs(svg_dir, exist_ok=True)

    fns = sorted(fn for fn in os.listdir(src) if fn.endswith('.json'))
    fns = [fn for fn in fns if n_vertices_of(fn.split('.')[0]) <= max_vertices]
    for i, fn in enumerate(fns):
        if i % 50 == 0:
            print('  %s/%s' % (i, len(fns)))
        with open(os.path.join(src, fn)) as f:
            result = json.load(f)
        safe_name = fn.split('.')[0]
        graph6 = binascii.unhexlify(safe_name)
        graph = load_graph6(graph6)
        image = safe_name + '.svg'
        render_svg(graph, os.path.join(svg_dir, image))

        front_matter = {
            'title': graph6.decode('ascii'),
            'image': image,
            'safe_name': safe_name,
            'n_vertices': len(graph),
            'unembeddableSubgraph': unembeddable_subgraph(result),
        }
        extra(result, front_matter)
        write_page(os.path.join(content_dir, safe_name + '.md'), front_matter)


def candidate_extra(result, front_matter):
    pass


def small_graph_extra(result, front_matter):
    if 'embeddable' in result:
        front_matter['embeddable'] = result['embeddable']
    front_matter['minimally_unembeddable'] = \
        result.get('reason') == 'quantifier-elimination'
    if 'grid' in result:
        front_matter['gridEmbeddable'] = result['grid'] * 2 + 3
    if 'embedding' in result:
        front_matter['embedding'] = result['embedding']
    if 'reduce-script' in result:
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
