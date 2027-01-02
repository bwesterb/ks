"""Replay 095b,c,d,g,h with Python 3 and a C++20 compiler supporting uint128."""
import argparse
from collections import Counter
from itertools import islice
import lzma
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
OLD = HERE.parent/'interior'
sys.path.insert(0, str(OLD))
from verify12 import plane_graph

# No isolated vertices, then after intersection of permitted root subtrees.
SIZES = {0: (78, 78), 1: (524, 524), 2: (3876, 3876),
         3: (17815, 17815), 4: (71319, 71319), 5: (223044, 223044),
         9: (3854756, 3833525), 10: (5017706, 4925123),
         11: (5225605, 4972158), 12: (4123004, 3672156),
         13: (2239398, 1746533), 14: (630634, 355835)}


def replace(s, before, after):
    assert s.count(before) == 1, before
    return s.replace(before, after)


def sources(work):
    # Reuse the full 047f search. The 30 signed variables fit its 32-bit mask.
    h = (OLD/'log_order.hpp').read_text()
    (work/'log_order.hpp').write_text(replace(h, 'Limit<=14', 'Limit<=15'))
    s = (OLD/'relations.cpp').read_text()
    s = replace(s, 'struct Pattern {',
                '#include <root_test.hpp>\nstruct Pattern {\n    Bend h;')
    s = replace(s, '        return true;\n    }\n\n    // Reject if',
                '        return h.test(adjacent,forest);\n    }\n'
                '#include <forced_directions.inc>\n\n    // Reject if')
    s = replace(s, '    State root;',
                '    if(!prescribe()||!acyclic())return;\n    State root;')
    s = replace(s, '        logs.fill();', '''        logs.fill();
        for(int x=0;x<n;x++)if(p.lead[x]){
            int j=cyclic(p.lead[x]),k=cyclic(j);
            logs.row[j].lt(2*x,2*x+1);
            logs.row[k].lt(2*x+1,2*x);
        }''')
    s = replace(s, '    while(cin>>s){', '''    long long pass=0;
    while(cin>>s){''')
    s = replace(s, '        if(p.read(s))p.assign(0,-1);',
                '''        assert(s.size()==19 && s[0]==63+15);
        if(p.read(s)){
            pass++;
#ifdef KS_ONLY_ROOTS
            cout<<s<<'\\n';
#else
            p.assign(0,-1);
#endif
        }''')
    s = replace(s, '    assert(cin.eof()&&cout.good());',
                '''    cout.flush();assert(cin.eof()&&cout.good());
    cerr<<"after roots "<<pass<<endl;''')
    (work/'side_order.cpp').write_text(s)
    s = (OLD/'logs13.cpp').read_text()
    for before, after in [('constexpr int n = 13,', 'constexpr int n = 15,'),
                          ('s.size()<=24', 's.size()<=32'),
                          ('value>>78', 'value>>105'),
                          ('name.size()==14', 'name.size()==19')]:
        s = replace(s, before, after)
    (work/'logs15.cpp').write_text(s)


def compile_all(work):
    sources(work)
    for name, src in [('graphs', HERE/'side_graphs.cpp'),
                      ('order', work/'side_order.cpp'),
                      ('roots', work/'side_order.cpp'),
                      ('logs', work/'logs15.cpp'), ('planes', OLD/'planes.cpp')]:
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++20',
                        '-DKS_INTERIORS=15', '-DKS_SIGNED_ORDERS',
                        *(['-DKS_ONLY_ROOTS'] if name == 'roots' else []),
                        '-I', HERE, src, '-o', work/name], check=True)


def stream(work, raw):
    """Pipe the large intermediate stream directly into the log test."""
    accepted = []
    count = 0
    with raw.open('rb') as source, (work/'counts').open('wb') as report:
        with subprocess.Popen([work/'order'],stdin=source,stdout=subprocess.PIPE,
                              stderr=report) as order:
            with subprocess.Popen([work/'logs'],stdin=order.stdout,
                                  stdout=subprocess.PIPE) as logs:
                order.stdout.close()
                while batch := list(islice(logs.stdout,4000)):
                    lines = [s.decode('ascii').rstrip('\n') for s in batch]
                    inputs = ''.join(plane_graph(s) for s in lines).encode('ascii')
                    kept = subprocess.check_output([work/'planes'],input=inputs).split()
                    accepted.extend(lines[int(i)] for i in kept)
                    count += len(lines)
                assert logs.wait() == 0
            assert order.wait() == 0
    return (work/'counts').read_text(),count,accepted


def check_three(accepted):
    sys.path.insert(0, str(HERE.parent/'base-types'))
    import essential
    assert len(accepted) == 2
    for line in accepted:
        name, labels, *masks = line.split()
        assert sum((ord(c)-63).bit_count() for c in name[1:]) == 12
        # Put the common octant of the three interior bases at zero.
        assert labels == '010212013023123'
        new = ''.join(str(int(c)^3) for c in labels)
        assert essential.identify(' '.join([name, new, *masks]))


def check_nine(accepted):
    # 095e and 095f already store the entire zero- and one-triple outputs.
    expected = []
    for file, edges, count in [(OLD/'no_triple.xz', 9, 152),
                               (HERE/'one_interior.xz', 12, 877)]:
        with lzma.open(file, 'rt', encoding='ascii') as f:
            rows = [s.rstrip('\n') for s in f
                    if sum((ord(c)-63).bit_count() for c in s[1:19]) == edges]
        assert len(rows) == count
        expected.extend(rows)
    assert Counter(expected) == Counter(accepted)


def classify(work, sides):
    raw = work/'graphs.g6'
    with raw.open('wb') as out:
        subprocess.run([work/'graphs', str(sides)], stdout=out, check=True)
    total, after = SIZES[sides]
    assert raw.stat().st_size == 20*total
    if sides <= 5 or sides in (9, 10):
        data,count,accepted = stream(work,raw)
        print(data,flush=True)
        assert f'after roots {after}\n' in data
        print(sides,total,after,count,len(accepted),flush=True)
        if sides <= 5:
            assert count == (0, 0, 34, 2257, 6514, 33190)[sides]
            if sides == 3:
                check_three(accepted)
            else:
                assert not accepted
        elif sides == 9:
            assert count == 1538052
            check_nine(accepted)
        else:
            import ten_sides
            assert count == 906741
            ten_sides.verify(accepted)
        return
    with raw.open('rb') as f, (work/'rows').open('wb') as out:
        data = subprocess.run([work/'order'], stdin=f, stdout=out,
                              stderr=subprocess.PIPE, check=True).stderr
    print(sides, data.decode('ascii'), flush=True)
    assert f'after roots {after}\n'.encode() in data
    with (work/'rows').open('rb') as f:
        rows = subprocess.check_output([work/'logs'], stdin=f).decode('ascii').splitlines()
    data = ''.join(plane_graph(s) for s in rows).encode('ascii')
    passed = subprocess.check_output([work/'planes'], input=data).split()
    print('sides', sides, 'input', total, 'after roots', after,
          'after logs', len(rows), 'after intervals', len(passed), flush=True)
    if sides == 11:
        import eleven_sides
        assert len(rows) == 251326 and len(passed) == 1265
        eleven_sides.verify([rows[int(i)] for i in passed])
    else:
        assert not passed


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sides', type=int, nargs='+', choices=SIZES, default=[14, 13, 12])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        compile_all(work)
        for f in args.sides:
            classify(work, f)


if __name__ == '__main__':
    main()
