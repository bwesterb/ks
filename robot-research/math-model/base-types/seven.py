"""Finite check for 056e, using the order code of 047d in a temporary directory.
Requires a C++20 compiler with libstdc++.
"""
from collections import Counter
import os
from pathlib import Path
import subprocess
import tempfile

from six import INTERIOR, incidences, replace_once

HERE = Path(__file__).resolve().parent


def compile_check(work):
    # At most 34 signed variables per coordinate, now using a 64-bit mask.
    order = (INTERIOR/'log_order.hpp').read_text()
    order = replace_once(order, 'static_assert(Limit<=14);', 'static_assert(Limit<=17);')
    order = replace_once(order, '0x55555555', '0x5555555555555555ULL')
    order = replace_once(order, '0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL')
    (work/'log_order.hpp').write_text(order)

    # At most 136 pairs per relation. Use one bitset per relation, keeping
    # the same indexing and lexicographic branch order as 047d.
    rel = (INTERIOR/'relations.cpp').read_text()
    a = rel.index('#if KS_INTERIORS > 11\nusing Word')
    b = rel.index('static_assert(Limit*', a)
    rel = rel[:a] + '''constexpr int Bits = 136;
using Word = bitset<Bits>;
''' + rel[b:]
    for old, new in [
        ('#include <array>', '#include <array>\n#include <bitset>'),
        ('2<=Limit && Limit<=16', '2<=Limit && Limit<=17'),
        ('using Mask = unsigned;', 'using Mask = std::uint64_t;'),
        ('return 1u<<i;', 'return Mask(1)<<i;'),
        ('return !(w[0]|w[1]|w[2]|w[3]);', 'return (w[0]|w[1]|w[2]|w[3]).none();'),
        ('popcount(w[0])+popcount(w[1])+popcount(w[2])+popcount(w[3])',
         'w[0].count()+w[1].count()+w[2].count()+w[3].count()'),
        ('(w[e/Bits]>>(e%Bits))&1', 'w[e/Bits].test(e%Bits)'),
        ('w[e/Bits]|=Word(1)<<(e%Bits);', 'w[e/Bits].set(e%Bits);'),
        ('w[e/Bits]&=~(Word(1)<<(e%Bits));', 'w[e/Bits].reset(e%Bits);'),
        ('if(w[i]&~other.w[i])', 'if((w[i]&~other.w[i]).any())'),
        ('if(w[i]){', 'if(w[i].any()){'),
        ('int k=countr_zero(w[i]);', 'int k=w[i]._Find_first();'),
        ('w[i]&=w[i]-1;', 'w[i].reset(k);'),
        ('<<decimal(v)', '<<v'),
    ]:
        rel = replace_once(rel, old, new)

    # Preassigned octants. Insert the plane budget after each choice.
    rel = replace_once(rel, 'if(p.read(s))p.assign(0,-1);', '''assert(p.read(s));
        string colours;
        cin>>colours;
        assert(colours.size()==n);
        for(int i=0;i<n;++i)p.colour[i]=colours[i]-'0';
        assert(p.label());
        p.solve();''')
    rel = replace_once(rel, 'if(!first())return;', '')
    rel = replace_once(rel, 'if(automorphisms.size()==4096 && !unique())return;', '')
    rel = replace_once(rel, 'void search(const Pattern& p, State state){',
                       '#include "budget.hpp"\nvoid search(const Pattern& p, State state){')
    rel = replace_once(rel, 'search(*this,root);', 'budget_init(*this);search(*this,root);')
    rel = replace_once(rel, 'if(child.select(p,e))search(p,child);',
                       'if(child.select(p,e) && budget(p,child))search(p,child);')
    # A geometric triple may be unlisted. Its third ray may be in a plane,
    # even with the two interior endpoints already adjacent. We also allow
    # triangles made entirely of extra interior edges.
    rel = replace_once(rel, 'if(adjacent[x]&bit(y))return false;',
                       'if((adjacent[x]&bit(y)) && (!i || i!=d))return false;')
    rel = replace_once(rel,
                       'if(!d || (adjacent[x]&adjacent[y]) || (same[d][x]&bit(y)))return false;',
                       'if(!d || (adjacent[x]&adjacent[y]&(p.adjacent[x]|p.adjacent[y])))return false;')
    (work/'relations.cpp').write_text(rel)
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20', '-march=native',
                    '-DKS_INTERIORS=17', '-DKS_SIGNED_ORDERS', '-DKS_PROGRESS', '-I', HERE,
                    work/'relations.cpp', '-o', work/'relations'], check=True)


def data():
    # Begin with the first 3 or 4 of 012,013,023,123. Append these words.
    expected = {
        ('23', '13', '12'): (5, 1, 0, 0),
        ('01', '01'): (43, 6, 1, 0),
        ('01', '23'): (36, 4, 1, 0),
        ('01', '02'): (132, 14, 1, 0),
        ('012', '01'): (576, 109, 12, 1),
        ('012', '03'): (549, 109, 13, 1),
        ('012', '012'): (388, 125, 27, 4),
        ('012', '013'): (773, 243, 50, 6),
    }
    for extras, counts in expected.items():
        words = ['012', '013', '023', '123'][:6-len(extras)] + list(extras)
        forms = sorted(incidences(words, minimum=14, maximum=17))
        sizes = Counter(len(c) for _, c in forms)
        assert len(forms) == sum(counts)
        assert tuple(sizes[m] for m in range(14, 18)) == counts
        print('Extra', *extras, 'forms', len(forms), 'by order', counts, flush=True)
        for g, c in forms:
            yield f'{g} {c}\n'


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    records = ''.join(data()).encode('ascii')
    with tempfile.TemporaryDirectory() as t:
        work = Path(t)
        compile_check(work)
        assert not subprocess.check_output([work/'relations'], input=records)
    print('All checks passed')


if __name__ == '__main__':
    main()
