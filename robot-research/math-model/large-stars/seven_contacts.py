"""057zj. Parameterise the frame search of 056v for twelve to fourteen bases."""
from pathlib import Path
import os
import subprocess


def source():
    model = Path(__file__).resolve().parent.parent
    s = (model/'base-types/double_pole.cpp').read_text()
    s = s.replace('#include <log_order.hpp>',
                  '#include <log_order.hpp>\n#include <squared_intervals.hpp>')
    # NT bases, at least six untouched at each present or absent axis.
    s = s.replace('array<RaySet,12>', 'array<RaySet,NT>')
    s = s.replace('context[12]', 'context[NT]').replace('j<12', 'j<NT')
    s = s.replace('C.missing=11', 'C.missing=NT-1')
    s = s.replace('rbit(12)-1', 'rbit(NT)-1')
    s = s.replace('a+b>8', 'a+b>NT-4').replace('a+1+b<=8', 'a+1+b<=NT-4')
    s = s.replace('cap[z],8-a', 'cap[z],NT-4-a')
    s = s.replace('1<=kind&&kind<=4', 'kind==8').replace('29<=N', '26<=N')
    s = s.replace('r[x]<=3', 'r[x]<=NT-9')
    s = s.replace('if(r[x]==3)high', 'if(r[x]==NT-9)high')
    s = s.replace('popcount(high)==2 && r[axis[1]]==3 && r[n]==3',
                  'axis[1]>=0 && axis[2]>=0 && (axis[3]>=0 || NT<=13)')
    s = s.replace('if(u[i]<(axis[i]<0 ? 4 : 5))', 'if(u[i]<6)')
    s = s.replace('if(most[i] && u[i]<=5)return false;', '')
    # The bound for exactly two threefold rays in 056v used four
    # specialised initial cases. None of their extra limits apply here.
    s = s.replace('need[x]=(r[x]==1 || (r[x]==2 && z<=1));',
                  'need[x]=(r[x]==1 || z<=1);')
    s = s.replace('if(r[x]==3)need[x]=max(0,2-z);', '')
    s = s.replace('cap[x]=7-r[x];', 'cap[x]=NT-6-r[x];')
    s = s.replace('if(kind<=2 && r[x]==3)cap[x]=2;', '')
    i = s.index('        // In case C')
    j = s.index('        logs.fill();', i)
    s = s[:i]+'''        int triangles=0;
        for(int x=0;x<N;x++)for(int y=0;y<x;y++){
            int t=popcount(adj[x]&adj[y]);
            if(t>1)return false;
            if(adj[x]&rbit(y))triangles+=t;
        }
        if(triangles!=3*NT)return false;
''' + s[j:]
    # Interiors can occur four times. Include the fourth occurrence
    # in the weight at each horizontal projection group.
    s = s.replace('more[4], most[4]', 'more[4], most[4], four[4]')
    s = s.replace('popcount(b&most[i]);', 'popcount(b&most[i])+popcount(b&four[i]);')
    s = s.replace('more[i]=most[i]=0;', 'more[i]=most[i]=four[i]=0;')
    s = s.replace('            most[i]|=v&more[i];',
                  '            four[i]|=v&most[i];\n            most[i]|=v&more[i];')
    # Stable counting sort of clauses by size.
    i = s.index('    stable_sort(rows.')
    j = s.index('    // A row containing', i)
    s = s[:i]+'''    static vector<Row> tmp;
    tmp.resize(rows.size());
    int off[MAXE+2]={};
    for(auto& row:rows)off[row.size()+1]++;
    for(int i=1;i<=MAXE+1;i++)off[i]+=off[i-1];
    for(auto& row:rows)tmp[off[row.size()]++]=row;
    rows.swap(tmp);
''' + s[j:]
    s = s.replace('    bounds();', '    ios::sync_with_stdio(false);cin.tie(nullptr);\n    bounds();')
    s = s.replace('        leaves++;', '''        terminals++;
        cosine::Test ct;
        if(ct.refuted(N,h.adj,32))return;
        leaves++;''')
    s = s.replace('long long records=0', 'long long terminals=0,records=0')
    s = s.replace('<<n_rows<<" leaves "', '<<n_rows<<" intervals "<<terminals<<" leaves "')
    assert all(x in s for x in ('array<RaySet,NT>', 'context[NT]', 'u[i]<6', 'four[i]|=',
                                'r[x]<=NT-9', 'axis[2]>=0', 'cap[x]=NT-6-r[x]',
                                'a+b>NT-4', 'a+1+b<=NT-4', 'cap[z],NT-4-a'))
    return s


def build(work, T):
    model = Path(__file__).resolve().parent.parent
    h = (model/'interior/log_order.hpp').read_text()
    for before, after in [('Limit<=14', 'Limit<=22'),
                          ('0x55555555', '0x5555555555555555ULL'),
                          ('0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL'),
                          ('MaxEdges=45', 'MaxEdges=80')]:
        assert h.count(before) == 1
        h = h.replace(before, after)
    (work/'log_order.hpp').write_text(h)
    (work/'run.cpp').write_text(source())
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-march=native',
                    '-I', work, '-I', model, f'-DNT={T}', work/'run.cpp', '-o', work/f'run{T}'],
                   check=True)
