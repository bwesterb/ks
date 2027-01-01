"""Path and cycle checks on twelve geometric bases with no ordinary extra pair."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

import chains
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'eight-off'))
import residual

def sources(work, five=False):
    """Use five=True for the two path lists with a matching of size five."""
    work.mkdir(parents=True,exist_ok=True)
    for p in (33,41,49):
        with (work/f'w{p}').open('w') as f:
            chains.words(p,f)
    chains.build(work)
    condition='order==30' if five else 'order>=26 && order<=28'
    s=(work/'chains.cpp').read_text()
    def rep(a,b):
        nonlocal s
        assert s.count(a)==1,a
        s=s.replace(a,b)
    rep('order==29',condition)
    rep('string target;', '#include <map>\nstring target,component;map<string,long long> totals;')
    rep('return key==target;', 'component=key;return target=="*" || key==target;')
    rep('        ++lines;', '''        if(m<15)return;
        for(int i=0;i<9;i++)if(label[i]&&label[i]<=2&&paired[i])return;
        ++totals[component];++lines;''')
    rep('    cerr<<"total "', '    for(auto [k,t]:totals)cerr<<k<<" "<<t<<endl;\n    cerr<<"total "')
    rep('''        int dist[2]''','''        if(order<28)for(int i=0;i<12;i++)
            for(unsigned q=graph[i];q;q&=q-1)
                if(popcount(graph[i])+popcount(graph[countr_zero(q)]) < 30-order)return false;
        int dist[2]''')
    rep('        ++totals[component];', '''        int r[30]{},d[30]{},k0[30]{};
        unsigned basis[30]{};
        for(auto& B:b)for(int i=0;i<3;i++){
            int v=B[i];++r[v];
            basis[v]|=(1u<<B[(i+1)%3])|(1u<<B[(i+2)%3]);
        }
        for(int i=0;i<order;i++){
            int z=0;
            for(unsigned q=basis[i];q;q&=q-1)z+=r[countr_zero(q)]==2;
            int need=(r[i]==1||z<=1);
            if(r[i]==2&&!z)need=2;
            int a=popcount(g[i])-2*r[i];
            if(i>=x && a<need)return;
            d[i]=2*r[i]+max(need,a);
            if(d[i]>order-20-(r[i]==2))return;
            k0[i]=z+max(0,need-a);
            for(unsigned q=g[i]&~basis[i];q;q&=q-1)k0[i]+=r[countr_zero(q)];
            if(k0[i]+r[i]>6)return;
        }
        for(auto& B:b)if(d[B[0]]+d[B[1]]+d[B[2]]>order-12)return;
        ++totals[component];''')
    rep('++lines;', '++lines; if(target=="list")return;')
    rep('target=="*" ||','target=="*" || target=="list" ||')
    rep('<<(wings?14:13)', '<<8')
    (work/'filter.cpp').write_text(s)
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-march=native','-std=c++20',
                    work/'filter.cpp','-o',work/'filter'],check=True)
    s=residual.source(True)
    rep('if(a>cap[x]||b>cap[y]||a+b>NT-4)return false;',
        'if(r[x]==2&&r[y]==2)return false;\n        if(a>cap[x]||b>cap[y]||a+b>NT-4)return false;')
    if five:
        rep('struct Choice {','''struct MatchBlock {
    int y;
    RaySet centres;
};
vector<MatchBlock> outside;
void prepare_five(){
    RaySet ord=0;
    for(int i=0;i<N;i++)if(r[i]==2)ord|=rbit(i);
    outside.clear();
    for(RaySet a=ord;a;a=(a-1)&ord)if(popcount(a)==5){
        RaySet hit=0;
        for(RaySet v=a;v;v&=v-1)hit|=homes[countr_zero(v)];
        if(popcount(hit)!=10)continue;
        RaySet need=0;
        for(int i=0;i<12;i++)if(!(hit&rbit(i)))need|=bases[i];
        for(RaySet v=need;v;v&=v-1)outside.push_back({countr_zero(v),a});
    }
}
struct Choice {''')
        rep('        search(rbit(NT)-1,0,0,0,0);','''        int block=-1;
        RaySet set=0;
        for(auto [y,a]:outside){
            if(blocked[y]&a)continue;
            int k=popcount(possible[y]&a);
            if(!k)return false;
            if(k<least){least=k;block=y;set=possible[y]&a;}
        }
        if(least>1)search(rbit(NT)-1,0,0,0,0);''')
        rep('        }else if(a>=0){','''        }else if(block>=0){
            for(RaySet r=set;r;r&=r-1)row.add(idx[block][countr_zero(r)]);
        }else if(a>=0){''')
        rep('        solve(root,0);','        prepare_five();\n        solve(root,0);')
        rep('records%250000','records%2000')
    residual.run.seven.source=lambda:s
    residual.run.seven.build(work,12)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work',type=Path)
    parser.add_argument('--five',action='store_true')
    args=parser.parse_args()
    sources(args.work.resolve(),args.five)
