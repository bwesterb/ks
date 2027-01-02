"""097l. Build the frame searches for five ordinary and two private choices."""
from pathlib import Path
import os
import subprocess
import sys

import many
import many_build

HERE = Path(__file__).resolve().parent
MODEL = HERE.parent


def generate(key):
    q, h = map(int, key)
    assert 0 <= q <= 2 and 0 <= h <= 4
    count = 0
    for K, D, acts in many.options(13, h, 1, 2, vacancy=q):
        # 12 sets the multiplicity cap to two.
        for U, group in many.links(12, K, D, acts):
            if any(i < len(K) for i in U):
                continue
            if len(U)-len(set(U)) > 5-q or len(set(U))+q+len(K) > 11:
                continue
            r = many.rows(K, D, U)
            images = list(many.transformations(r, group))
            assert images[0] == (tuple(range(4)), tuple(range(len(r))))
            print(len(r), len(K), *(x for item in K for x in item), *(f[0] for f in D))
            for i, a, z, w in r:
                print(i, a, z, ''.join(str(u) for u in w))
            print(len(images))
            for g, v in images:
                print(*g, *v)
            count += 1
    print(key, 'forms', count, file=sys.stderr)


def generator():
    s = (HERE/'many_frames.cpp').read_text()

    def rep(a, b):
        nonlocal s
        assert s.count(a) == 1, a
        s = s.replace(a, b)

    # With no selected interior the first unassigned slot can receive
    # index zero. Reserve -1 as the sentinel.
    rep('int m=Dc,extra=n+Bc;', '''for(auto& x:loc)for(auto& y:x)y=-1;
        int m=Dc,extra=n+Bc;''')
    rep('if(!x){x=m++;','if(x<0){x=m++;')
    rep('b[5]{},old[5]{},lab[6]', 'b[7]{},old[7]{},lab[7]')
    rep('oldrow[5]','oldrow[7]')
    rep('col[3]','col[4]')
    rep('Dc=6-Bc','Dc=7-Bc')
    rep('1<=Dc&&Dc<=3','0<=Dc&&Dc<=4')
    rep('link[L+6]', 'link[L+7]')
    rep('c<6;c++','c<7;c++')
    rep('wt(v)<=T-10','wt(v)==2')
    rep('if((adj[x]&bit(y))','if(wt(adj[x])>=2||wt(adj[y])>=2||(adj[x]&bit(y))')
    rep('if(!z&&r[i]==T-10)','if(!z&&r[i]==2)')
    rep('M words[L]{},adj[T]{};', 'M words[L]{},adj[T]{}; int paired[7]{};')
    rep('        N0=n0+Bc+3+q+free;', '''        for(int i=0;i<R;i++)paired[group[i]]++;
        for(int i=0;i<Bc;i++)paired[i]+=old[i];
        N0=n0+Bc+3+q+free;''')
    rep('bool stream;', '''bool stream;
int wanted=-1;
long long dd[3][3];''')
    rep('        raw++;','''        raw++;
        int singles[3],gaps=0;
        for(int i=0;i<T;i++)if(wt(adj[i])>2)return;
        for(int i=0;i<R;i++)if(paired[group[i]]==1)singles[gaps++]=i;
        assert(gaps==2);
        singles[2]=L;
        int a=wt(adj[singles[0]]),v=wt(adj[singles[1]]);
        if(v<a)swap(a,v);
        if(wanted>=0&&10*a+v!=wanted)return;
        // The odd components with one vacancy each must be distinct.
        M used=0;
        for(int x:singles){
            if(used&bit(x))return;
            M next=bit(x);
            while(next){
                int y=low(next);used|=bit(y);next=(next&(next-1))|(adj[y]&~used);
            }
        }
        // Three path components. Two additional cycles cost at least ten bases.
        // Count explicitly.
        int isolated=0,cycles=0;
        M remain=bit(T)-1;
        while(remain){
            M next=remain&-remain;
            int k=0;
            while(next){
                int x=low(next);remain^=bit(x);
                k+=wt(adj[x])!=2;
                isolated+=adj[x]==0;
                next=((next&(next-1))|adj[x])&remain;
            }
            cycles+=k==0;
        }
        if(isolated>2||cycles>1)return;
        dd[a][v]++;''')
    rep('    stream=argc>1;', '''    stream=argc>1;
    if(argc>2)wanted=atoi(argv[2]);''')
    rep('    cerr<<"forms "', '''    for(int i=0;i<=2;i++)for(int j=i;j<=2;j++)cerr<<i<<j<<" "<<dd[i][j]<<" ";
    cerr<<endl;
    cerr<<"forms "''')
    return s

def solver(moves):
    s = many_build.solver(13)

    def sub(a, b):
        nonlocal s
        assert s.count(a) == 1, a
        s = s.replace(a, b)

    sub('y<n+6-kind', 'y<n+7-kind')
    sub('1<=kind&&kind<=3', '0<=kind&&kind<=4')
    sub('!z && r[x]==NT-10', '!z && r[x]==2')
    sub('        int a=after(x,y),b=after(y,x);', '''        if(r[x]==2&&r[y]==2){
            if(k0[x]+k0[y]>3)return false;
        }
        int a=after(x,y),b=after(y,x);''')
    if not moves:
        return s

    sub('if(k0[x]+k0[y]>3)return false;', 'return false;')
    prefix, body = (HERE/'vacancies.inc').read_text().split('// Begin state methods\n')
    sub('struct State{', prefix+'\nstruct State{\n'+body+'\n')
    sub('        if(!bridge())return false;',
        '        if(!prep7()||!check7()){exits7++;return false;}\n        if(!bridge())return false;')
    sub('if(adj[x]&rbit(y))continue;\n            if(x<kind',
        'if((adj[x]|forbid7[x]|(forbid7[y]&rbit(x)?rbit(y):0))&rbit(y))continue;\n            if(x<kind')
    sub('return degrees()&&logs.ok();', 'return check7()&&degrees()&&logs.ok();')
    sub('    cerr<<"records "',
        '    cerr<<"turn-reject "<<exits7<<" hits "<<steps7<<endl;\n    cerr<<"records "')
    return s


def build(work):
    work.mkdir(parents=True, exist_ok=True)
    compiler = [os.environ.get('CXX', 'g++'), '-std=c++20', '-march=native', '-O3',
                '-DNT=13', '-I', work, '-I', MODEL]

    def compile_one(name, s, flags=()):
        cpp = work/(name+'.cpp')
        cpp.write_text(s)
        subprocess.run(compiler+list(flags)+[cpp, '-o', work/name], check=True)

    h = (MODEL/'interior/log_order.hpp').read_text()
    for a, b in [('Limit<=14', 'Limit<=24'), ('0x55555555', '0x5555555555555555ULL'),
                 ('0xaaaaaaaa', '0xaaaaaaaaaaaaaaaaULL'), ('MaxEdges=45', 'MaxEdges=80')]:
        assert h.count(a) == 1
        h = h.replace(a, b)
    (work/'log_order.hpp').write_text(h)
    compile_one('gen', generator(), ['-DNLO=29', '-DNHI=29'])
    compile_one('run', solver(False))
    compile_one('sl7', solver(True))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    if sys.argv[1] == 'build':
        build(Path(sys.argv[2]).resolve())
    else:
        generate(sys.argv[1])
