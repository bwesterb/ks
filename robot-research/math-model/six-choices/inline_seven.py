"""097l. Optional direct transfer from the frame generator to the solver."""
from pathlib import Path
import subprocess as sp
import os
import sys
import seven

def make():
    s = seven.solver(True)
    g = seven.generator()
    def sub(a,b):
        nonlocal s
        assert s.count(a)==1,a
        s=s.replace(a,b)
    a=s.index('void read_input(){')
    b=s.index('    assert(n<start_axes',a)
    s=s[:a]+'''void deliver(int order,int d,int m,int ax,const int *word,const int *sig,int B[][3]){
    N=order;kind=d;n=m;start_axes=ax;
'''+s[b:]
    sub("colour[x]=c[x]-'0';","colour[x]=word[x];")
    sub('int v; cin>>v; assert(cin);','int v=x<start_axes?sig[x]:1+x-start_axes;')
    sub('            int x;\n            cin>>x;assert(cin&&x>=0&&x<N);','            int x=B[j][i];assert(x>=0&&x<N);')
    a=s.index('}\n\nint main(){')
    b=s.index('        records++;',a)
    s=s[:a]+s[b:]
    sub('        read_input();','')
    sub('!root.degrees())continue;', '!root.degrees())return;')
    sub('if(leaves)return 2;', 'if(leaves)exit(2);')
    a=s.index('    assert(cin.eof()&&cout.good());')
    tail=s[a:]
    s=s[:a]
    a=g.index('        if(!stream)return;')
    b=g.index('\n    }\n};',a)
    g=g[:a]+'''        deliver(N,Dc,n,ax,colour,sig,B);'''+g[b:]
    g=g[g.index('using M=unsigned;'):]
    g=g.replace('int main(', 'int generate(').replace('    cerr<<endl;\n}', '    cerr<<endl;\n    return 0;\n}')
    s+='''
namespace Frames{
'''+g+'''
}
int main(int argc,char** argv){
    bounds();
    Frames::generate(argc,argv);
'''+tail
    return s

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use assertions')
    work = Path(sys.argv[1]).resolve()
    assert (work/'log_order.hpp').exists(), 'Run seven.py build first'
    (work/'unite.cpp').write_text(make())
    sp.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-march=native', '-O3',
            '-DNLO=29', '-DNHI=29', '-DNT=13', '-I', seven.MODEL, '-I', work,
            work/'unite.cpp', '-o', work/'unite'], check=True)
