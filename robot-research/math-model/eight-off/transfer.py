"""Direct transfer between an off-frame generator and the residual search."""

from pathlib import Path
import sys


def combine(g, s):
    """Use a function call in place of printing and parsing each record.

    For a frame with all three axes present, the last three vertices
    have labels 1, 2 and 3. Other plane labels are signed.
    """
    def sub(a, b):
        nonlocal s
        assert s.count(a) == 1, a
        s=s.replace(a,b)
    i=s.index('void read_input(){')
    j=s.index('    assert((kind==8',i)
    s=s[:i]+'''void feed(int order,int d,int m,int ax,const string& c,const int *sig,int B[][3]){
    N=order;kind=d;n=m;start_axes=ax;
'''+s[j:]
    sub('int v; cin>>v; assert(cin);','int v=x<start_axes?sig[x-n]:1+x-start_axes;')
    sub('            int x;\n            cin>>x;assert(cin&&x>=0&&x<N);','            int x=B[j][i];assert(x>=0&&x<N);')
    i=s.index('}\n\nint main(){')
    j=s.index('        records++;',i)
    s=s[:i]+s[j:]
    sub('        read_input();','')
    sub('!root.degrees())continue;', '!root.degrees())return;')
    sub('if(leaves)return 2;', 'if(leaves)exit(2);')
    i=s.index('    assert(cin.eof()&&cout.good());')
    tail=s[i:]
    s=s[:i]
    i=g.index('            if(!emitted)return;')
    j=g.index('\n        };',i)
    g=g[:i]+'''            feed(N,kind,m,AX,colours,norm,B);'''+g[j:]
    g=g[g.index('using Bits=uint64_t;'):]
    assert '<<total<<endl;\n}' in g
    g=g.replace('int main(', 'int generate(').replace('<<total<<endl;\n}', '<<total<<endl;\n    return 0;\n}')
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
    import ranked_nine as nr
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('Use assertions.  transfer.py directory')
    work = Path(sys.argv[1]).resolve()
    work.mkdir(parents=True, exist_ok=True)
    s = combine(nr.generator(False), nr.solver(False))
    nr.residual.run.seven.source = lambda: s
    nr.residual.run.seven.build(work, 14)
