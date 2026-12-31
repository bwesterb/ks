"""Last three local tests for nine geometric bases on 22 covered rays."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import twenty_two

HERE = Path(__file__).resolve().parent
BASE = twenty_two.HERE
ROOT = BASE.parent


def speed(t):
    path=t/'ctx.cpp'
    code=path.read_text()
    i=code.index('        Set unique, options;')
    j=code.index('        if (options.none())',i)
    code=code[:i]+"""        Set options;
        size_t least=edge_limit+1;
        if(!limits(free,options,least) ||
           !lex_rows(free,chosen,options,least) ||
           !unmet(free,chosen,options,least,depth,last)) return;
"""+code[j:]
    for old,new in [
        ('        symmetries();','        symmetries(); index_rows();'),
        ('    void visit(Set free,Set chosen) {',
         (HERE/'watch.hpp').read_text()+
         '    void visit(Set free,Set chosen,int depth=0,int last=-1) {'),
        ('visit(rest,chosen|var[x][y]);','visit(rest,chosen|var[x][y],depth+1,e);')
    ]:
        assert code.count(old)==1
        code=code.replace(old,new)
    path.write_text(code)


def run(labels, k):
    assert (labels,k) in [(2,5),(3,5),(3,6)]
    print('labels', labels, 'pair contexts', k, flush=True)
    with tempfile.TemporaryDirectory() as work:
        t = Path(work)
        twenty_two.include_source(t,labels)
        speed(t)
        head = t/'nine_cost.hpp'
        text = head.read_text()
        for old,new in [
            ('    int cross_bound=36;',
             (HERE/'frame_cut.hpp').read_text()+'    int cross_bound=36;'),
            ('        bound_groups(shared);',
             '        bound_groups(shared); frame_initialise();'),
            ('        int upper=budget;',
             '        if(!frame_cut(free)) return false;\n        int upper=budget;'),
            ('        Mask low=0, need=0;',
             '        if(k==6 || labels==2) f=std::min(f,1);\n        Mask low=0, need=0;'),
        ]:
            assert text.count(old)==1
            text = text.replace(old,new)
        head.write_text(text)
        exe = t/'ctx'
        extra = ['-DKS_THREE_NORMALS'] if labels==3 else []
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native',
                        '-std=c++20','-DKS_ENUM18',*extra,
                        '-I',BASE,'-I',ROOT,t/'ctx.cpp','-o',exe],check=True)
        result = subprocess.run([exe,str(22-labels),str(k),str(k)],
                                text=True,stdout=subprocess.PIPE,check=True)
        print(result.stdout,end='',flush=True)
        assert 'SURVIVOR' not in result.stdout


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    if len(sys.argv)>1:
        run(*map(int,sys.argv[1:]))
    else:
        for h,k in [(2,5),(3,5),(3,6)]:
            run(h,k)
