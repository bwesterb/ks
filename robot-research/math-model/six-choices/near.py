"""Six independent ordinary rays in a flat thirteen-basis system."""
from pathlib import Path
import os
import subprocess
import sys
import many
import many_build

HERE = Path(__file__).resolve().parent


def generate(h, simple):
    assert h in (2, 3)
    count = seen = 0
    for K, D, acts in many.options(13, h, 2, 2):
        axes = [0]*4
        sides = [0]*4
        for e, q, m in K:
            axes[many.lab[e]] += q
            sides[many.lab[e]] += m-q
        if max(axes) > 1 or (simple and sum(axes) == 3):
            continue
        for _, labels, _ in D:
            for i in labels:
                sides[i] += 1
        if max(sides) > 6-sum(axes):
            continue
        seen += 1
        # The parameter to links sets the normal multiplicity cap to 12-10 = 2.
        for U, group in many.links(12, K, D, acts):
            if simple and any(i < len(K) for i in U):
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
    print('forms before and after links', seen, count, file=sys.stderr)


def build(work, targets):
    work.mkdir(parents=True, exist_ok=True)
    many_build.build(work, 13)
    for name in targets:
        s = (HERE/'many_frames.cpp').read_text()

        def sub(a, b):
            nonlocal s
            assert s.count(a) == 1, a
            s = s.replace(a, b)

        sub('wt(v)<=T-10', 'wt(v)==2')
        if name == 'simple':
            n = 29
            sub('if((adj[x]&bit(y))',
                'if(wt(adj[x])>=2||wt(adj[y])>=2||(adj[x]&bit(y))')
            sub('        raw++;', '''        raw++;
        for(int i=0;i<T;i++)if(wt(adj[i])>2)return;''')
        else:
            n = 29 if name == 'pendant' else int(name)
            assert 26 <= n <= 30
            sub('        raw++;', '''        raw++;
        bool full=false;
        for(int i=0;i<T;i++)if(wt(adj[i])==3)full=true;
        if(!full && N==29)return;''')
            if name == 'pendant':
                sub("        if(!full && N==29)return;",'''        if(!full||N!=29||q!=1)return;
        // The vacant pendant is next to the only full basis,
        // along with another pendant and one degree-two basis.
        M adjF=adj[L];assert(wt(adjF)==1);
        int j=low(adjF);
        if(wt(adj[j])!=3)return;
        int leaves=0;
        for(M k=adj[j];k;k&=k-1)leaves+=wt(adj[low(k)])==1;
        if(leaves!=2)return;
        for(int i=0;i<T;i++)if(i!=j&&wt(adj[i])>=3)return;''')
        src = work/(name+'.cpp')
        src.write_text(s)
        subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-march=native',
                        '-O3', '-DNT=13', f'-DNLO={n}', f'-DNHI={n}', src,
                        '-o', work/name], check=True)


if __name__ == '__main__':
    if sys.argv[1] == 'build':
        build(Path(sys.argv[2]).resolve(), sys.argv[3:])
    else:
        assert sys.argv[2] in ('simple', 'all')
        generate(int(sys.argv[1]), sys.argv[2] == 'simple')
