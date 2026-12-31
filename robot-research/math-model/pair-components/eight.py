"""Regenerate the two small graph families and join them for 059b."""
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def build(src, target, *flags):
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3', *flags,
                    str(src), '-o', str(target)], check=True)


def generator(work, pairs=8):
    # As in 059, add a vertex of minimum degree, excluding triangles
    # and squares through it. Also forbid independent sets of pairs-1 rays.
    assert pairs in (8, 9)
    src = (ROOT/'interior'/'generate.cpp').read_text()
    extra = """
bool independent(const Graph& g,Mask choices,int need){
    if(!need)return true;
    while(popcount(choices)>=need){
        int i=countr_zero(choices);
        choices&=choices-1;
        if(independent(g,choices&~g[i],need-1))return true;
    }
    return false;
}
int main(){"""
    sets = """
        vector<Mask> sets;
        for(Mask s=0;s<bit(n-1);++s)
            if(popcount(s)<=(n>=17 ? 4 : 3) && (n<Limit||popcount(s)>=2))sets.push_back(s);
        for(const auto& g:layer){"""
    for a, b in [('int main(){', extra),
                 ('for(const auto& g:layer){', sets),
                 ('for(Mask s=0;s<bit(n-1);++s){', 'for(Mask s:sets){'),
                 ('s&common[i]', 's&(common[i]|g[i])'),
                 ('if(!ok)continue;', f'if(!ok || independent(g,(bit(n-1)-1)^s,{pairs-2}))continue;')]:
        assert src.count(a) == 1
        src = src.replace(a,b)
    path = work/'generator.cpp'
    path.write_text(src)
    build(path, work/'gen', f'-DKS_INTERIORS={2*pairs}')


def main():
    if not __debug__:
        raise SystemExit('Use Python with assertions enabled')
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        generator(work)
        build(ROOT/'connectivity'/'low_degree_mates.cpp', work/'covered')
        build(HERE/'eight.cpp', work/'test')
        with (work/'outside').open('wb') as f:
            subprocess.run([work/'gen'], stdout=f, check=True)
        core = subprocess.check_output([work/'covered', '--list', '14'])
        assert len(core.splitlines()) == 8834
        result = subprocess.run([work/'test', work/'outside'], input=core,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)
        print(result.stderr.decode(), end='')
        assert not result.stdout
        assert result.stderr.decode().splitlines() == [
            'graphs, matchings, partitions 2694 52525 112102',
            'cores, supports, maps, candidates 8830 13355 145825 98067',
            '28 12', '29 4225', '30 93830']
        print('All candidates refuted')


if __name__ == '__main__':
    main()
