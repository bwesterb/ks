"""An extra pair between two path or cycle edges at 13 bases, order 29."""
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path
import os
import subprocess
import sys
import flat

HERE = Path(__file__).resolve().parent


def types(z, upper):
    # z ordinary mates in separate old pairs. Each remaining normal
    # occurs once or twice with a common side word.
    for sign in combinations_with_replacement((0, 1), z):
        old = tuple((c, i, 1) for i, c in enumerate(sign, 1))
        for h in range(upper+1-z):
            for groups in combinations_with_replacement(list(product(range(2), (1, 2))), h):
                if z + sum(r for _, r in groups) > upper:
                    continue
                yield old + tuple((t, -i, r) for i, (t, r) in enumerate(groups, 1)
                                  for _ in range(r))


def records(trial):
    x, y = map(int, trial[:2])
    assert 0 <= x <= y <= 2 and len(trial) in (2, 5)
    geom = [((0,)+p, tuple(i ^ d for i in (0,)+p))
            for p in ((1, 2, 3), (2, 1, 3)) for d in range(4)]
    for ss in product(types(x, 3), types(y, 3), types(0, 3)):
        s = tuple(map(len, ss))
        if sum(s) > 5 or (x == y and s[0] > s[1]):
            continue
        if len(trial) > 2 and tuple(map(int, trial[2:])) != s:
            continue
        sig = flat.transform(ss, flat.IDENTITY, flat.IDENTITY)
        sym = [(pi, f) for pi, f in geom if pi[1] == 1 or (x == y and s[0] == s[1])]
        geo = [f for pi, f in sym if flat.transform(ss, pi, f) == sig]
        if any(flat.transform(ss, pi, f) < sig for pi, f in sym):
            continue
        ns = tuple(v for ch in ss for _, v, _ in ch)
        side = tuple(flat.SIGNS[i][t] for i, ch in enumerate(ss, 1) for t, _, _ in ch)
        g = 9-len(side)
        m = 19-sum(len({v for _, v, _ in ch if v < 0}) for ch in ss)
        if m < 15:
            continue
        p = 27-sum(s)-m
        for t in combinations_with_replacement(flat.TRIPLES, g):
            if len(set(t)) != 4:
                continue
            ws = t+side
            pat = (0,)*g + tuple(1 if k > 0 else -r for ch in ss for _, k, r in ch)
            tags = tuple(zip(ws, pat))
            keep = []
            for f in geo:
                new = tuple(''.join(sorted(str(f[int(c)]) for c in w)) for w in ws)
                v = tuple(sorted(new[:g]))
                if v < t:
                    break
                if v == t:
                    keep.append((f, tuple(zip(new, pat))))
            else:
                norms = (0,)*g + ns
                images = list(flat.maps(tags, keep, ws, norms))
                assert (flat.IDENTITY, tuple(range(9))) in images
                yield s, p, ws, norms, images


def emit(key):
    count = Counter()
    for s, p, ws, ns, images in records(key):
        print(*s, p, *ws, *ns, len(images))
        for a, b in images:
            print(*a, *b)
        count[s, p] += 1
    print(key, sum(count.values()), len(count), file=sys.stderr)


def build(work):
    folder = HERE.parent/'eight-off'
    sys.path.insert(0, str(folder))
    import residual
    work.mkdir(parents=True, exist_ok=True)
    s = (folder/'eight.cpp').read_text()

    def rep(a, b):
        nonlocal s
        assert s.count(a) == 1, a
        s = s.replace(a, b)

    rep('constexpr int R=8;', 'constexpr int R=9;')
    rep('weight(v)>min(T-10,T-6-r[1])', 'weight(v)>2')
    rep('weight(v)>5-s[i]', 'weight(v)>6-s[i]')
    rep('if(d[x]+d[y]+d[w]>T-6)return;', 'if(d[x]+d[y]+d[w]>5)return;')
    rep('        auto send=[&](int kind){','''        int loose=0;
        for(int j=0;j<T;j++)if(d[B[j][0]]+d[B[j][1]]+d[B[j][2]]==3)loose++;
        if(loose>2)return;
        auto send=[&](int kind){''')
    rep('id[4][3]', 'id[4][4]')
    rep('v>=-2', 'v>=-3')
    rep('        if(!present && t>=2 && abs(norm[t-1])==3 && norm[t-1]==-norm[t-2])send(9);','''        // The third plane has at most three normals. Permute an
        // opposite pair to the last two places before imposing it.
        for(int i=t-1;i>=0&&abs(norm[i])==3;--i)for(int j=i-1;j>=0&&abs(norm[j])==3;--j)if(norm[i]==-norm[j]){
            auto flip=[&](int a,int b){
                if(a==b)return;
                swap(norm[a],norm[b]);
                for(int l=0;l<T;l++)for(int u=0;u<3;u++){
                    int& w=B[l][u];
                    if(w==m+a)w=m+b;else if(w==m+b)w=m+a;
                }
            };
            flip(i,t-1);flip(j,t-2);send(9);
            flip(j,t-2);flip(i,t-1);
        }''')
    (work/'inside.cpp').write_text(s)
    subprocess.run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-march=native',
                    work/'inside.cpp', '-o', work/'inside'], check=True)
    residual.build(work, 13, False)


if __name__ == '__main__':
    if sys.argv[1] == 'build':
        build(Path(sys.argv[2]).resolve())
    else:
        emit(sys.argv[1])
