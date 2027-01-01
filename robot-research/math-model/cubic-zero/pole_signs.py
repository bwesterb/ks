"""Three-edge path signs with oriented active rays and formal normals."""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def source():
    """Adapt the three-cut routine. The pole is last."""
    q=(ROOT/'small-cuts'/'three_separation.cpp').read_text()
    q=q[q.index('using Word'):q.index('uint64_t seen')].replace('paths()', 'paths(const Mask* g, int n, int active)')
    # The last vertex is the pole. Only wedges at the pole can involve
    # two formal normals. Skip paths using one of these unless a real
    # distinction follows from intersecting endpoint neighbourhoods.
    q=q.replace('                int a=pair[i][y],', '''                if(x==n-1){
                    bool different=false;
                    for(Mask v=g[i]&~bit(x);v;v&=v-1)
                        for(Mask w=g[y]&~bit(x);w;w&=w-1)
                            different |= bool(g[first(v)]&g[first(w)]&(bit(active)-1));
                    if(!different)continue;
                }
                int a=pair[i][y],''')
    # The orientations towards X put all products for D(X,j) > 0.
    q=q.replace('if (c||i==j)', 'if (c||i==j||(i==n-1&&j<active)||(j==n-1&&i<active))')
    assert q.count("bool different=false;") == q.count("j<active") == 1
    return q
