"""107r. Alternating path checks for a lost sign in a generating selection."""
import os
from pathlib import Path
import subprocess
import sys

from seven_cases import one_build, seven

HERE = Path(__file__).resolve().parent

PREPARE = r"""
// Each side path is one block of consecutive interiors in the input.
RaySet part[22];
int anchor[22], base_tag[22];

void path_init(){
    int a=0;
    for(int i=0;i<NT;i++){
        RaySet v=bases[i]&(rbit(n)-1);
        if(!v)continue;
        int j=countr_zero(v);
        int h=plane[countr_zero(bases[i]^v)];
        assert(v==(3u<<j)&&h==int(colour[j]^colour[j+1]));
        if(j==a){
            part[j]=v;
            anchor[j]=h;
            base_tag[j]=0;
        }else{
            assert(part[a]>>j==1&&h!=anchor[j]);
            part[a]|=v;
            base_tag[a]=h^anchor[j];
        }
        anchor[j+1]=h;
        if(r[j+1]==1){
            for(int k=a+1;k<=j+1;k++){
                part[k]=part[a];
                base_tag[k]=base_tag[a];
            }
            a=j+2;
        }
    }
    assert(a==n);
}
"""

TYPES = r"""
    // A type is coded by its missing plane. A length-one path
    // stays unassigned until a contact forces a type.
    unsigned char tag[22]{};
    bool bind(int x,int t){
        if(tag[x])return tag[x]==t;
        if(anchor[x]==t){
            int d=0;
            for(RaySet b=adj[x]&(rbit(n)-1);b;b&=b-1)
                d+=tag[countr_zero(b)]==t;
            return d<=1;
        }
        for(RaySet b=part[x];b;b&=b-1)tag[countr_zero(b)]=t;
        for(RaySet b=part[x];b;b&=b-1){
            int i=countr_zero(b);
            for(RaySet a=adj[i]&(rbit(n)-1);a;a&=a-1)
                if(!bind(countr_zero(a),t))return false;
        }
        return true;
    }
    bool typed(int x,int y){
        if(y>=n){
            if(tag[x])return tag[x]!=plane[y];
            assert(anchor[x]!=plane[y]);
            return bind(x,anchor[x]^plane[y]);
        }
        if(tag[x])return bind(y,tag[x]);
        if(tag[y])return bind(x,tag[y]);
        return true;
    }
"""

TEST = r"""        if(r[x]+r[y]>NT-9)return false;
        if(y<n){
            if(part[x]&rbit(y))return false;
            if(tag[x]&&tag[y]&&tag[x]!=tag[y])return false;
        }else if(x<n&&y<start_axes){
            if(tag[x]==plane[y])return false;
            if(mate[y]>=0&&(adj[mate[y]]&part[x]))return false;
        }
"""


def source():
    s = one_build.residual.source(True)

    def replace(key, text):
        nonlocal s
        assert s.count(key) == 1, key
        s = s.replace(key, text)

    replace("struct State{", PREPARE + "\nstruct State{\n" + TYPES)
    line = "        int a=after(x,y),b=after(y,x);"
    replace(line, TEST + line)
    line = "        return degrees()&&logs.ok();"
    replace(line, "        return typed(x,y)&&degrees()&&logs.ok();")
    line = "        State root;"
    replace(line, "        path_init();\n" + line + "\n        copy(base_tag,base_tag+n,root.tag);")
    return s


def build(work, sizes):
    work.mkdir(parents=True, exist_ok=True)
    subprocess.run([os.environ.get("CXX", "g++"), "-std=c++20", "-O3", "-march=native",
                    HERE / "alternating.cpp", "-o", work / "alt"], check=True)
    seven.source = source
    for t in sizes:
        assert 12 <= t <= 18
        seven.build(work, t)


if __name__ == "__main__":
    build(Path(sys.argv[1]).resolve(), map(int, sys.argv[2:]))
