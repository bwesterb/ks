"""Replay 107zzk with Python 3.10+, C++20 and nauty geng."""
from one_failure import (ArgumentParser, Counter, HERE, ISLAND, Path, PIPE,
                         Popen, TemporaryDirectory, build, edit, join, os,
                         outside, run)
import shutil


def cores(work, cxx):
    src = (HERE.parent / "active-audit/classify.cpp").read_text()
    header = src[:src.index("struct Stats")]
    header = edit(header, "constexpr int active_limit = 17;",
                  "constexpr int active_limit = 20;")
    header += src[src.index("Mask neighbours(const Graph&"):src.index("struct Generate {")]
    (work / "keys.hpp").write_text(header)
    run([cxx, "-std=c++20", "-O3", "-march=native", "-I", work, "-I", HERE.parent,
         HERE / "covered_labels.cpp", "-o", work / "dense"], check=True)
    for k, lo, hi in [(8, 11, 16), (9, 13, 18), (10, 14, 18), (11, 16, 20),
                      (12, 18, 20), (13, 19, 20), (14, 20, 20)]:
        with (work / f"J{k}").open("wb") as file:
            run([work / "dense", str(k), str(lo), str(hi)], stdout=file, check=True)


def prepare(work, cxx):
    src = edit((ISLAND / "component.cpp").read_text(), "13<=n", "10<=n")
    src = edit(src, "if (seen!=7) return;", "if (seen!=7&&n>=13) return;")
    src = edit(src, "if (!found) return;", "if (!found&&n>=13) return;")
    (work / "component.cpp").write_text(src)
    build(work, cxx, work / "component.cpp", "component")

    src = edit((ISLAND / "supports.hpp").read_text(), "N=17;", "N=20;")
    src = edit(src, "k>13-minPairs", "k>14")
    src = edit(src, "        colour(0,0);", """        if(n==cap){
            FOR(i,low) if(g[i]&low)return;
        }
        colour(0,0);""")
    (work / "supports.hpp").write_text(src)
    src = edit((ISLAND / "inside.cpp").read_text(), "q>=5", "q>=4")
    src = edit(src, "assert(m==13 || m==14)", "assert(10<=m&&m<=14)")
    src = edit(src, "k+q<=13", "k+q<=21")
    # At k = 10 require every covered label. Above ten allow any omissions.
    src = edit(src, "if ((force[i]|bit(i))==axes || force[i]==axes) return;",
               "if (k<=10 && (k<10 || i<unsigned(n)) && ((force[i]|bit(i))==axes || force[i]==axes))return;")
    src = edit(src, "        ++supports;", """        if(k+maxPairs<15 || popcount(selection)+p<6)return;
        ++supports;""")
    src = edit(src, "            for (int ell=max(minLabels,3+p);",
               """            if (k+q<15)continue;
            for (int ell=max(minLabels,3+p);""")
    src = edit(src, "30-m,minLabels,minPairs,5", "30-m,max(6,minLabels),minPairs,5")
    src = '#include "squared_intervals.hpp"\n' + src
    src = edit(src, "uint64_t emitted=0;", """uint64_t emitted=0, matched=0, checked=0;
    bool possible(int p){
        unsigned x[31]{};
        int r=n+p;
        for(int i=0;i<n;++i)x[i]=g[i];
        for(int j=0;j<p;++j){
            x[n+j]=more[j];
            FOR(z,more[j])x[z]|=bit(n+j);
        }
        int j=r;
        FOR(y,axes){
            x[j]=(7u<<r)^bit(j)^bit(y);
            x[y]|=bit(j++);
        }
        static cosine::Test test;
        ++checked;
        return !test.refuted(r+3,x,12);
    }""")
    src = edit(src, "        Mask free=selection^axes;", """        int pass=-1;
        Mask free=selection^axes;""")
    src = edit(src, "                        cout << q ", """                        ++matched;
                        if(pass<0)pass=possible(p);
                        if(!pass)continue;
                        cout << q """)
    src = edit(src, "<< t.emitted <<", "<< t.matched << ' ' << t.checked << ' ' << t.emitted <<")
    (work / "inside.cpp").write_text(src)
    run([cxx, "-std=c++20", "-O3", "-march=native", "-I", work, "-I", HERE.parent,
         work / "inside.cpp", "-o", work / "inside"], check=True)


def check_ten(tables):
    assert set(tables) == {(4, 6), (5, 4), (5, 5)}
    for (q, h), items in tables.items():
        for record, _, _ in items:
            assert record == (15 if q == 4 else 1)


def check_eleven(tables):
    seen = []
    for (q, h), items in tables.items():
        if q != 5:
            continue
        for record, _, _ in items:
            union = 0
            for w in range(1 << h):
                if (record >> w) & 1:
                    union |= w
            if union & 7 == 7:
                seen.append(h - union.bit_count())
    assert seen == [2]


def compare(work, geng, m, ks):
    shapes = outside(m, geng, work, unrestricted=True)
    if m == 10:
        check_ten(shapes)
    if m == 11:
        check_eleven(shapes)
    with (work / "matches").open("wb") as file:
        with Popen([work / "inside", str(m), work / "table"], stdin=PIPE,
                   stdout=file) as result:
            for k in ks:
                with (work / f"J{k}").open("rb") as data:
                    shutil.copyfileobj(data, result.stdin)
            result.stdin.close()
            assert result.wait() == 0
    count = Counter()
    for line in (work / "matches").read_bytes().splitlines():
        assert int(line.split()[0]) + int(line.split()[2]) >= 15
        join(line, shapes, count, limit=22)
    print(m, "R", count, flush=True)


def large(work, cxx, cores):
    src = edit((ISLAND / "supports.hpp").read_text(), "k>13-minPairs", "k>9")
    src = edit(src, "min(maxNew,cap-n)", "min({maxNew,cap-n,(27-n)/3})")
    (work / "supports.hpp").write_text(src)
    src = edit((ISLAND / "repairs.hpp").read_text(), "axes ? selected : 0", "0", 2)
    (work / "repairs.hpp").write_text(src)
    src = edit((ISLAND / "larger.cpp").read_text(), "15,4,6,10", "15,6,6,10")
    src = edit(src, "consistent(base,r+3,s)", "consistent(base,r+3,0)")
    src = edit(src, "k+q+1-9", "k+q+1-10")
    src = edit(src, "k+twice/2<=13", "k+twice/2>=15")
    src = edit(src, " && solve.supports==742646", "")
    (work / "larger.cpp").write_text(src)
    build(work, cxx, work / "larger.cpp", "larger")
    with cores.open("rb") as data:
        run([work / "larger"], stdin=data, check=True)


def main():
    assert __debug__
    parser = ArgumentParser()
    parser.add_argument("--geng", default="geng")
    parser.add_argument("--compiler", default="g++")
    parser.add_argument("--cores", type=Path, help="output of low_degree_mates --list 15 or 17")
    parser.add_argument("--part", choices=["small", "large"])
    args = parser.parse_args()
    base = Path.home() / "tmp"
    base.mkdir(exist_ok=True)
    os.environ.update(TMPDIR=str(base), TMP=str(base), TEMP=str(base))
    with TemporaryDirectory(dir=base) as tmp:
        work = Path(tmp)
        cxx, geng = args.compiler, args.geng
        if args.part != "large":
            prepare(work, cxx)
            cores(work, cxx)
            for m, ks in [(10, [11, 12, 13, 14]), (11, [10, 11, 12, 13]),
                          (12, [9, 10, 11, 12]), (13, [9, 10]), (14, [8, 9])]:
                compare(work, geng, m, ks)
        if args.part != "small":
            data = args.cores or work / "cores"
            if not args.cores:
                build(work, cxx, HERE.parent / "connectivity/low_degree_mates.cpp", "covered")
                with data.open("wb") as out:
                    run([work / "covered", "--list", "15"], stdout=out, check=True)
            large(work, cxx, data)


if __name__ == "__main__":
    main()
