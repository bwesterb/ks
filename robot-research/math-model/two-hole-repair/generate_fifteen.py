"""Replay 107zzf with Python 3.10+, C++20 and nauty geng."""
from one_failure import (ArgumentParser, Counter, HERE, ISLAND, Path, PIPE,
                         TemporaryDirectory, build, edit, join, os, outside, run)


def dense(work, cxx, k=10):
    """Covered graphs with exactly k triangles on 16 through 18 vertices."""
    root = HERE.parent / "connectivity"
    src = (root / "low_degree_mates.cpp").read_text()
    src = edit(src, "void visit(const Graph& g,bool extra=false)",
               "void visit(const Graph& g,int t=0,bool extra=false)")
    src = edit(src, "if (full) {", f"if (full && t=={k}) {{", 2)
    src = edit(src, "visit(h,true);", "visit(h,t,true);")
    src = edit(src, "if (extra) return;", f"if (extra || t=={k}) return;")
    src = edit(src, "visit(q);", "visit(q,t+1);")
    src = edit(src, "for (int m=3; m<=limit; ++m) Covered{m,0}.visit({});",
               """for(int m=16;m<=limit;m++){
            Covered c{m,0};c.visit({});std::cerr<<m<<" "<<c.counts.bare<<" "<<c.counts.covered<<std::endl;
        }""")
    (work / "dense.cpp").write_text(src)
    run([cxx, "-std=c++20", "-O3", "-march=native", "-DKS_ENUM18", "-I", root,
         work / "dense.cpp", "-o", work / "dense"], check=True)
    data = work / "dense.g"
    with data.open("wb") as out:
        run([work / "dense", "--list", "18"], stdout=out, check=True)
    return data


def prepare(work, cxx):
    src = edit((ISLAND / "component.cpp").read_text(), "13<=n", "10<=n")
    src = edit(src, "if (!found) return;", "if (!found&&q!=4) return;")
    (work / "component.cpp").write_text(src)
    build(work, cxx, work / "component.cpp", "component")

    src = edit((ISLAND / "supports.hpp").read_text(), "N=17;", "N=19;")
    src = edit(src, "k>13-minPairs", "k>14-minPairs")
    (work / "supports.hpp").write_text(src)
    src = edit((ISLAND / "inside.cpp").read_text(), "q>=5", "q>=4")
    src = edit(src, "assert(m==13 || m==14)", "assert(m==11 || m==13 || m==14)")
    src = edit(src, "k+q<=13", "k+q<=14")
    # Only covered labels are required to occur in an inside word.
    src = edit(src, "if ((force[i]|bit(i))==axes || force[i]==axes) return;",
               "if (i<unsigned(n)&&((force[i]|bit(i))==axes || force[i]==axes)) return;")
    src = edit(src, "        ++supports;", """        if(k+minPairs>14 || k+maxPairs<14 || popcount(selection)+p<6)return;
        ++supports;""")
    src = edit(src, "            for (int ell=max(minLabels,3+p);",
               """            if (k+q!=14)continue;
            for (int ell=max(minLabels,3+p);""")
    src = edit(src, "30-m,minLabels,minPairs,5", "30-m,max(6,minLabels),minPairs,5")
    (work / "inside.cpp").write_text(src)
    build(work, cxx, work / "inside.cpp", "inside")


def inside(work, cxx, geng, m, cores=None):
    tables = outside(m, geng, work, relax_four=True)
    if m == 10:
        assert not tables
        return
    if m == 11:
        assert {k: len(v) for k, v in tables.items()} == {(4, 6): 9, (4, 7): 10}
        for (_, h), items in tables.items():
            for record, _, _ in items:
                # A bit can occur only in words represented in this record.
                seen = 0
                for word in range(1 << h):
                    if (record >> word) & 1:
                        seen |= word
                assert seen & 7 == 7 and seen < (1 << h) - 1
        cores = dense(work, cxx)
    with cores.open("rb") as data:
        result = run([work / "inside", str(m), work / "table"], stdin=data,
                     stdout=PIPE, check=True)
    counts = Counter()
    for line in result.stdout.splitlines():
        assert int(line.split()[2]) + int(line.split()[0]) == 14
        join(line, tables, counts, limit=15)
    print(m, "R", counts, flush=True)


def twelve(work, cxx, geng):
    tables = outside(12, geng, work)
    assert sum(map(len, tables.values())) == 5
    prefix, sep, _ = (HERE / "intersections.cpp").read_text().partition("struct Form{")
    assert sep
    (work / "types.hpp").write_text(prefix)
    src = edit((HERE / "twelve_left.cpp").read_text(), "[8]{}", "[9]{}", 5)
    src = edit(src, "mult[i]+mult[j]<=5", "mult[i]+mult[j]<=6")
    src = edit(src, "if(sum>7)", "if(sum>8)")
    src = edit(src, "k=5;k<=cap", "k=8;k<=cap")
    src = edit(src, "argc==1?7", "argc==1?8")
    (work / "twelve.cpp").write_text(src)
    build(work, cxx, work / "twelve.cpp", "twelve")
    with (work / "small").open("rb") as data:
        run([work / "twelve"], stdin=data, check=True)


def large(work, cxx, cores):
    src = edit((ISLAND / "supports.hpp").read_text(), "k>13-minPairs", "k>14-minPairs")
    src = edit(src, "min(maxNew,cap-n)", "min({maxNew,cap-n,(27-n)/3})")
    (work / "supports.hpp").write_text(src)
    src = edit((ISLAND / "repairs.hpp").read_text(), "axes ? selected : 0", "0", 2)
    (work / "repairs.hpp").write_text(src)
    src = edit((ISLAND / "larger.cpp").read_text(), "15,4,6,10", "15,6,6,10")
    src = edit(src, "consistent(base,r+3,s)", "consistent(base,r+3,0)")
    src = edit(src, "k+q+1-9", "4")
    src = edit(src, "k+twice/2<=13", "k+twice/2==14")
    src = edit(src, "supports==742646", "supports==742123")
    (work / "larger.cpp").write_text(src)
    build(work, cxx, work / "larger.cpp", "larger")
    with cores.open("rb") as data:
        run([work / "larger"], stdin=data, check=True)


def main():
    assert __debug__
    parser = ArgumentParser()
    parser.add_argument("--geng", default="geng")
    parser.add_argument("--compiler", default="g++")
    parser.add_argument("--cores", type=Path, help="output of low_degree_mates --list 17")
    parser.add_argument("--part", choices=["small", "twelve", "middle", "large"])
    args = parser.parse_args()
    base = Path.home() / "tmp"
    base.mkdir(exist_ok=True)
    os.environ.update(TMPDIR=str(base), TMP=str(base), TEMP=str(base))
    with TemporaryDirectory(dir=base) as tmp:
        work = Path(tmp)
        cxx, geng = args.compiler, args.geng
        if args.part != "large":
            prepare(work, cxx)
        if args.part in (None, "small"):
            for m in (10, 11):
                inside(work, cxx, geng, m)
        if args.part in (None, "twelve"):
            twelve(work, cxx, geng)
        if args.part in (None, "middle", "large"):
            cores = args.cores or work / "cores"
            if not args.cores:
                build(work, cxx, HERE.parent / "connectivity/low_degree_mates.cpp", "covered")
                with cores.open("wb") as out:
                    run([work / "covered", "--list", "17"], stdout=out, check=True)
            if args.part in (None, "middle"):
                for m in (13, 14):
                    inside(work, cxx, geng, m, cores)
            if args.part in (None, "large"):
                large(work, cxx, cores)


if __name__ == "__main__":
    main()
