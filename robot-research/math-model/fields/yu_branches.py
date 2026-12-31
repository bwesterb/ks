"""Two supported bases at a ray outside the Yu–Oh planes, as in 049zs."""
from yu_generated import here, seed_data
from yu_large import rational_triangles
from yu_locus import orbit_data
from yu_closed import C, Y, y
from yu_double import divs, intpoly
from itertools import combinations, permutations, product
from pathlib import Path
import subprocess
import sys
import tempfile


Z=set(Y)|set(C)
group=[(p,(1,*s)) for p in permutations(range(3))
       for s in product([1,-1],repeat=2)]


def image(x,g):
    p,s=g
    return y.norm(tuple(a*x[j] for a,j in zip(s,p)))


def roots(p,q,r,s):
    a=y.cross(p,q)
    b=y.cross(p,a)
    c=y.cross(q,a)
    d=y.cross(q,b)
    # X(t)=(b+ta) cross (d+tc).
    A=y.cross(b,d)
    B=tuple(u+v for u,v in zip(y.cross(a,d),y.cross(b,c)))
    D=y.cross(a,c)
    f=[0]*5
    for i,x in enumerate((A,B,D)):
        for j,h in enumerate((A,B,D)):
            f[i+j]+=y.dot(r,s)*y.dot(x,h)-y.dot(r,x)*y.dot(s,h)
    f=intpoly(f)
    assert f
    if not f[0]:
        assert any(A)
        yield y.norm(A)
    while not f[0]:
        f=f[1:]
    if len(f)<2:
        return
    for i,j,e in product(divs(f[0]),divs(f[-1]),[1,-1]):
        t=i*e
        if sum(u*t**k*j**(len(f)-1-k) for k,u in enumerate(f)):
            continue
        v=tuple(a*j*j+b*t*j+c*t*t for a,b,c in zip(A,B,D))
        if any(v):
            yield y.norm(v)


def positions():
    pairs=[(p,q) for p,q in combinations(sorted(Z),2) if y.dot(p,q)]
    reps=[(p,q) for p,q in pairs
          if (p,q)==min(tuple(sorted((image(p,g),image(q,g)))) for g in group)]
    assert len(reps)==17
    X=set()
    for (p,q),(r,s) in product(reps,pairs):
        H={p,q,r,s}
        if len(H)<4:
            continue
        for x in roots(p,q,r,s):
            if any(not y.dot(x,t) for t in set(Y)|H):
                continue
            U={y.perp(x,t) for t in H}
            if len(U)==4 and not U&Z:
                X.add(tuple(sorted(map(abs,x))))
    assert X=={(1,2,4),(1,7,10),(2,3,6),(2,5,11),(2,14,25)}
    return {image(x,g) for x,g in product(X,group)}


def branches():
    T=positions()
    assert len(T)==120
    stars=[]
    for x in sorted(T):
        U={y.perp(x,p) for p in Z if y.dot(x,p)}-Z
        pairs=[(a,b) for a,b in combinations(sorted(U),2) if not y.dot(a,b)]
        V=set().union(*pairs)
        assert len(pairs)==2 and len(V)==4 and not V&T
        stars.append((x,*sorted(V)))
    for A,B in combinations(stars,2):
        assert len(set(A)&set(B))<=1
        if not y.dot(A[0],B[0]):
            z=y.perp(A[0],B[0])
            assert all(y.dot(z,p) for p in Z)
    table=[str(len(stars))]
    table.extend(" ".join(str(a) for v in A for a in v) for A in stars)
    return ("\n".join(table)+"\n").encode()


def main():
    job=sys.argv[1]
    assert job in ("walk","marks")
    counts=list(map(int,sys.argv[2:])) or (range(4,9) if job=="walk" else [4,5])
    with tempfile.TemporaryDirectory() as work:
        exe=Path(work)/job
        build=["g++","-std=c++20","-O3","-march=native",
               "-fsanitize=signed-integer-overflow",
               "-fno-sanitize-recover=all"]
        if job=="marks":
            build.append("-DKS_STAR_MARKS")
        subprocess.run(build+[here/"yu_branches.cpp","-o",exe],check=True)
        orbits=orbit_data()
        words=seed_data()+rational_triangles()+branches()+orbits
        for c in counts:
            output=subprocess.check_output([exe,str(c)],input=words).splitlines()
            assert len(output)==sum(int(x).bit_count()==c for x in orbits.splitlines())
            print(output[-1].decode(),flush=True)


if __name__=="__main__":
    main()
