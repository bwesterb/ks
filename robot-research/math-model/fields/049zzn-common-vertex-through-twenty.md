# A common vertex through twenty rays

Use the graph of all perpendicularities of distinct real
rays in dimension three. An obstruction is a subfamily with
no proper three-colouring. No covering hypothesis is needed.

**Theorem, partly computer-assisted.** Every family of at
most **twenty rays** admits a proper three-colouring after
deleting at most one ray. Equivalently, if there are any
obstructions, they all share a vertex.

Thus in a larger family, any collection of obstructions
with empty total intersection must use at least 21 rays in
its union. For a KS family, a single vertex whose deletion
suffices must belong to at least three bases. In fact each
of the three colour classes misses some basis, and only
bases containing the deleted vertex miss a colour, each
missing exactly one.

This strengthens the conclusion about *pairwise* intersection
in [049zzk](049zzk-disjoint-obstructions.md) at the smaller
orders. The phenomenon to exclude is a family such as the
integer 37 in [049zzm](049zzm-two-deletions.md). Every
obstruction contains at least two of three specified vertices
there, but no vertex belongs to all the obstructions.

## 1. Minimal counterexample

Take a smallest induced subgraph H needing two or more
deletions. Let N be its order. It has minimum degree at
least three, since a vertex of smaller degree can be restored
after properly three-colouring the remainder with at most
one deletion. For every vertex v, the graph \(H-v\)
requires exactly one deletion, by minimality.

Let D be a smallest obstruction in H, let \(n=|D|\), and
put \(k=N-n\). Then \(k\ge1\). D is critical for proper
three-colouring. The possibilities through order eighteen
are supplied or bounded by these earlier checks.

| n | Candidate graphs used | Source |
|---:|---:|---|
| 13 | 1 | [049zzd](049zzd-uncovered-fifteen.md) |
| 15 | 1 | [049zzd](049zzd-uncovered-fifteen.md) |
| 16 | 38 | [049zzh](049zzh-twenty-four-sixteens.md) before algebra |
| 17 | 210 | [049zzi](049zzi-seventeen-critical.md) before algebra |
| 18 | 2,402 | [049zzk](049zzk-disjoint-obstructions.md) before testing Yu–Oh |

In particular the last line uses **only** the ordinary graph
and interval filters of 049zzi. We allow all eighteen-ray
graphs reaching this point, even when the placements could
vary continuously.

**Peeling.** After deleting v, throw out vertices of degree
below three repeatedly. An obstruction of order at least n
must survive. In particular all degree-three neighbours of v disappear
in the first round. Thus
each vertex has at most \(k-1\) neighbours of degree three.
This first round suffices for the search below.

## 2. At most seven further vertices

For \(n\le18\), generate the graph L on the k further
vertices with geng, imposing only square-freeness. Each
new vertex i gets a subset \(S_i\subseteq D\) as its
neighbourhood in D. Require
\[
  \deg_L(i)+|S_i|\ge3.
\]
There are four rules for avoiding new squares.

* Members of \(S_i\) have no common neighbours pairwise
  within D.
* \(|S_i\cap S_j|\le1\) for distinct i,j.
* If i,j are adjacent in L, no edge of D joins the two
  sets.
* If i,j have a common neighbour in L, the two sets are
  disjoint.

Enumerate by intersecting lists of compatible choices for
the remaining vertices. When a transposition of two labels
of L is a graph automorphism, we can order their choices by
index. Apply the first-round peeling test at each vertex
of D. Test that deleting each such vertex still leaves no
proper three-colouring. Finally apply the squared-cosine
interval exclusions at depths 12 and 40 as in 049zzd.

The columns below sum over \(1\le k\le20-n\). They count
records, allowing isomorphic repetitions.

| n | Lists | After peeling | Fail after every deletion | Survive intervals |
|---:|---:|---:|---:|---:|
| 13 | 115,024,534 | 115,024,292 | 183,334 | 0 |
| 15 | 9,609,144 | 9,553,159 | 16,338 | 0 |
| 16 | 21,867,639 | 19,591,765 | 16,821 | 10 |
| 17 | 7,516,399 | 2,609,642 | 3,092 | 0 |
| 18 | 5,023,552 | 46,278 | 279 | 6 |

All sixteen surviving records have **impossible D already**.
There are four different D graphs among them. The ten from
order sixteen all use row 35, numbered from zero in
[critical_sixteen.txt](critical_sixteen.txt). The other six
use three eighteen-ray graphs. The four graphs and initial
labels are in [critical_double.txt](critical_double.txt).
For each, start from five rays in the diagonal metric
\(\operatorname{diag}(x,y,1)\) of 049zzi §2, with
\(x,y>0\) and a nonzero fifth-ray parameter z. Form the
remaining common normals and impose the unused edges.
After the same safe factor removals as there all four
systems give the unit ideal.

## 3. The nineteen-ray possibility

It remains to consider \(N=20,n=19\). Every single
deletion fails, **every pair deletion works**, and the
first-round test of §1 implies minimum degree four.

Use the construction of 049zzi §1 at a maximum-degree
vertex, now of degree d. Its neighbours form a matching
plus isolates. Write R for the graph on the other \(19-d\)
vertices outside its closed neighbourhood. Each member of
R has at most one neighbour in the matching and isolates,
so R has minimum degree three. Each neighbour of the root
has at least two neighbours in R. Thus \(19-d\ge2d\),
leaving d equal to 4, 5 or 6.

Generate R with maximum degree at most d as well. Choose
d disjoint groups of vertices of R, one per neighbour of
the root. Degree-three vertices of R must occur and
degree-d vertices cannot occur. For a group of size p,
whose corresponding neighbour has matched status s
equal to zero or one, require \(4\le 1+p+s\le d\).
As in 049zzi the members of a group must have disjoint
neighbourhoods in R and groups matched to each other
cannot have an edge between them. The program starts
the next group with the first unused compulsory vertex,
if any, and otherwise tries each possible least member.
It tries all pairings on the matched groups.

| Stage | Count |
|---|---:|
| Inputs R | 51,205 |
| Groupings before pairing | 10,571,045 |
| Complete graphs | 846,699 |
| No successful single deletion | 13,117 |
| Every pair deletion succeeds as well | 171 |
| Survive intervals at depth 12 | 0 |

## 4. Reproduction

Use C++20 with assertions, Python with SymPy and geng
in this directory. The long step produces the same file
of 2,402 graphs used midway through 049zzk. A saved copy
of that stream suffices.

    c++ -O3 -std=c++20 critical_roots.cpp -o /tmp/roots
    for r in 9 10 11 12 13
    do
        geng -qfd2 "$r"
    done | /tmp/roots 18 | python3 -B critical_seventeen.py --distinct \
         > /tmp/critical18
    c++ -O3 -std=c++20 critical_double.cpp -o /tmp/double
    python3 -B critical_double.py /tmp/double < /tmp/critical18

[critical_double.py](critical_double.py) calls
[critical_double.cpp](critical_double.cpp) once per n,k
and once for §3. It tests every graph reaching the algebra
against the four certificates by isomorphism on D. Colour
tests branch on the vertex with fewest available colours,
opening new colours in order of first use. All the
reported counts use geng in its default output order.
