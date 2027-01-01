# Colourability on the thirteen golden planes through 31 rays

Let \(P\) be the thirteen rays of
[105b](../local-freedom/105b-first-irrational-angle.md), specified by

    chl dim ghk gij af ak am be bj bl cf de ek fj lm.

Write \(\Sigma=\bigcup_{p\in P}\mathbb P(p^\perp)\). Every pole
in \(P\) lies in \(\Sigma\).

**Theorem, computer-assisted.** Every family of at most 31 distinct
real rays containing \(P\) and contained in \(\Sigma\) is
colourable, imposing all geometric bases and perpendicularities.

Thus in a KS extension through order 31 some ray must have no
neighbour in \(P\). Some such ray must occur in a basis, since
a ray on no basis can always be restored at zero. No assumption
of criticality, algebraicity of all coordinates, or a particular
number of bases is needed. The case with an unsupported ray on
a basis remains open here.

## 1. Positions that can be fixed at the start

Call the rays outside \(P\) outsiders, and their neighbours in
\(P\) supports. We suppose there is an uncolourable family as in
the theorem. Keep a set \(L\) of outsiders whose positions are
specified. Initially include all positions of the following
groups that occur in the family.

1. An outside basis consists entirely of outsiders. By
   [106](106-a-basis-after-conjugation.md) there are 36 possible
   positions for the triple. **At least one of the last four must
   occur**, supported at \(c,d,j\) or \(c,d,k\).
2. A mixed pair at \(p\in P\) consists of two outsiders forming
   a basis with \(p\). If two mixed pairs share an outsider
   \(u\), their poles \(p,q\) are distinct. Then \(u\) is the
   common perpendicular of \(p,q\) and its two mates are also
   determined. The poles cannot be perpendicular since each
   would then be the other's mate. There are seven possible
   groups of this form. In fact among common perpendiculars of
   two poles there are eighteen outside \(P\), each with exactly
   two supports. Eleven have perpendicular supports and the
   remaining seven have supports

       ab cd ce ci df dh ef.

The last counts follow by exact cross products. We take all
unions of the groups with at most eighteen outsiders including
one of the four distinguished bases. We also try unions where
some other group occurs automatically on the same positions.

During the search we only enlarge \(L\). A new group containing
an added position is impossible, by the initial choice. Write
\(k=|L|\) and \(W\) for the remaining outsiders. Every basis
meeting \(W\) has one of the following forms.

* One unknown position completes two adjacent rays of \(P\cup L\),
  at least one of them a pole. Its position is determined. Call
  this a singleton.
* Two unknown positions form a whole pair at a pole.

The whole pairs are disjoint. A singleton cannot lie in one of
them. For a singleton completing two poles its only supports
are those poles, each with a mate in \(P\). If it completes a
pole and an outsider in \(L\), the two mixed pairs would form
a group of type 2.

## 2. At most four active pairs

Fix a colouring of \(P\cup L\). Call a whole pair active when
its pole is unselected. Put

\[
       m=\left\lfloor\frac{18-k}{2}\right\rfloor.
\]

There are at most \(m\) whole pairs. For \(m\le4\) use any
colouring of \(P\cup L\). For \(5\le m\le7\) the checker finds
a list of \(t\) colourings of \(P\cup L\) for which the selected
poles cover \(P\) and

\[
                   t(m-5)<m.
\]

Some one choice in the list has at most four active pairs.
Indeed pad the pole list of the whole pairs to \(m\) with
arbitrary poles, keeping repetitions. Some choice hits at least
\(\lceil m/t\rceil\ge m-4\) entries. We try every choice in the
list, so the actual poles of the whole pairs need not be known.

The first choices tried on \(P\) are the classes of a proper
three-colouring,

    abcdg     fikl     ehjm.

For example, on any one of the four distinguished bases each
of these choices extends. In that case \(k=3\) and \(m=7\),
so the three choices suffice. The full list on \(P\) contains
thirty colourings. It is generated and checked in the program.

## 3. Recovering a conflict

Take a choice with at most four active pairs. The following
argument is the path certificate from
[049m §3](../fields/049m-dominating-nineteen.md#3-pairs-with-unknown-positions).
The mandatory sources are all selected members of \(P\cup L\).
For each potential singleton completing two unselected rays
add an optional source, which must be selected if present.

Suppose first that the actual sources are independent.
Repeatedly take a remaining active pair in which one endpoint
is blocked by a selection \(u\) and select the other endpoint.
With \(*\) denoting the common perpendicular in the metric of
106, the two positions at pole \(p\) must be

\[
                  x=p*u,\qquad v=p*x.
\]

Here \(u\ne p\), and \(u\perp p\) is impossible since that
would give \(v=u\), already satisfying the pair. If no clash
arises, at termination each unmet pair has two available
endpoints. The [four-context lemma](../zero-arcs/027e-propagating-margins.md#1-four-contexts-with-two-available-rays-apiece-suffice)
gives an independent transversal of these endpoints. This
would extend the colouring, so there is a clash.

For a clash of selected rays follow their forcing paths from
the sources. If one is an ancestor of the other we have a
path ending perpendicular to an earlier selection. Otherwise
traverse the first path and then reverse the other branch to
their last common ancestor or the other source. Reversal works
because blocking the selected \(v\) of a pair forces \(x\),
which in turn blocks its parent \(u\). Distinct pairs are
disjoint and the reversed portion uses no pair twice. This
yields one path from a source to a conflict with a source or
an earlier selection on the path. A clash of sources already
gives a path of length zero.

The checker tries all paths of length at most four, using only
unselected poles. At a clash record the two endpoints of every
pair used and the optional sources used at either end. These form
an **option** of distinct positions outside \(P\cup L\), at least
two positions per step. A clash with an optional source does
not stop further exploration since that source could be absent.
A mandatory clash or a clash with an earlier selection suffices
to stop. A step is skipped when the projecting ray and the pole
share a neighbour in \(P\), since \(x\) would be that neighbour.
A second pole perpendicular to both \(p\) and \(x\) would make
\(v\) that pole and also rules out the step.

If uncolourability holds, at least one option for one of the
tested colourings must occur. Include its positions in \(L\)
and restart §2. Every option costs at least one new position.
The initial union, the colouring argument, and this increase
give a finite induction without discretising the unspecified
whole pairs.

## 4. Fields and verification

In the metric of 106 write \(K=\mathbb Q(\phi)\). Every
position recovered lies in \(K\) or in one of the four
quadratic fields over \(K\) listed there. Each step uses just
one known position and a pole, so it stays in the same field.
A non-\(K\) ray in a quadratic field has a unique \(K\)-ray
perpendicular to it. Indeed its two \(K\)-vector coefficients
are linearly independent. If such a ray is supported, its
only \(K\)-neighbour is its pole. Two non-\(K\) rays in distinct
quadratic fields cannot be perpendicular. For example, expanding
the dot product in one square root over the other field would
make one ray the common perpendicular of the other's two
\(K\)-vector coefficients.

Run [domination.py](domination.py) and [domination.cpp](domination.cpp)
with Python assertions, C++ assertions and signed-overflow
checking. The input driver reuses [golden.py](golden.py).

    work="$HOME/tmp"
    export TMPDIR="$work"
    g++ -std=c++20 -O3 -march=native -fsanitize=signed-integer-overflow \
        -fno-sanitize-recover=all domination.cpp -o "$work/golden-domination"
    python3 -B domination.py | "$work/golden-domination"

The program tests colourings by branching on an unmet basis.
For \(m\le4\) it can choose the shortest option list among a
few colourings since each list alone is necessary. For \(m>4\)
it takes the union over the covering choices. It memoises sets
of at most twelve known outsiders. Positions use exact integer
coefficients in \(1,\phi,\sqrt d,\phi\sqrt d\). Two conjugations
clear the first nonzero projective coordinate, then a gcd and
overall sign give a canonical tuple.

| Known outsiders | Initial visits | Search nodes | Options before group test |
|---:|---:|---:|---:|
| 3 | 4 | 4 | 66 |
| 6 | 162 | 162 | 6,592 |
| 8 | 32 | 51 | 4,601 |
| 9 | 3,170 | 3,194 | 19,090 |
| 10 | 24 | 97 | 344 |
| 11 | 1,184 | 1,491 | 5,444 |
| 12 | 39,959 | 40,249 | 39,009 |
| 13 | 964 | 2,463 | 2,685 |
| 14 | 21,168 | 24,898 | 15,102 |
| 15 | 365,113 | 372,502 | 62,129 |
| 16 | 18,416 | 43,158 | 6,860 |
| 17 | 243,808 | 304,332 | 13,903 |
| 18 | 2,580,511 | 2,656,185 | 0 |

Counts of initial visits include repeated unions. All **3,448,786**
search nodes pass the colouring and covering checks, and all
branches terminate without an uncolourable family.
