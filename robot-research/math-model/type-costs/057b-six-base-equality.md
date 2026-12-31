# Every equality on six bases contains two Clifton gadgets

**Theorem, computer-assisted.** Suppose six required triples on real
rays give the two-terminal type {00,11} on B,D. There are exactly
17 rays occurring in the required triples. Up to renaming, there
are triples

    ABC    ADE    FGH    IJK    LMN    OPQ

and the necessary further perpendicular pairs include

    BF    BI    CL    CO    DM    DP    EG    EJ    HK    NQ.

Thus the two terminal triples share their common perpendicular A.
The first two disjoint triples FGH and IJK prevent selecting B,E
together. The last two prevent C,D. By [057](057-implication-and-equality.md)
the overlap of B,D is at least √8/3, and all overlaps from there
up to but excluding 1 occur. Further perpendicularities and
unused rays are allowed in the theorem.

## 1. Combinatorial check

Run `python3 -B equalities.py` here with Python 3.10+ and a C++17
compiler. The [driver](equalities.py) checks the result against
[nine patterns](equality_patterns.txt). The patterns include all
six triples and a minimal set of additional perpendicularities
forcing equality. Minimality applies only to these additional edges.

The bipartite incidence graph of triples and rays has girth at
least ten by [027g](../zero-arcs/027g-five-contexts.md). Its
five-triple generation suffices for the first five triples. For
six, one can again add a last triple sharing at most two old
vertices. To see this, in the acyclic case grow a forest. If
there is a five-triple cycle, build it first. Any two old
vertices are at distance at most three in the perpendicularity
graph on its five triples, since the containing triples are at
most two steps apart on the cycle. So the last triple can use
at most one old vertex. If the shortest cycle has six triples,
grow five in order and close with the sixth. As in 027g, extra
identifications would give a shorter cycle. When two old vertices
are used they must have old distance at least four.

Canonicalise by permuting the six triples and sorting the multiset
of vertex incidence masks. Both terminals occur, each at most
three times by §2 of 057. They are nonadjacent. Mark them up
to swapping the two and permuting the triples as above. This
gives 50 incidences and 569 marked incidences in total.

For each marking the [search](equality_search.cpp) tries every way
to block all transversals separating the terminals. It starts
with the edges within triples. Take all independent selections
of one vertex per triple containing exactly one terminal. Each
selection must have an added edge within it. Branch on every
possible edge within one as yet unblocked selection, excluding
earlier options on the same list from later branches. Disallow
the terminal edge, four-cycles, and triangles using an edge in
a required triple, whose common perpendicular is already fixed.
These restrictions persist on passing to subsets of the added
edges. At a complete hitting set require every added edge to be
necessary, as witnessed by some selection it alone blocks.

There are 200,224 minimal extensions, on just four marked
incidences. In all four the first two triples are ABC and ADE
with terminals B,D. This last assertion is checked after the
search, without assuming shared mates. Taking orbits under
permutations preserving the triples and unordered terminal pair
gives the following list.

| Case | Other triples | Added edges | Orbit size |
|---:|:---|:---|---:|
| 1 | AFG HIJ KLM NOP | BH BK CN DI DO EL FJ GM GP HP IM | 2592 |
| 2 | AFG HIJ KLM NOP | BH CK CN DL EI EO FJ FM GP JN MO | 2592 |
| 3 | FGH FIJ KLM KNO | BG BL CI CN DJ DO EH EM FK | 64 |
| 4 | FGH FIJ KLM NOP | BG BK CI CN DJ DO EH EL FM FP | 576 |
| 5 | FGH IJK LMN OPQ | BF BI CL CO DG DM EJ EP FN GK HQ KO NP | 31104 |
| 6 | FGH IJK LMN OPQ | BF BI CL CO DM DP EG EJ FN GQ HK IQ JN | 31104 |
| 7 | FGH IJK LMN OPQ | BF BI CL CO DM DP EG EJ HK NQ | 7776 |
| 8 | FGH IJK LMN OPQ | BF BI CL CO DM DP EG HJ HL HP KM KO NQ | 62208 |
| 9 | FGH IJK LMN OPQ | BF BI CL CO DM EG EJ FN GP HK IP JN NQ | 62208 |

## 2. A signed coordinate test

Use unnormalised vectors

    A = (0,0,1),     B = (1,0,0),    C = (0,1,0),
                     D = (1,t,0),    E = (−t,1,0),     t > 0.

Write S(u) = u+1/u for u nonzero. Consider any triple where
two slots are perpendicular respectively to the horizontal
rays U,V from the following table. Their vectors can be written
as (−U₂,U₁,u) and (−V₂,V₁,v). Here U,V have the displayed planar
coordinates, and the two slots are distinct from A,U,V and the
other two horizontal rays, as is always the case in the table
of patterns. Thus u and v are finite and nonzero. Orthogonality
gives uv = −U·V. The output, the third slot, is represented by
the cross product with sign reversed,

    (uV−vU, −det(U,V)).

| U,V | First slot | Second slot | Output |
|---|---|---|---|
| B,D | (0,1,u) | (−t,1,−1/u) | (S(u),tu,−t) |
| B,E | (0,1,u) | (−1,−t,t/u) | (−tS(u),u,−1) |
| C,D | (−1,0,u) | (−t,1,−t/u) | (u,tS(u),1) |

In particular the first two coordinates of a B,E output have
**opposite signs**. For a C,D output they have **equal signs**.

* In case 1 the B,E output M and C,D output P are perpendicular
  to the horizontal G. Their planar projections would have
  to be parallel. Likewise case 2 with J and M perpendicular
  to the horizontal F.
* In cases 3 and 4 the same F would be both a B,E output and a
  C,D output.

All four cases are impossible by the sign rule.

## 3. Remaining cases

In each case use u,v,w,z as the first-slot parameters of the
four successive triples FGH, IJK, LMN and OPQ wherever applicable.

**Case 5.** The first three triples have rows B,D and B,E and C,D
respectively. The fourth starts with the C slot O = (−1,0,z)
and the E slot P = (−1,−t,−1/z). The contacts FN, GK, KO and NP
give

    u = −t S(w),          1/u = −v − t² S(v),
    z = t S(v),           1/z = −w − t² S(w).

The first two say w and v have the same sign. The last two
say they have opposite signs.

**Case 6.** The rows are B,E twice and C,D twice. Contacts
FN, GQ, IQ and JN give

    u = −t S(w),          t/u = z + t² S(z),
    v = −t S(z),          t/v = w + t² S(w).

Thus |w| > 1/|S(w)| = |t/u| > |z| and the reverse, impossible.

**Case 8.** Use B,E on FGH and C,D on LMN and OPQ. Contacts
HL and HP give

    w = t S(u),           z = −t/(u+tw).

K is perpendicular to M,O so is represented by

    K = (z,r,1),          r = t(z+1/w).

The triple IJK has BI and HJ. Hence B·H = (B·K)(H·K)/(K·K).
Using H = (−w,u,−1) this is

    z(ur−1) = −w(1+r²).

But uz < 0 and ur = tuz + u/S(u) < 1. Since z and w have
opposite signs, the equality is impossible.

**Case 9.** Relabel case 8 by taking A through Q, in order, to

    A C B E D L M N O Q P F G H I J K.

This interchanges both terminal rays with their mates. The
geometric exclusion just proved applies since the mates too are
nonorthogonal.

Only case 7 remains. The construction in §4 of 057 verifies
its realisability and completes the classification.
