# Alternating paths that determine rays

Take a finite set X of distinct real rays in dimension three.
Require at most one selection on each perpendicular pair and one
on each of T specified orthogonal triples, called bases. Assume
there is no such selection. A proper labelling assigns distinct
labels at perpendicular rays.

**Results.** Every proper four-labelling of X gives **six
edge-disjoint paths** in its ray graph. They have alternating
requirements on their edges. If a ray v can be deleted leaving
a proper three-labelling, we get **two odd cycles through v per
label pair**, one testing v = 0 and one testing v = 1. The first
three simultaneously cycle the axes for one coherent system of
turns. Any coincidence of the two cycles for a label pair forces
an odd ring made entirely of shared rays and bases.

In the latter setting the small examples give a possible
reconstruction method. For each of 166 choices of v and labelling
on three systems, **even one of the six paths has enough
unavoidable pivots to generate the whole system**, using the
known orthogonality graph. This last result is an experiment with
exact checks, with no universal reconstruction claim.

## 1. The path test

Take disjoint independent sets A,B whose union meets every base.
Call a basis with only one candidate a singleton, according to
its intersection with A ∪ B. Draw arrows on A ∪ B as follows.

* From A to B use every perpendicular pair.
* From B to A use the pairs occurring in a basis.

Start at an A singleton's candidate and aim for a B singleton's
candidate. **Some such directed path exists.** Otherwise take
all reached A rays and all unreached B rays, starting from every
A singleton. A conflict is precluded by the forward arrows. Each
two-candidate basis is covered because its pair has both arrows.
Singletons are covered by the choice of sources and the failure to
reach a target. Compare the group version in
[051l §4](../connectivity/051l-quadrant-switches.md).

For a simple path write the rays and the corresponding bases as

    a₀ → b₁ → a₁ → b₂ → ⋯ → aₖ₋₁ → bₖ,
    F₀, F₁, …, Fₖ.

Here F₀,Fₖ witness the singletons and Fᵢ contains bᵢ,aᵢ at
internal indices. The bases are distinct by independence and
simplicity. Consecutive bases are **disjoint**, with a contact
aᵢ ⟂ bᵢ₊₁. Indeed neither of these two rays is in the other
basis, by the singleton condition or the distinct candidate there
of the same class. A further shared ray would be their common
perpendicular and force both bases to be the same frame.
There is just one perpendicular pair across two disjoint bases,
since two would give a repeated common perpendicular or a square.

A contact which is itself in a basis must therefore use a third
basis outside the path list. Its endpoints are both shared.
On a shortest path any chord must go backwards and occur in no
basis, since a forward arrow would shorten the path. Length k here
counts contacts. The path uses 2k distinct rays.

Take any proper four-labelling, available for example by using
antipodal octants of a generic coordinate frame. Rays in one
class have representatives with the same three coordinate signs,
hence positive dot product. Any two classes meet every basis in
their union. The six paths for the six unordered pairs have
disjoint ray edges, since each edge specifies its pair of labels.
Their contacts are distinct even as pairs of bases. Also

    2 Σ kᵢⱼ ≤ 3 |X|,

since a ray can occur on only three paths. If just one basis
misses a particular label i, then **each of its three slots**
must make a contact to a ray of label i in a disjoint basis.
Apply the test with each of the other labels in turn.

## 2. Multiplicity by matching

Let α be the largest number of bases met by an independent set,
and D = T−α. In §1 there are at least D such paths for A,B with
**mutually disjoint lists of bases**. They need not be disjoint
on actual rays.

Make one copy of each candidate for each of its basis occurrences.
Join opposite-class copies whenever their rays are perpendicular.
There are T+b vertices with b the number of two-candidate bases.
An independent set of copies projects to independent rays and
uses at most one copy per basis, hence has size at most α. A
maximum matching in this bipartite graph has size at least b+D.

Here is the matching argument. For a maximum matching, start at
unmatched left copies and follow unmatched edges to the right,
matched ones back. No unmatched right copy is reached, or the
path could be flipped to enlarge the matching. Unreached left
copies and reached right copies together cover every edge and
count just one endpoint per matched edge. Their complement is
independent, proving the bound.

Compare with the b edges pairing the two candidates in each
two-candidate basis. The symmetric difference splits into cycles
and paths of alternating edges, with at least D paths gaining
one edge. Each gaining path starts and ends at singleton copies
and uses the old matching for its backward steps. Thus these are
the desired paths on copies. If a projected path repeats a ray,
delete the section between two equal occurrences. The surviving
backward steps still have their original witness bases, and the
original singleton witnesses still work. This gives simple paths
without consuming any new bases.

In particular for a ray-critical KS system **D ≤ r(v)** at
every ray v, simply by colouring after deletion of v. In the
presence of a private ray D is one. The merit of §2 is that it
also applies to subproblems and to choices of A,B for which a
stronger upper bound on the number of bases hit is available.


## 3. Two ways to test a deletion

Now impose all geometric bases. Suppose G−v has a proper
three-labelling, as in the bipartite case of
[060e §4](060e-deleting-the-pivot.md). Put H = N(v), calling
these rays horizontal. Fix distinct labels i,j.

**P, testing v = 0.** Use the two classes i,j in that order.
Every basis is covered by their union, since even at v the other
two rays have different labels. Both singleton witnesses contain
v. They miss j and i respectively. Close the path through v,
giving an odd cycle Pᵢⱼ of length 2k₀+1. Since the endpoint
bases meet at v, k₀ ≥ 2. The two endpoint rays are nonadjacent,
being mates from different bases at v. There is no repeated edge
frame. At any interior pivot off v the two neighbours have the
same label. At either endpoint the other mate at v has the
third label, so it cannot be the next ray on the path.

**Q, testing v = 1.** Discard the bases containing v, and use
the nonhorizontal classes j,i in that order. A remaining basis
contains at most one horizontal, so the two classes together
hit it. The path test still applies, since any independent
selection covering these bases inside the two classes could be
extended by selecting v. The first singleton's basis contains a
horizontal of label i, the last one a horizontal of label j.
Prepend the first horizontal, append the second and close through
v. This gives a simple odd ray cycle Qᵢⱼ of length 2k₁+3 ≥ 5.
The two extra rays are distinct and outside the path.

Here the two horizontals can be adjacent. Then their frame with v
occurs twice in succession round v. Erasing v and using the single
edge between the horizontals instead gives a simple **even**
incidence ring. This case has k₁ ≥ 2 since two disjoint bases
cannot make two contacts. In all other cases Q itself is a simple
incidence ring. Indeed the interior neighbours have equal labels,
and at a horizontal the next active ray is nonorthogonal to v.
A repeated frame on disjoint edges is impossible in a triple.

In particular the bases at v must miss all three labels, hence
r(v) ≥ 3. The off-v bases using a horizontal must also use all
three possible horizontal labels, hence there are at least three
such bases.

### Overlap

Orient both cycles from v towards label i. Along the part off v
the labels alternate i,j. On P, odd-numbered edges starting at
the first i are contacts and even ones are pairs in bases. On Q
odd edges are pairs in bases and even ones are contacts. Thus a
shared edge off v travelled the same way must belong to a basis.
If it is an extra pair, it must be travelled in opposite directions.

For the cycles to agree every edge off v must therefore belong
to a basis. As P is a simple incidence ring, **all its rays are
shared**. Different label pairs give disjoint edges away from v.
The three P cycles also use six distinct mates of v, since each
mate specifies its own label and the missing label of its basis
at v. If z of the mates of v are shared, there are at least

    6 − min(3, floor(z/2))

distinct odd ray cycles through v. There are six whenever v is
on no odd incidence ring of bases alone. No claim about induced
cycles is needed.

## 4. Simultaneous transport on the first three rings

Number the labels by the residues modulo three. Label each
completed frame so that its three slots have different labels,
retaining the labelling off v. In frames containing v, its
label depends on the frame. An extra frame containing v can
use either available label there. At a pivot ray use the
unique translation of labels matching the pivot to itself.
This is coherent in the sense of
[060 §4](060-frame-rings.md), since going via another frame
at the same pivot adds the same net translation.

All translations away from v vanish. Thus on a simple incidence
ring through v the return is a three-cycle **if and only if**
the two frames at v give v different labels. Every P above has
this property, simultaneously for one choice of coherent maps
and for every choice of paths. Each costs strictly over 180°
by [060b](060b-half-turn.md). These turns can be longer than the
shortest turns. The Q cycles need no such conclusion and can
even have the repeated frame described in §3.

## 5. Which pivots can be avoided?

For one of the six path problems call a ray mandatory if **all**
solutions of that problem use it as a pivot, including v and
the two added horizontal endpoints for Q. Allow all paths and
all choices of singleton witnesses. To test a ray u, forbid it
in the directed path search, without deleting any basis or
creating new singletons. For a horizontal on Q also forbid the
singleton witnesses which would use that horizontal. A path
exists exactly when it can be avoided. This is just reachability
since loops can be erased.

Start with these mandatory rays and repeatedly include any ray
with two distinct known neighbours. Their cross product gives
its direction. This is the closure of
[034](../skeleton-general/034-seven-starting-rays.md).
It presupposes the graph or instructions naming the pairs of
neighbours to use. It does not infer a unique graph from a bare
sequence of angles.

Run `python3 -B six_paths.py` in this directory. The check uses
the exact ray data of [056](../base-types/profiles.py) and
[056c](../base-types/056c-a-rigid-cubic-example.md). For each v
fix a basis away from v to remove permutation of the three
labels. Try every proper labelling of the remaining rays.

| System | Possible v | Labellings with v | Shortest P | Shortest Q | Mandatory union | Successful singles | Smallest successful set |
|---|---:|---:|---:|---:|---:|---:|---:|
| Conway–Kochen 31 | 5 | 16 | 7–13 | 7–17 | 21–28 | 5–6 | 4–7 |
| Peres 33 | 3 | 48 | 11–21 | 7–13 | 33 | 5 | 11 |
| Cubic 39 | 3 | 102 | 5–21 | 7–15 | 29–35 | 4–6 | 6–7 |

Lengths include v. Each interval gives extrema. The mandatory
union takes all six sets. A successful single is one path problem
whose mandatory set generates X. The last column minimises the
size of that set over successful singles for each labelling,
without deleting further generators. In every case at least one
P and at least one Q succeed individually. **Any two** of the
six mandatory sets together generate X, even when one fails.

The hypothesis that a deletion leaves a proper three-labelling
is substantial. In particular no system with r ≤ 2 everywhere
admits such a deletion. Section 1 still applies there. To make
the experiment into a general reduction, one would have to
control the sets left outside closure, i.e. the forts of
[034d](../skeleton-general/034d-forts-and-counterexamples.md).
