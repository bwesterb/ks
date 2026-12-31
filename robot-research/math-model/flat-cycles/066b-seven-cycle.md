# A seven-cycle and five loose bases require twenty-six extra pairs

**Theorem, computer-assisted.** Suppose a family of 29 distinct
real rays is covered by twelve listed orthogonal triples. Impose
all perpendicular pairs and exactly one selection per listed
triple. Assume ray-critical uncolourability. If the list is
[flat12 line 17](../flat-data/flat12.txt#L17), then at least **26**
perpendicular pairs lie outside the listed bases.

**Corollary.** For **every** ray-critical uncolourable flat
twelve-base list covering 29 rays, **either** some base consists
of three centres **or** there are at least 26 extra perpendicular
pairs, hence at least 62 perpendicular pairs in all.

Indeed suppose each base has at least one private ray. Then
the graph on bases meeting at centres has seven edges, maximum
degree two and girth at least five. The only lines of flat12 of
this form with a bound below 26 from
[056r](../base-types/056r-blocked-candidates.md) are 5,8,17.
A five-cycle and a path of length two or a six-cycle and an
edge are covered by [066](066-two-short-cycles.md).
The seven-cycle is the last possibility. To verify the short
list, run this Python fragment here.

    from heptagon import b
    assert [i for i,h in enumerate(b.family(29),1)
            if max(map(len,h)) <= 2 and
            next(b.allowed(29,h,True))[0] < 26] == [5,8,17]

## 1. Separating the ring

The ring triples are

    {xᵢ,xᵢ₊₁,fᵢ},       i modulo 7,

and the five remaining triples are disjoint from everything else.
The xᵢ are the centres. The fᵢ and the fifteen loose slots are
private. Call a perpendicular pair outside the listed bases
an extra pair and a pair between ring and loose rays a crossing.

By [056t](../base-types/056t-twenty-five-extra-pairs.md) it
suffices to exclude exactly 25 extra pairs. Use the same
degree bounds as 066 §2. There are sixteen possibilities
for the sorted centre extra degrees and total private excess
H over extra degree two. Each has H ≤ 1 and at most three
private deficits, meaning extra degree one.

For each labelled assignment of the centre degrees distribute the
deficits among the fᵢ and the loose slots. On each fᵢ a deficit
saves 132027 and 156031 in the two savings tables of
[046f](../winner-backup/046f-both-mates-and-high-rays.md),
respectively. Recompute the two tests with these exact savings
and the minimum possible savings for the loose deficits. If H
is one, put the excess on any fᵢ without a deficit or allow it
on the loose side. This leaves 4489 rows specifying the fourteen
extra degrees on the ring and the excess h on the loose side.

### Internal pairs

Among ring rays the only available extra pairs are

    xᵢ ⟂ fᵢ₊₃,       fᵢ ⟂ fᵢ₊₃.

The other pairs either occur in the seven triples or would
complete a four-cycle. Add any subset of these fourteen pairs
still free of four-cycles. This gives 211 labelled graphs.
Keep the least edge mask under the fourteen rotations and
reflections, then minimise the degree row under the remaining
automorphisms from this group.

For each ring ray subtract its internal extra neighbours from
its assigned extra degree to obtain its crossing capacity.
Require the number of loose extra pairs

    u = 25 − number of internal ring extras − sum of capacities

to be in [0,10], since two disjoint bases allow at most one
perpendicular contact.

### Necessary conditions on a ring selection

Take any independent selection S meeting all seven ring triples.
The loose slots adjacent to S must meet every independent
transversal of the loose triples. Otherwise the two selections
together give a colouring. This needs

* at least three loose slots, and
* at least two distinct members of S sending crossings.

Indeed if at most two slots suffice, prescribe their common
normal on the loose triples by
[027c](../zero-arcs/027c-nine-required.md), taking any normal
for just one slot. If one sender suffices prescribe that ray
itself on the loose triples. Apply these tests to the total
capacity and number of positive capacities in S. There are
29 selections before adding internal extras. We obtain 21371
capacity rows over all internal graphs.

## 2. Minimal blocking sets and crossings

Use [056w §5](../base-types/056w-twenty-seven-extra-pairs.md)
to generate the loose graphs at each h. To reuse its six-base
generator add an isolated dummy base and keep only outputs
whose first base is isolated. The canonical adjacency key
places an isolated base first whenever one exists. Then delete
that base. This covers all five-base graphs up to relabelling.
We allow triangles outside the listed triples.

For each loose graph compute a table on all 2¹⁵ subsets of
slots. For every independent transversal mark the complement
of that transversal. Close these marks downward one bit at
a time. Thus the unmarked subsets are precisely the sets
meeting every independent transversal. Keep all inclusion-minimal
unmarked sets T. Omit a T if its slots could not receive one
crossing each within the excess budget h. This test counts one
unit for each slot already at extra degree two and rejects a
slot already at three. No bound on |T| beyond the fifteen slots
is needed.

Pair the graph with each capacity row for the same h,u.
Use the crossing branch of 056w with these changes.

* Require **every** independent ring selection S to hit one
  of the minimal blocking sets. Restrict its size only to the
  capacity sum in S. As in 056w, a set of size below three
  cannot occur in a realisation.
* Choose an unmet S with few extensions. For each eligible
  blocking set assign a crossing from S to every missing
  slot, testing capacities, remaining loose excess and
  square-freeness after each addition. When a blocking set
  is a whole base, its missing slots need that many distinct
  senders still available. Keep the 056w tests that every
  ring ray can reach its capacity and every loose slot can
  reach extra degree one.
* Once all selections are blocked, apply the
  [squared-cosine interval checker](../squared_intervals.hpp)
  at depth two, retrying any unresolved graph at depth eight.
  Every actual completion would realise even this partial graph.
  All partial graphs are refuted.

The branching score is a sum over minimal sets of products
over missing slots of the number of possible senders, at most
2¹⁵·7¹⁵ and stored in 64 bits. The score selects the next row.
A positive score never eliminates a branch on its own.

## 3. Reproduction

Run in this directory with assertions enabled.

    g++ -std=c++20 -O3 -march=native heptagon.cpp -o /tmp/ks-heptagon
    python3 -B heptagon.py > /tmp/ks-heptagon.rows
    /tmp/ks-heptagon < /tmp/ks-heptagon.rows

The [degree script](heptagon.py) uses the [066 verifier](ring_angle.py).
The [crossing search](heptagon.cpp) uses the loose generator
of 056w. The counts include repeated search nodes and interval tests.

| h | Loose graphs | Capacity rows tried | Nodes | Interval refutations | Needed depth eight retry |
|---:|---:|---:|---:|---:|---:|
| 0 | 1634 | 6,808,871 | 918,797,112 | 10,370,156 | 0 |
| 1 | 2654 | 581,450 | 281,512,393 | 2,904,801 | 0 |
