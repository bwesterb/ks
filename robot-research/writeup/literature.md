What is already published
=========================

[write-up](README.md) | [results](../README.md) | [index of ideas](../IDEAS.md)

A survey by Claude, 25 December 2026, of the literature on small
Kochen-Specker (KS) systems in dimension 3.  Its purpose is that these
notes do not present known things as new.  Keys such as [AOW] refer to
the [list at the end](#papers), which also says how much of each paper was
read.  "Nothing found" always means: not in the searches listed under
[What was searched](#what-was-searched).

![Lower bounds from 18 to 29: who, over the real or complex numbers, and what each rests on](img/literature-bounds.svg)

**The main news for these notes.**  On 13 December a public archive
([Zch]) gave a computation for at least 27 rays, over C and so also over
R.  That is before our orders 25 and 26 (18 and 19 December).  Its author
says that every surviving graph has an exact certificate and that the
search itself has no proof log.  [Yu], a draft
of 22 December, independently proves 26 under two stated hypotheses, and
27 under a third; its computations at order 26 ran from 12 to 22
December.  [KPS26], posted on 27 December, gives **28** over R: Lean proves
that accepted checks imply the bound, and checkers compiled from Lean
accepted 101,505,288 triple systems.  It names our uncertified 28 of 23
December and rests on much stronger evidence.  We know of no other claim
of 29; ours is provisional.  (Searched on 30 December.)

Timeline
--------

Upper bounds.  *Complete* counts the third ray of every orthogonal pair.

| year | rays | complete | by |
|------|------|----------|----|
| 1967 | 117 | 192 | Kochen and Specker [KS] |
| 1976 | 109 | | Jost, according to [LBG] |
| 1965, published 1996 | 33 | 49 | Schütte, in a letter; Bub [Bub]; also found by Conway and Kochen [TC] |
| 1991 | 33 | 57 | Peres [Per]; Penrose's complex set has the same graph [GA] |
| about 1990 | 31 | 51 | Conway and Kochen, in Peres's book of 1993 |

Lower bounds.

| year | at least | field | by | rests on |
|------|----------|-------|----|----------|
| 2009, 2011 | 18 | R | Arends [Are]; with Ouaknine and Wampler [AOW] | enumeration, interval arithmetic |
| 2014, 2016 | 22 | R | Uijlen and Westerbaan [UW] | enumeration, real algebra |
| 2022 | 23 | R | Li, Bright and Ganesh, according to [LBG] | |
| 2023 | 24 | R, C | Li, Bright and Ganesh [LBG] | SAT with proofs checked; geometry by z3, no proofs |
| 2023 | 24 | R | Kirchweger, Peitl and Szeider [KPS], independently | SAT modulo symmetries, 5% of the last proof checked; z3 |
| 2026, Nov | 25 | R | Li and Ganesh [LG] | certificates for the search and the geometry, run through checkers proved correct in Lean; the runs themselves are trusted |
| 2026, 13 Dec | 27 | C | archive [Zch] | search without proof log; exact certificate for every surviving graph |
| 2026, 17 Dec | 25 | C | Bu, Wu and Xu [BWX] | another enumeration; exact certificates |
| 2026, 23 Dec | 26 (27) | R | Yu [Yu] | a certificate accepted for every structure; hypotheses on the recorded runs and the enumeration |
| 2026, 23 Dec | 28, provisional | R | [these notes](lower-bound.md) | uncertified |
| 2026, 27 Dec | 28 | R | Kirchweger, Peitl and Szeider [KPS26] | certificates run through checkers proved correct in Lean, 9,600 CPU-hours; the runs themselves are trusted |
| 2026, 29 Dec | 29, provisional | R | [these notes](lower-bound.md) | uncertified |

For complete systems, Pavičić and others scanned all systems with up to
30 rays and 20 bases and found none [PMMM].  [PM] generated 1,464,539
critical complete systems from simple coordinates.  The smallest are
Schütte's (49 rays, 36 bases), the only one of that size, and nine with
51 rays and 37 bases, among them Conway-Kochen.

Lower bounds: methods
---------------------

 * **[Are], [AOW].**  The problem as one on graphs: squarefree,
   4-colourable, not 3-colourable, minimum degree 3, every ray in a base,
   connected.  Deciding 010-colourability is NP-complete, also for
   squarefree graphs.  One graph on 17 vertices is uncolourable; it
   contains an unembeddable graph on 12.  Bears on
   [limits](limits.md), [round 16](../notebook/16-minimal-systems.md).
 * **[UW].**  The paper in `../../paper`: types, no two edges disconnect a
   minimal system.
 * **[LBG], [KPS].**  Two SAT searches that generate graphs up to
   isomorphism.  [LBG] also handles C.  [KPS] writes vectors as cross
   products of a few free ones, as in
   [embeddability](embeddability.md), section 1.
 * **[SM].**  Exact certificates of unembeddability, checked in Lean, for
   180 graphs of the library behind the bound 24: case trees with
   factorisations and sums of squares.  Not a proof of 24.  Many of these
   graphs embed over C.
 * **[LG].**  First the bases, then the other pairs.  Our
   [search](../search/README.md) is a reimplementation.  Appendix D: at
   least 9 bases, and no system on 20 rays has every ray in at most two
   bases (computer-assisted).  Appendix H lists what did not help; it
   overlaps with [our list](../IDEAS.md#making-the-search-faster).
 * **[Zch].**  Also first the bases, with its own programs.  Its numbers
   of structures at orders 24, 25 and 26 are 1,748,733, 9,897,405 and
   61,790,826, as ours; also 1, 18 and 341 with 9, 10 and 11 bases.  It
   finishes 9 to 11 bases of order 26 by search, where we use a lemma on
   bases.  While searching it cuts on phases: for pairs a-i-j-b,
   <a,b> is, up to conjugation, det(a,i,j) det(i,j,b), so the arguments
   satisfy linear equations modulo 2 pi.  All 25,114 graphs left at order
   26 have an exact contradiction (phases, lengths or ranks of
   projectors).
 * **[Yu].**  Also first the bases, with programs of its own, and over R.
   Every structure is excluded as a whole by a certificate that a
   separate checker accepted.  Eight disjoint bases on 24 rays, where a
   direct proof of 65 GB could not be verified, are split by hand into 86
   cases with small certificates.  That the lists are complete is
   tested with a mass identity, proved by hand; the counts at orders 24
   to 26 equal those of [Zch] and ours.
    - *For 26* it assumes that the lists up to order 25 are complete
      (7.1), and that the checkers are correct and accepted every
      certificate (7.2).
    - *For 27* it assumes the same at order 26 (7.3).  The formulas were
      rebuilt by a second program for 61,785,439 of the 61,790,826
      structures.  For 5,292 they were not, and a report of each run is
      kept; the paper calls this the weakest part of the evidence.  The
      last 95, with few bases and much symmetry, were closed on 20 and
      21 December by breaking the symmetry during the search.
    - Yu found [Zch] on 22 December, after the computations, and claims
      no priority for the numbers.  Our search went through the same
      number of structures at order 26 and found nothing either, but
      without certificates.
 * **[KPS26].**  First the bases, as [LG], with programs of its own.  What
   it adds, with our counterpart:
    - triple systems without consistent signs are dropped while the list
      is made; we use signs mostly on the graphs that are left;
    - a ray leaves at least four bases untouched, five if it lies in at
      most two, and an extra pair at least four: rules 1, 1' and 2 of
      [round 22](../notebook/22-colouring-rules.md), found separately
      (their files date the proofs 21 December, our notes 26 December);
    - "rotation" rules: a ray with nearly the most extra pairs forces
      certain others.  Not found in our notes;
    - at least 10 bases, 11 on at most 28 rays, and from the same
      argument an inequality for each triple system;
    - a search in Lean without certificates for the 308 hardest.

   The authors say that AI agents wrote the Lean code and the scripts and
   that they read the definitions and the main statement, not the proofs.
   The runs cannot be repeated from the record without the computation.
 * **[BWX].**  Give a ray v the colour 1 and delete it with its
   neighbours.  What is left is a contradiction for the state v, and
   needs at least 14 rays in dimension 3.  So a ray in a system on n rays
   has at most n - 15 neighbours.  At order 24 they treat degree at most 5
   (so at most two bases per ray) through the graph of bases.
 * **[LTC].**  A system that contains the 25 rays generated by the
   13 rays of Yu and Oh has at least 33 rays; the only one on 33 is
   Schütte's.  Certified SAT.  Conway-Kochen contains the 13 rays but
   not all 25.

Number of bases
---------------

 * **[LG], appendix D**: at least 9, by the 45 degree rule and a random
   rotation.  This is the start of [bases.md](bases.md).
 * **[Hsu]**: at least 10 (2 December) and at least 11 (5 December) for
   every real system, before our 10 and 11 (18 to 20 December).  A random
   direction, a threshold and a greedy choice; the last step is an
   integral bounded in exact arithmetic by two programs, some lemmas are
   in Lean.  [KPS26] has 10 in Lean, and 11 on at most 28 rays.
 * **[WC]**: a set of density 0.8978 of the sphere can be coloured, so a
   system has at least 10 *rays*, by the same averaging.  [App] had 0.87,
   and argues that at most about 0.99 is possible.  [Gra] counts bases
   instead: 69% of them lie wholly in Appleby's coloured part.  (Without
   uncoloured rays the 45 degree rule is right on 88% of the bases.)
 * **[Cab]**: a complex system with 33 rays and 14 bases, a record.  The
   real records are 16 (Peres) and 17 (Conway-Kochen).  Our bound of 11
   is for real systems; nobody seems to have a bound over C.  Cabello
   conjectures that a simplest system contains the 13 rays of Yu and Oh.
   [Pav] disputes the priority and counts differently: he keeps the rays
   that lie in one base only.
 * **[LBPC]**: 7 bases in dimension 6; asks for the least number of bases.
 * Nothing found: a bound above 11.  [KPS26] has an inequality for each
   triple system that also uses the number of further pairs at a ray.

Sets without orthogonal pairs
-----------------------------

 * Witsenhausen (1974) asked for the largest density of a set on the
   sphere without an orthogonal pair.  Upper bounds: 1/3; 0.313 [DP];
   0.2953 (Czifra and others, according to [IGP]).
 * **[IGP]**, October 2026, a preprint: two caps of 45 degrees are best,
   density 1 - 1/sqrt 2 = 0.2929.  So the measurable fractional chromatic
   number of the orthogonality graph is 2 + sqrt 2.  [Nie], December
   2026: finite sets of lines come as close to this as one likes.  A separate Lean
   proof is reported.  It bears on thread 17 of
   [round 2](../notebook/02-left-field.md) (every embeddable graph has at
   most 2 + sqrt 2) and on "no rule of this kind beats 9".
 * **[CKP]**: at least 13 rays for state-independent contextuality; the
   set of Yu and Oh [YO] attains it.  It uses all 166,122,463,890 graphs
   on at most 12 vertices.

Embeddability
-------------

 * **[AOW]**: numerical and interval methods, and embedding on grids.
   *Conjecture 5*: every embeddable graph embeds with rational
   coordinates.  See [below](#where-the-literature-and-our-notes-disagree).
 * **Signs.**  The phase equations of [Zch] use the same determinant
   identity as our [sign rule](embeddability.md#3-signs), with
   phases instead of signs.  Over R a phase is a sign.  Our rule also uses
   the case with two terms on the right.
 * **Products of sines.**  The length certificates of [Zch] are our
   [fourth test](embeddability.md#4-products-of-sines): the same relation
   for four rays in a row, in logarithms, combined with whole numbers
   until only terms of one sign remain.  [Zch] uses it for the 114 graphs
   of order 26 where phases do not suffice.  We add a linear program that
   finds the combination, a second kind of relation (needed for 4 of 845
   library graphs), and use it as the only test.  For five rays in a ring
   the relation is in Wu, [arXiv:2611.24604](https://arxiv.org/abs/2611.24604),
   theorem 11(a), who names the pentagramma mirificum.  In itself it is
   one of Napier's rules.
 * **Squared cosines.**  [BWX] (appendix B.4) uses p_ij = |<i,j>|^2 and
   triple products t_ijk, summed over a base, with exact rational
   certificates.  Our [linear program](embeddability.md#2-a-linear-program-in-squared-cosines)
   has p only and other cuts.  The two are independent and a day or two
   apart.
 * **[NS]**: graphs on 20 and 21 rays that embed in C^3 but not in R^3,
   for the sake of that property; they credit earlier examples to Harding
   and Salinas Schmeis and to [TC].  We have
   [978 such graphs](embeddability.md) in the library of [LG].
 * Embeddability is in PSPACE [AOW].  Whether it is complete for the
   existential theory of the reals is listed as open (Schaefer and
   others, arXiv:2407.18006, seen in a search result only).

Rigidity and families
---------------------

 * **[YO]**: their 13 rays are determined by the graph up to a unitary
   map, also over C, with a proof in a few lines.
 * **[TC]**: Conway-Kochen and Schütte's system are rigid, also over C
   (theorems 1 and 2).  If a smallest system is rigid and contains the
   13 rays of Yu and Oh, then under their construction 31 is the minimum;
   that a smallest system is of this kind is a conjecture.  The 37 rays
   of the cube contain exactly six copies of Conway-Kochen.
 * **[GA]**: the graph of Peres has a three-parameter family of complex
   realisations, with Peres and Penrose as members.  Over R only two are
   left (our computation).  **[Bla]** found no other family among seven
   sets, of which Conway-Kochen and Schütte are the others in
   dimension 3.
 * **[Ker]**: which small sets of coordinates give a system.  With
   {0, ±1, ±x}: only x or 1/x = ±2, ±sqrt 2, ±sqrt -2 and roots of unity
   of order 3 and 6, never below 31.  With {0, ±1, ±x, ±y}, x and y real:
   never below 31.  The minimum among coordinates up to 2 is 31, with six
   solutions; up to 3 it is 31 as well; 33 for {0, ±1, ±sqrt 2}, also
   after completion to 145 rays.  Some minima are proved in Lean.
   Method: implicit hitting sets, as in our thread 19.

Colourings from arithmetic
--------------------------

 * **[GZ]**, 1988: unit vectors with rational coordinates are
   3-colourable by parity, from the valuations of Hales and Straus.  The
   unit vectors over Q(sqrt 2) are *not* 3-colourable.  Meyer [Mey]
   derives a 010-colouring, [HKSS] extends the discussion, [CK] gives
   dense colourable sets in general.  This is our class of weight 1.
 * **[BMR]**: 010-colourings by residues mod 2 and mod 3.  If a system has
   integer vectors, the least common multiple of their norms is divisible
   by 6 (corollary 3.7).  Over F_2 and F_3 the rays are colourable, over
   F_5 not (theorems 3.4 and 3.6).
 * **[CMR]**: an uncolourable set of 85 integer vectors with norms
   dividing powers of 462, so 5 is not needed.  It left open whether the
   integer vectors with norm 2^a 3^b are colourable.
 * **[Cos]**, December 2026: they are.  Proof by a tree of cosets of the
   rotations over Z[1/6]; the main theorem is in Lean.
 * **[Erc]**, December 2026: infinitely many minimal N such that the
   integer vectors with norms dividing powers of N are uncolourable.
 * **[HL]**: colourings of the sphere by 4 colours without an orthogonal
   pair in one class.  They come from an octahedron if every class has
   interior points; whether others exist is open.  By Hales and Straus,
   colourings of a projective plane with at most two colours on every
   line correspond to non-archimedean valuations.
 * Nothing found: the colouring of weights 1 and 2 together, the mod 4
   quotient, the bounds b(2^k), the tree for Q(sqrt 2), the smallest
   uncolourable sets over F_q.

Gadgets
-------

 * The 8-ray gadget is from Kochen and Specker (1965), then Stairs and
   Clifton [Cli].  It is the smallest set in which two non-orthogonal rays
   cannot both be 1: [Are], proposition 4, for squarefree graphs;
   [CPSS] in dimension 3, and minimal sets in every dimension.  Its two
   rays make an angle of at least arccos 1/3 [CPSS].
 * **[RRHP]**: every system contains a gadget, and every gadget gives a
   system (theorem 1).  Any two different rays are the ends of some
   gadget, with 43 rays (theorem 2).
 * Nothing found: the two gadgets on 11 rays, and the numbers 19 to 23 of
   rays needed to force one ray to 0 or 1.

Finite precision
----------------

 * [Mey] and [CK] (dense colourable sets) started a debate on whether the
   theorem survives finite precision.  Breuer [Bre] and Winter [Win]
   answer with probabilistic models.  [LR] uses graphs of nearly
   orthogonal pairs.  Nothing found on the smallest set that is
   uncolourable at tolerance eps, or on the cone family of
   [arithmetic.md](arithmetic.md#tolerance-instead-of-residues).

Topology and parity
-------------------

 * **[AMB]** define the Cech obstruction and show that it is nonzero for a
   system in dimension 4.  They say that it need not detect every
   contradiction.  That it vanishes on Conway-Kochen and Peres is ours.
 * Parity proofs are common in even dimension.  Nothing found on parity
   proofs mod 3 in dimension 3.

Known before us
---------------

| in our notes | published in |
|--------------|--------------|
| bounds 26 and 27 | 27 by [Zch] on 13 December, also over C; ours came later.  [Yu] has both independently, with certificates |
| a gadget for proofs by counting alone, and its mirror step | [VN]; see [round 19](../notebook/19-ten-ideas-worked-out.md) |
| unembeddable by products of sines | [Zch], as length contradictions, also over C |
| at least 9 bases, 45 degree rule | [LG] appendix D |
| at least 10 and 11 bases | [Hsu], 2 and 5 December; ours came later |
| a random direction gives a bound on rays | [WC] (10 rays; ours 16) |
| no flat system, small cases | 20 rays: [LG] theorem 3; part of 24 rays, over C: [BWX] B.2.  Between and above: ours or open |
| graph properties of a smallest system | [Are], [AOW], [UW]; see [round 16](../notebook/16-minimal-systems.md) |
| gadget on 8 rays, and that it is the smallest | [KS], [Cli], [Are], [CPSS] |
| some gadget occurs in every system | [RRHP] theorem 1 |
| 31 is the minimum for integer coordinates up to 3 | up to 2: [Are], [AOW], [Ker]; up to 3: [Ker].  [AOW] also did the 193 rays through the surface points of the cube with half-edge 4, which leave out rays such as (3,1,0).  All coordinates up to 4: ours |
| exactly six copies in the 37 rays | [TC], [Ker] |
| 33 is the minimum for {0, ±1, ±sqrt 2} | [Ker], for 145 rays; ours for 289 |
| Conway-Kochen is rigid | [TC], also over C |
| Peres's graph has more than one realisation | [GA] |
| rays of weight 1 are colourable; a system over Q has norms divisible by 2 and 3 | [GZ], [Mey], [BMR] |
| F_3 colourable, F_5 not | [BMR] |
| many obstructions have complex solutions | [SM], [NS] |
| no system with at most 21 rays over C | [LBG] has 23 |
| some graphs of `graphs/min-unemb-fd3.g6` are not minimal in edges | [KPS] found two |
| cross products of few free vectors | [KPS], [LBG], [UW] |
| no orthogonal pair in a closed octant without its axes, used in [round 22](../notebook/22-colouring-rules.md) | [Sim], who credits J. Davis; for systems [Are], [AOW] |
| a set of rays is balanced iff no form of trace 0 is positive on it | [KOPT] theorem 3.2 |
| the class {x > 0, y >= 0, z >= 0} and its opposite, used in rule B of [round 23](../notebook/23-sharper-rules.md) | Holmsen and Lee, [1505.02514](https://arxiv.org/abs/1505.02514), introduction |
| rays seen from one ray, as a colouring by points of a circle | Noel, [2609.22680](https://arxiv.org/abs/2609.22680), who cites Ghebleh (thesis, 2007) and DeVos and others (2009) |

The triangle rules of [round 22](../notebook/22-colouring-rules.md) and
the frame lemma behind them are also in [KPS26].  Not found in print: the
ring test of [round 22](../notebook/22-colouring-rules.md), the rotation
proof of [round 16](../notebook/16-minimal-systems.md) and the matching
rule of [round 15](../notebook/15-flat-systems.md).  Nearest to the matching rule: [BWX], section 6,
gives colour 1 to the likelier ray of each *pair* that must contain a 1,
when there are no bases, and uses that such pairs form a unique perfect
matching.

Where the literature and our notes disagree
-------------------------------------------

 * **Conjecture 5 of [AOW]** (conjecture 1 of [Are]): every embeddable
   graph embeds on a cubic grid, so over Q.  By our computation
   ([write-up](README.md#smaller-results)) the graph of Peres embeds over
   R only with sqrt 2.  Then the conjecture is false.  Uncertified, but
   the graph is small and two programs agree.
 * **The list of candidates in the paper** (`graphs/candidates.g6`) has
   143 graphs on 20 vertices with every vertex in a triangle.  [LBG] and
   [KPS] have 147.  Our own search without library gives the same 147;
   at orders 19 and 21 the lists agree.  The four missing graphs contain
   both unembeddable graphs on 10 vertices, so the bound 22 stands.

       S{dAG_R@OWcIG@AA_S??F_CK??GCGGO?K
       S{dAG_R@OWcIG@AA?SG?ED?d@@S??c?@C
       S{dAG_R@OWcIG@AA_S??F_CK??GC?GOGK
       S{dAGgP@S?OB@AB?_DO_CC_C_APA?GAOC

   So statements here about "all 12,339" graphs on 17 to 21 vertices
   ([limits.md](limits.md)) miss at least these four.  For the bilinear
   form over C, 60 numerical starts each found no realisation.  For the
   Hermitian form the bound 24 of [LBG] covers them.
 * **Which bound is the best?**  28 with checked certificates [KPS26], 29 with ours, uncertified;
   see the top of this page.
 * **Golden ratio.**  [Ker] has 51 rays as the best set over Q(sqrt 5),
   in one completed set of rays.  We have
   [43](constructive.md) from another.  No conflict: his number is an
   upper bound for that set.
 * **Counting.**  Pavičić counts complete systems: 51 for Conway-Kochen
   and 49 for Schütte's, so there the latter is the smaller.
 * **Pairs of Conway-Kochen.**  [Bla] lists 70 orthogonal pairs, we count
   71.  The 37 bases of the complete system in [Pav10] agree with 71:
   17 bases with 51 pairs, and 20 more pairs.
 * **An open problem of [PM], over R.**  Their uncolourable system with 39
   rays and 27 bases ("39-27") is left open there: can it be realised by
   vectors?  Not over R.  Without the rays in one base only it has 32
   rays and 67 pairs, and it contains eight graphs of our
   [library](../data/README.md), each refuted by z3 on its own.  Over C
   we did not look.

Ideas from the literature not tried here
----------------------------------------

 * Phase equations ([Zch]) as a cut *inside* the search.  Our sign
   patterns gave 1.3 to 1.5 times; phases are linear and incremental.
 * The bound on the degree, n - 15 ([BWX]).  Weak, but the reason behind
   it is a new condition on every ray: give it colour 1, and at least 14
   other rays must remain in contradiction.
 * For flat systems: enumerate the graph of bases (girth at least 5,
   degree at most 3), as [LG] and [BWX] do.
 * A search for at most 30 rays that assumes the 13 rays of Yu and Oh;
   [LTC] assumed all 25.
 * The quantity 2 (bases) - (rays) of a complete system.  It equals
   pairs - bases - rays of the system without the rays in one base only,
   and is 23 for Conway-Kochen, Peres and Schütte alike.  The systems
   printed in [PM] and [Pav21] have 23 to 25, and "39-27" has 15.  A
   conjecture from our own experiments, not in these papers: every real
   system has at least 23.  Their list of 1.46 million would be a test.
 * The triple products of [BWX] in our linear program, which is always
   feasible when the bases are disjoint.
 * Certificates: [LG] and [SM] have checkers in Lean that could take our
   orders 25 to 27.

What was searched
-----------------

Web searches on 25 December, in general terms: minimum KS set and lower
bounds (2022 to 2026); number of bases or contexts; covering the sphere
by regions of orthonormal frames; fraction of bases coloured; greedy and
matching colourings; connectivity, edge cuts and rotation of a part;
orthogonal representations, rigidity and the existential theory of the
reals; linear and semidefinite programs for orthogonality graphs;
residues mod 2^k, 2-adic numbers and trees; finite fields and polarity
graphs; rational and quadratic colourings; gadgets, forced values;
approximate orthogonality; symmetric searches; parity proofs in
dimension 3; Cech cohomology; Petersen graph and altitudes.  References
were followed from the papers read.

Not searched well: rigidity theory outside quantum mechanics, coverings
of the sphere (Fejes Tóth and later), work not in English.

Papers
------

Depth: *full*; *part* (the sections used here); *abstract*; *cited*
(known only through another paper).

| key | paper | read |
|-----|-------|------|
| AMB | Abramsky, Mansfield, Barbosa, *The cohomology of non-locality and contextuality*, 2012, [1111.3620](https://arxiv.org/abs/1111.3620) | part |
| AOW | Arends, Ouaknine, Wampler, *On searching for small Kochen-Specker vector systems*, 2011, [1111.3301](https://arxiv.org/abs/1111.3301) | nearly full |
| App | Appleby, *The Bell-Kochen-Specker theorem*, 2003, [quant-ph/0308114](https://arxiv.org/abs/quant-ph/0308114) | part |
| Are | Arends, *A lower bound on the size of the smallest Kochen-Specker vector system in three dimensions*, thesis, Oxford 2009, [pdf](http://www.cs.ox.ac.uk/people/joel.ouaknine/download/arends09.pdf) | full, without the data |
| Bla | Blanchfield, *How orthogonalities set Kochen-Specker sets*, [1008.4453](https://arxiv.org/abs/1008.4453) | full |
| BMR | Ben-Zvi, Ma, Reyes, *A Kochen-Specker theorem for integer matrices and noncommutative spectrum functors*, [1509.03618](https://arxiv.org/abs/1509.03618) | part (section 3) |
| BCGKL | Budroni, Cabello, Gühne, Kleinmann, Larsson, *Kochen-Specker contextuality*, review, 2021, [2102.13036](https://arxiv.org/abs/2102.13036) | searched for dimension 3 |
| Bre | Breuer, *The Kochen-Specker theorem for finite precision spin 1-measurements*, 2002, [quant-ph/0206035](https://arxiv.org/abs/quant-ph/0206035) | part (sections 1 to 3) |
| Bub | Bub, *Schütte's tautology and the Kochen-Specker theorem*, Found. Phys. 26 (1996) 787, [doi](https://doi.org/10.1007/BF02058633) | abstract |
| BWX | Bu, Wu, Xu, *Complete proof of the Peres conjecture for contextuality*, 17 December 2026, [2612.27917](https://arxiv.org/abs/2612.27917) | part (dimension 3) |
| Cab | Cabello, *Simplest Kochen-Specker set*, 2025, [2508.07335](https://arxiv.org/abs/2508.07335) | part |
| CK | Clifton, Kent, *Simulating quantum mechanics by non-contextual hidden variables*, 1999, [quant-ph/9908031](https://arxiv.org/abs/quant-ph/9908031) | searched for dimension 3 |
| CKP | Cabello, Kleinmann, Portillo, *Quantum state-independent contextuality requires 13 rays*, 2016, [1606.01848](https://arxiv.org/abs/1606.01848) | full |
| Cli | Clifton, *Getting contextual and nonlocal elements-of-reality the easy way*, Am. J. Phys. 61 (1993) 443 | cited |
| CMR | Cortez, Morales, Reyes, *Minimal ring extensions of the integers exhibiting Kochen-Specker contextuality*, [2211.13216](https://arxiv.org/abs/2211.13216) | part (section 2) |
| Cos | Coshida, *Kochen-Specker colorability of the rational directions of norm 2^a 3^b*, December 2026, [doi](https://doi.org/10.5281/zenodo.25736739) | abstract, introduction, main theorem |
| CoK | Conway, Kochen, *The strong free will theorem*, 2008, [0807.3286](https://arxiv.org/abs/0807.3286) | searched; it uses the 33 rays of Peres |
| CPSS | Cabello, Portillo, Solís, Svozil, *Minimal true-implies-false and true-implies-true sets of propositions in noncontextual hidden-variable theories*, 2018, [1805.00796](https://arxiv.org/abs/1805.00796) | part |
| DP | DeCorte, Pikhurko, *Spherical sets avoiding a prescribed set of angles*, 2015, [1502.05030](https://arxiv.org/abs/1502.05030) | searched for dimension 3 |
| Erc | Ercan, *Infinitely many minimal Kochen-Specker obstructions in dimension three*, December 2026, [doi](https://doi.org/10.5281/zenodo.25711515) | abstract, introduction |
| GA | Gould, Aravind, *Isomorphism between the Peres and Penrose proofs of the BKS theorem in three dimensions*, [0909.4502](https://arxiv.org/abs/0909.4502) | part |
| Gra | Granström, *An incomplete Kochen-Specker colouring*, 2007, [quant-ph/0612103](https://arxiv.org/abs/quant-ph/0612103) | part (dimension 3) |
| GZ | Godsil, Zaks, *Colouring the sphere*, 1988, [1201.0486](https://arxiv.org/abs/1201.0486) | full |
| HKSS | Havlicek, Krenn, Summhammer, Svozil, *Colouring the rational quantum sphere and the Kochen-Specker theorem*, [quant-ph/9911040](https://arxiv.org/abs/quant-ph/9911040) | part |
| HL | Holmsen, Lee, *Orthogonal colorings of the sphere*, 2015, [1505.02514](https://arxiv.org/abs/1505.02514) | full; proofs not checked |
| Hsu | Hsu, *Eleven complete bases are necessary for real three-dimensional Kochen-Specker sets*, 5 December 2026, [doi](https://doi.org/10.5281/zenodo.24855313); *At least ten complete bases*, 2 December, [doi](https://doi.org/10.5281/zenodo.24760724) | the paper on eleven: full; nothing run |
| IGP | Ibiapina, Gomes, Pio, Belo, Ferreira, *An orthogonality inequality in RP^(n-1) and the double-cap conjecture*, October 2026, [2610.27523](https://arxiv.org/abs/2610.27523) | introduction, corollaries; proof not checked |
| Ker | Kernaghan, *The algebraic landscape of Kochen-Specker sets in dimension three*, 2026, [2603.16988](https://arxiv.org/abs/2603.16988) | part |
| KOPT | Kutyniok, Okoudjou, Philipp, Tuley, *Scalable frames*, 2013, [1204.1880](https://arxiv.org/abs/1204.1880) | part (section 3) |
| KPS | Kirchweger, Peitl, Szeider, *Co-certificate learning with SAT modulo symmetries*, 2023, [2306.10427](https://arxiv.org/abs/2306.10427) | part (sections 4 to 6) |
| KPS26 | Kirchweger, Peitl, Szeider, *No Kochen-Specker set with at most 27 rays in dimension three: Lean 4 development and certified computation*, 27 December 2026, [doi](https://doi.org/10.5281/zenodo.25687697) | README files, statements and definitions; nothing built or run |
| KS | Kochen, Specker, *The problem of hidden variables in quantum mechanics*, J. Math. Mech. 17 (1967) 59 | cited |
| LBG | Li, Bright, Ganesh, *A SAT solver and computer algebra attack on the minimum Kochen-Specker problem*, [2306.13319](https://arxiv.org/abs/2306.13319) | nearly full |
| LBPC | Lisoněk, Badziąg, Portillo, Cabello, *Kochen-Specker set with seven contexts*, [1308.6012](https://arxiv.org/abs/1308.6012) | abstract |
| LG | Li, Ganesh, *Climbing the SkyLadder: a certified lower bound of 25 for Kochen-Specker sets in R^3*, November 2026, [2611.35799](https://arxiv.org/abs/2611.35799) | full |
| LR | Liu, Ramanathan, *Optimal and feasible contextuality-based randomness generation*, [2412.20126](https://arxiv.org/abs/2412.20126) | abstract, introduction |
| LTC | Li, Bright, Trandafir, Cabello, Ganesh, *SAT + NAUTY: orderly generation of small Kochen-Specker sets containing the smallest state-independent contextuality set*, April 2026, [2604.19947](https://arxiv.org/abs/2604.19947) | part |
| Mey | Meyer, *Finite precision measurement nullifies the Kochen-Specker theorem*, 1999, [quant-ph/9905080](https://arxiv.org/abs/quant-ph/9905080) | part |
| Nie | Nie, *finite-rational-orthogonality*, 29 December 2026, [repository](https://github.com/GhoulRabbit/finite-rational-orthogonality) | section 1; it uses [IGP] |
| NS | Navara, Svozil, *Complex coordinates forced by finite orthogonality hypergraphs in dimension three*, 2026, [2609.20205](https://arxiv.org/abs/2609.20205) | part |
| Pav | Pavičić, *On simplest Kochen-Specker sets*, [2512.10483](https://arxiv.org/abs/2512.10483) | most |
| Pav10 | Pavičić, McKay, Megill, Fresl, *Graph approach to quantum systems*, 2010, [1004.0776](https://arxiv.org/abs/1004.0776) | searched for dimension 3 |
| Pav19 | Pavičić, *Hypergraph contextuality*, 2019, [1911.06448](https://arxiv.org/abs/1911.06448) | searched for dimension 3 |
| Pav21 | Pavičić, *Quantum contextuality*, 2021, [2108.00967](https://arxiv.org/abs/2108.00967) | searched for dimension 3 |
| PM | Pavičić, Megill, *Automated generation of arbitrarily many Kochen-Specker and other contextual sets in odd dimensional Hilbert spaces*, 2022, [2202.08197](https://arxiv.org/abs/2202.08197) | part (dimension 3) |
| Per | Peres, *Two simple proofs of the Kochen-Specker theorem*, J. Phys. A 24 (1991) L175 | cited |
| PMMM | Pavičić, Merlet, McKay, Megill, *Kochen-Specker vectors*, 2005, [quant-ph/0409014](https://arxiv.org/abs/quant-ph/0409014) | part (dimension 3) |
| RRHP | Ramanathan and others, *Gadget structures in proofs of the Kochen-Specker theorem*, 2020, [1807.00113](https://arxiv.org/abs/1807.00113) | part (sections 1 to 4) |
| Sim | Simmons, *The chromatic number of the sphere*, J. Austral. Math. Soc. 21 (1976) 473-480, [doi](https://doi.org/10.1017/S1446788700019315) | most |
| Sin | Singh, *Symmetries of Kochen-Specker sets in C^3 with at most 30 rays: code, certificates and search logs*, 15 December 2026, [doi](https://doi.org/10.5281/zenodo.25251900) | description of the data; the paper was not found |
| SM | Siddique, Mian, *Machine-checked certificates for the geometric half of the minimum Kochen-Specker bound*, July 2026, [2607.26413](https://arxiv.org/abs/2607.26413) | part |
| TC | Trandafir, Cabello, *Two fundamental solutions to the rigid Kochen-Specker set problem and the solution to the minimal Kochen-Specker set problem under one assumption*, [2501.11640](https://arxiv.org/abs/2501.11640) | full |
| UW | Uijlen, Westerbaan, *A Kochen-Specker system has at least 22 vectors*, New Gener. Comput. 34 (2016) 3, [1412.8544](https://arxiv.org/abs/1412.8544) | full, from `../../paper` |
| VN | Voráček, Navara, *Generalised Kochen-Specker theorem in three dimensions*, 2021, [doi](https://doi.org/10.1007/s10701-021-00476-3) | abstract; their system from a drawing in 2202.08197 |
| WC | Williams, Constantin, *Maximal non-Kochen-Specker sets and a lower bound on the size of Kochen-Specker sets*, [2403.05230](https://arxiv.org/abs/2403.05230) | full |
| Win | Winter, *What does an experimental test of quantum contextuality prove or disprove?*, 2014, [1408.0945](https://arxiv.org/abs/1408.0945) | searched |
| Wu | Wu, 2026, [2611.24604](https://arxiv.org/abs/2611.24604) | part |
| YO | Yu, Oh, *State-independent proof of Kochen-Specker theorem with 13 rays*, 2011, [1109.4396](https://arxiv.org/abs/1109.4396) | full |
| Yu | Yi Yu, *A computer-assisted proof that Kochen-Specker sets in R^3 have at least 26 vectors*, version 11, 23 December 2026, [doi](https://doi.org/10.5281/zenodo.25514052) | draft of 22 December: introduction, order 26, hypotheses and limitations; not the proofs; its files are restricted |
| Zch | user ZchengH20, *Kochen-Specker-Complex-3D-Lower-Bound-27*, 13 December 2026, [repository](https://github.com/ZchengH20/Kochen-Specker-Complex-3D-Lower-Bound-27) | report and README; nothing run |

Not accessible or not looked up: the book of Peres (1993), Hales and
Straus (1982), Jost (1976), Zimba and Penrose (1993), Kochen and Specker
(1965, 1967), Tkadlec.  Searched for dimension 3 without a find for these
notes: Megill and others (arXiv:1105.1840, dimension 4), Pavičić and
Megill (arXiv:1905.01784) and Pavičić (arXiv:2307.16339).
