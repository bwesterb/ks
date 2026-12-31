# Prescribing any pole after two further bases

**Theorem, computer-assisted.** Start with seven pairwise
disjoint real orthonormal bases all in contact. Require the
four transverse bases too. Add **two arbitrary bases** and
prescribe **any ray v at one**, even externally. There is a
colouring hitting every required basis and selecting at most
one ray of every perpendicular pair.

In particular, nine listed bases forbidding v at one cannot
contain a complete seven on disjoint bases. This holds even
when some perpendicular triples are unlisted. Also, in any
family with at most thirteen geometric bases containing a
complete seven, each covered ray can take either value. To give a covered ray value zero
one can prescribe any mate at one.

The method is a two-basis extension test with the pole kept
as a geometric constraint. It uses the geometry and palette
of [056bp23](056bp23-seven-with-all-contacts.md) and
[056bp24](056bp24-seven-and-three.md).

## 1. Old colours and supports

Start with the 24 valid colours on the old 21 rays. Write
t for the set of old rays perpendicular to v. There are
118 possible marks t, the empty set, 21 singletons and 96
supports of normals to old pairs. Keep the colours avoiding
t. If v is itself old these already select v.

The order-three permutation in
[seven_prescribed.py](seven_prescribed.py) reduces the marks
to eight cases with |t| ≤ 1 and 32 with |t| ≥ 2. The checker
verifies the squared Gram entries and sign choices giving
equality of normalized Gram matrices. Thus the permutation
acts by a real projective isometry. It also permutes the
palette.

If |t| ≥ 2 the pole is fixed. Include v in the old set A
when new and in every retained colour. If |t| ≤ 1 keep
A at 21 rays and deal with v separately. Call this latter
case sparse. In either case all rays in A are determined
individually by their supports in A. For the appended pole
this follows from |t| ≥ 2.

Form possible triples of supports of a further basis F,
as in 056bp24 §1, now relative to A. If one slot p has
two or more marks it is a known normal. Any further
mark distinct from p at another slot determines the whole
basis. With no such mark, the other slots have empty
supports or both have support {p} when p is old. When
every support has size at most one, the nonempty targets
are distinct and pairwise nonperpendicular. Otherwise a
slot must be old by uniqueness of a common normal.

A slot is available for a colour if that colour avoids its
support. In the sparse case also consider deleting one
slot of F perpendicular to v. Keep the option of no deletion.
If F itself contains v, it is resolved by v and can be
omitted. With one unresolved basis repeat it. With none,
any retained colour works. Thus in an unresolved basis
only one slot can be perpendicular to v.
A deletion of an old slot is unnecessary since the old
colours already avoid t. If F contains an old member of
t, there cannot be another deletion. Also a new deleted
slot cannot be perpendicular to an old ray perpendicular
to a member of t, since that would give a square through v.

## 2. A necessary cover of the colours

An available old slot is always already selected, so it
resolves F without conflict. If v is in the enlarged A,
this convention applies to it too. For each further
basis take

* D, the colours with no available slot,
* Uⱼ, the colours with only slot j available, provided
  slot j is outside A.

If neither of F,G has empty domain for a given colour,
failure requires the two domains to be singletons conflicting
with one another. Indeed for disjoint bases there is at most
one contact. Intersecting bases can ignore their conflict
by 056bp24 §2, since replacing a choice by an available
common slot preserves compatibility with A and v.

Therefore failure for every colour needs, for some j,k,

    D(F) ∪ D(G) ∪ (Uⱼ(F) ∩ Uₖ(G)) = all retained colours.

Allow empty U when needed. For m colours the sum of the
two prices 2|D| + |U| must reach 2m. Try all pairs
reaching this price in decreasing order, including repeated
support triples. If the empty domains do not cover by
themselves, we need a contact between new slots j,k of
disjoint bases. Omit a proposed contact if some old
perpendicular of j is perpendicular to an old perpendicular
of k, again by the square rule.

## 3. Testing the geometry of a surviving cover

Use the following distinction for each support triple.

* A **fixed** triple gives a finite list of possible bases.
  This applies to the known normal and further mark above.
  It also applies when all three supports are singletons.
  In that case use the quadratic of
  [056bp26 §3](056bp26-five-by-adaptive-colours.md) including
  its projective root at infinity when appropriate. Keep
  all listed roots even if more contacts would be forced.
* All remaining triples are called **flexible**.

All cross products below mean common normals, using metric
coordinates as in 056bp26. Calculations are exact in the
cubic field, with at most one square root for a given
fixed basis.

For a pair of fixed bases, first use the following test
in sparse cases with t = {b}. If slots q,s are deleted,
the three rays q,s,b are perpendicular to v and hence
coplanar. Check this by a determinant. After this test
the empty domains alone never cover all colours, including
in cases with a flexible triple. For two fixed bases it
remains to check that slots j,k are actually perpendicular.
This rules out every remaining pair of fixed bases.

Here and below when testing directions from different
fields, approximate unit Euclidean representatives by
truncating each absolute coordinate at scale Q = 10⁷ with
exact signs, as in 056bp26. In integer units all lengths
are at most Q and vector errors at most 2. Consequently
dot products have errors at most 4Q and determinants at
most 6Q² by replacing one vector at a time. Use 8Q² for
the determinant test.

### A necessary inequality for three marks

Suppose unit targets a,b,c have perpendiculars in three
different slots of an orthonormal basis. With X,Y,Z the
absolute pairwise dot products, necessarily

    X² + Y² + Z² + 2XYZ ≤ 1.                                 (1)

Indeed write the targets in this basis as (0,u,v),
(w,0,x),(y,z,0). Then 1−X²−Y²−Z² equals
u²x²y²+v²w²z², at least 2XYZ. Use the rounded absolute
dot products less 4Q, clipped at zero, and divide by Q²
to obtain lower bounds for the left side.

### One fixed and one flexible triple

Let F be fixed with clash slot x and G flexible with
clash slot y.

When |t| ≥ 2, all remaining G have empty support at y
and singleton marks at their other two slots. Those two
marks and x violate (1).

In the sparse cases still under consideration the checker
finds t = {b} and deleted slots q in F and s in G. The
pole must be the common normal of q and b. They are
distinct since q is new. Let z be the third slot of G.
There are four possibilities checked in order.

1. If z has at least two marks, determine z from these
   and then y from x,z.
2. Otherwise, if y has a mark, determine y from x and
   this mark. There is then one mark at z. Determine z
   from y and that mark.

In either case s is normal to y,z. It fails the required
perpendicularity to v.

3. When y is unmarked and s is marked, determine s from
   v and that mark, then y from x,s. The remaining z must
   be normal to y,s and fails its specified mark.
4. When y and s are both unmarked, the single mark at z
   with x and v violates (1).

All these determinations are necessary under disjointness.
The nonzero dot products in steps 1 to 3 also certify the
nonzero cross products used to derive them.

### Two flexible triples

In sparse cases every remaining pair has a common support
of size at least two. This fixes a common slot, contradicting
the required disjointness.

For |t| ≥ 2 there is just one remaining pair, with

    t = {1,11,19},       S(F) = S(G) = (∅,{10},{21}).

Here 21 is the appended v. The clash must use the unmarked
slot in each basis. For a unit representative w of old
ray 10 and either such slot x, expansion in its basis gives

    v·w = (v·x)(x·w).

But |v·w|² > 1/2 by exact substitution. Both proposed
clash slots have squared projection on v greater than 1/2,
so they cannot be perpendicular.

## 4. Verification

Run the [checker](seven_prescribed.py) in this directory.

    python3 -B seven_prescribed.py

The columns are representative marks, records with a
specified singleton slot or empty singleton mask, pairs
reaching the price, passes of the cover and square tests,
pairs with roots counted, exclusions by coplanarity,
pairs with one flexible triple, and pairs with two.

    8 71314 1245293 4742 4224 3947 243 3
    32 66109 70677 5514 872 0 35 1
