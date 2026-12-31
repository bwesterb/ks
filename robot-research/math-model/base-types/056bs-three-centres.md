# A sharp three-centre obstruction to 000

Consider distinct real rays in dimension three. Fix three
pairwise nonorthogonal rays X,Y,Z, called centres. Require all
perpendicular pairs and a list of distinct bases, **each
containing a centre**. A centre and all the bases through
it form a star. The stars may intersect.

**Theorem.** Forbidding X = Y = Z = 0 needs at least **six
bases and fifteen rays**. At the minimum order the three stars
are disjoint, with exactly two bases each, and at least seven
perpendicular pairs outside the bases. All three costs are
attained together. The example has precisely the six geometric
bases and realises all seven other bit patterns at X,Y,Z.

The lower bounds are by hand. A small rational interval check
verifies the coordinates of the example. The lower bounds here
concern systems covered by three stars in the stated sense.

## 1. At least two bases per centre

With the centres zero, each basis asks us to select one of
its other two rays, the leaves. First consider just the stars
at X and Y. They may share their common normal H as a leaf.
If so, set aside the two pairs containing H. Their other
leaves U,V respectively lie in the plane of X and Y, with
|U·V| = |X·Y| > 0 for unit representatives. None of H,U,V
is perpendicular to any remaining leaf in the two stars.
For instance in the plane Y⊥ the only ray perpendicular
to U is H.

A choice between H and both U,V therefore takes care of
these pairs independently. Even a prescribed outside ray
f distinct from X,Y can be accommodated here. If it hits
H, it misses U,V, and otherwise H is available. If f itself
is a member of these pairs, just use its corresponding choice.

The remaining disjoint stars admit both centres zero by
[056br §1](056br-two-stars.md). This works also with one
of their own leaves prescribed, since one initial choice in
a path or cycle is always possible. If one star is empty
each pair at the other can be solved independently.

Thus if Z has no basis, all three zeros are possible. If Z
has just one basis, try either of its two leaves. If one
is already a leaf at X or Y, the preceding argument gives
a solution. Otherwise these two perpendicular choices are
external to the two disjoint stars. By 056br at least one
works. Restore the set-aside pairs as above.

It follows that each centre needs at least two bases.

## 2. Intersections and contacts between two stars

Each pair of centres shares at most one leaf, their common
normal. Suppose the X,Y stars have a,b bases respectively.
Count **slot contacts** between them, meaning perpendicular
leaves at occurrences in disjoint original bases.

* If the stars intersect, only the a−1 and b−1 other bases
  can contribute, by the observation on H,U,V. The contacts
  between their leaves form a matching by uniqueness of the
  common perpendicular. Thus at (a,b) = (2,2) there is at most
  one contact, by uniqueness of a contact between two disjoint
  bases. At (2,3) there are at most two.
* For disjoint stars at (2,2) there are at most **three**
  contacts. Otherwise there is a cycle of four pairs as in
  056br §1. Follow the implications once around this cycle,
  choosing the leaf pointing along its first edge. The choice
  returns to itself. In the coordinates of 056br §2 this
  means that cH+sU is proportional to cH+p⁴sU, where
  0 < p = |X·Y| < 1 and U is a unit vector in X⊥ orthogonal
  to H. Thus c or s is zero. But a pair containing H cannot
  participate in such a cycle. Its only possible counterparts
  across the two stars would require a pair containing H
  there too.

We may try one leaf at each basis independently, imposing
just the slot contacts. Indeed use
[056al §1](056al-splitting-repeated-slots.md) on the eligible
leaves. The incidence argument there works with arbitrary
excluded slots. A simple cycle of bases through distinct
shared leaves could have at most three bases since there are
at most three shared leaves. Two bases cannot share two
leaves, and three bases meeting cyclically at three distinct
leaves would all be the basis on those leaves. So there is
no such cycle.

For clarity, whenever two chosen leaves are perpendicular,
every pair of bases at which they were chosen intersect.
The intersection must be one of the chosen leaves. This
implies one of them occurs in every basis won by the other.
Draw an arrow from the former to the latter. An arrow cycle
would give a cycle of bases through distinct leaves. Choose
a leaf with no incoming arrows, retain it and remove it and
its out-neighbours. Their bases are all hit. Iteration gives
a genuine independent selection hitting every basis.

## 3. Six bases require disjoint stars

At six bases each centre occurs twice. Every leaf occurrence
needs a slot contact. Indeed after deleting its basis, §1
permits three zeros, hence a formal choice everywhere else.
A contact-free occurrence would finish that choice. With
exactly six contacts every occurrence has just one. Then
the graph on pairs with edges for contacts consists of
cycles, each solvable by choosing consistently around it.
So at least seven contacts are needed.

Suppose two stars intersect. By §2 the three contact counts
are at most 1,3,3. We need equality, so only one intersection
is possible. Take it between X and Y, with pairs (H,U),(H,V).
Write (a,a′),(b,b′) for their other pairs, with a ⊥ b.

Since both occurrences of H need a contact, it hits a leaf e
in one Z pair (e,e′). The leaves U,V must each hit a member
of the other Z pair (l,r), by uniqueness between disjoint
bases. Their hits are distinct, since their only common
perpendicular is H. Thus take U ⊥ l and V ⊥ r.

There is just one further contact from each of the X,Y
stars into the Z star. These contacts must be at a′ and b′.
Both must hit e′. For example, if a′ misses e′, choose
H, e′, a′, b. The leaf b has no contact to l,r, and a′
can hit at most one, so the final pair can also be met.
This contradicts failure at 000.

Here is the geometric obstruction. Use unit representatives
throughout and write P for projection onto Z⊥. As U,V hit
different slots at (l,r), the two projections PU,PV
are orthogonal. Thus

    U·V = (U·Z)(V·Z).

Moreover H is in the plane of Z,e′, since H ⊥ e. Put
c = H·Z and s = H·e′. Then s ≠ 0, and H = cZ + s e′.
The two slots a,b lie along the projections of e′ onto
X⊥,Y⊥ since a′,b′ both hit e′. Using orthonormal pairs
H,U and H,V for these planes, the inner product of the
projections is

    s² + (e′·U)(e′·V)(U·V)
      = s² + c²(U·V)²/s² > 0.

This contradicts a ⊥ b. Thus at six bases the three stars
are disjoint. They have fifteen rays, and the seven required
slot contacts are now distinct extra pairs.

## 4. More bases cannot save rays

With T bases the centres and their leaves account for at
least 3+2T−3 = 2T distinct rays. Every pair of centres can
save at most one ray by a common leaf. Only T = 7 needs
attention, with centre multiplicities 2,2,3.

In fact the order must then be at least sixteen. Otherwise
at least two pairs of stars intersect. Write X,Y for the two
centres of multiplicity two and Z for the third. If the seven bases are all essential for
forbidding 000, at least eight slot contacts are needed as
in §3. Yet the three counts for XY, XZ, YZ are bounded by
3,4,4 for disjoint stars by §2 and the matching property.
Each intersection reduces the corresponding bound by two,
leaving at most seven.

If a basis is redundant, deleting it leaves six disjoint
star bases as in §3. The deleted basis is through Z, and
the order is exactly fifteen. Its two leaves already occur
among the old bases. They must be the common normals P of
X,Z and Q of Y,Z, in the X and Y stars respectively. Indeed
they cannot already be leaves at Z and there is only one
common normal for each pair of centres.

In the six bases, write (P,U),(Q,V) for the corresponding
pairs. Neither of these pairs has any contact to a Z leaf.
For instance P is perpendicular to Z so already supplies
the unique contact between its basis and each Z basis.
Thus the XZ and YZ counts are at most two each. To reach
seven, the XY count is three. Besides P ⊥ Q there must be
a contact at U and one at V. They reach the other Y and X
pairs respectively, so those two other pairs have no contact
to each other.

Now select P,V. In the other X pair avoid the leaf hit by
V. This choice hits at most one Z leaf. Both members of
the other Y pair are still available. Choose one avoiding
a hit on the opposite member of the affected Z pair, if
there is one. At most one choice does this damage by the
matching property. Both Z pairs can now be given a leaf.
This contradicts failure at 000 even on the six bases.

## 5. A construction with all three costs sharp

Take a root d in (3.2748,3.2749) of

    3d⁴ − 37d³ + 102d² − 180d + 450 = 0,

and put x = 10+2d²+d and y = 5+d²−2d. The centres are

    X = (x,y,5),      Y = (−2,5,−1),      Z = (0,0,1).

The leaves are numbered from zero. Each row gives two leaves
in a basis with the indicated centre.

| Centre | First leaf | Second leaf |
|:---:|:---|:---|
| X | 0 = (y²+25,−xy,−5x) | 1 = (0,5,−y) |
| X | 2 = (2−d,2d+1,−5) | 3 = (−1,2,d) |
| Y | 4 = (13,5,−1) | 5 = (0,1,5) |
| Y | 6 = (2,1,1) | 7 = (1,0,−2) |
| Z | 8 = (1,0,0) | 9 = (0,1,0) |
| Z | 10 = (2,1,0) | 11 = (−1,2,0) |

The seven extra pairs are

    0–4,  2–6,  1–8,  3–10,  5–8,  6–11,  7–9.

All claimed zero products are direct identities, with the
0–4 product equal to the displayed quartic. To reconstruct
the design, set up the Y and Z pairs first. Choose 3 in
the plane perpendicular to 10 and use the cross product
of 3 and 6 for 2. This determines X. Force 1 perpendicular
to 8 and complete the first basis to get 0. Its contact
to 4 gives the equation on d.

Suppose all three centres are zero. Selecting 8 forces 0,4,
a conflict. Selecting 9 forces 6, then 3, then 11, again
a conflict. But 8 or 9 must be selected.

Run `python3 -B three_centres.py` in this directory with
assertions enabled. The [checker](three_centres.py) verifies
opposite signs at the two rational endpoints. Over this
whole interval every pair of vectors has a nonzero minor
and every other inner product is nonzero. The checker
counts exactly six geometric bases and verifies the type

    001  010  011  100  101  110  111.

Thus the example is an exact three-terminal clause and
all six bases and seven extra pairs are essential.
