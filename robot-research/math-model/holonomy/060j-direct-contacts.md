# How many bases can carry the six paths?

Fix any generic reference frame in real dimension three and
label rays by the four antipodal octants. For each unordered pair
of labels take a simple alternating path as in
[060h §1](060h-six-alternating-paths.md). These paths exist
for any KS system, with any list of required bases that makes it
uncolourable. A **supporting basis** is one used for an endpoint
or a backward step of a chosen path. Count each basis just once
among the six paths. A **contact** is the perpendicular pair
across consecutive bases. The length of a path counts contacts.
A path of length one is **direct**.

* At least **six** supporting bases are necessary.
* If all paths are direct, at least **seven** bases are necessary.
  In fact the six chosen contacts then form a forest on the bases.
* With only six supporting bases, at least **eight contacts**
  are necessary.

The first two bounds have hand proofs and are sharp for the
path problem. The third uses a small finite check. A colourable
example with six supporting bases has twelve contacts. The
requirement that the paths exist for **every** generic frame
remains important.

## 1. A coordinate estimate

Give the label 0 to a vector with all signs equal. Use label
i ∈ {1,2,3} when the sign at coordinate i differs from the
other two. Multiplication of sign patterns modulo global sign
is bitwise exclusive-or, written ⊕. For {r,s,t} = {1,2,3} set

    Dᵣ(x) = log₂ ( |xᵣ| / √|xₛ xₜ| ).

If x ⟂ y and the labels differ by r, then

    |xᵣ yᵣ| = |xₛ yₛ| + |xₜ yₜ|,      Dᵣ(x)+Dᵣ(y) ≥ 1.      (1)

The labels in a basis F are distinct. Write m for its missing
label, xᵣ for the ray in its slot of label m ⊕ r, and
dᵣ(F) = Dᵣ(xᵣ). The subscript on a ray here indexes a slot.
Since the three D values of any ray sum to zero, adding (1)
on the three internal pairs gives Σ dᵣ(F) ≤ −3.

**Two slots.** For any distinct r,s,

    dᵣ(F)+dₛ(F) < −1/2.                                      (2)

Change coordinate signs to make m = 0. Take unit representatives
as columns, with negative diagonal −aᵢ and positive off-diagonal
entries bᵢⱼ in row i and column j. The determinant is +1 since
an off-diagonal cofactor is positive. For example the 12 cofactor
is b₂₁a₃ + b₂₃b₃₁. The tt cofactor and the dot product of
columns r,s give

    bᵣₛ bₛᵣ = aᵣ aₛ + aₜ > aᵣ aₛ,
    bₜᵣ bₜₛ = aᵣ bᵣₛ + aₛ bₛᵣ
             ≥ 2√(aᵣ aₛ bᵣₛ bₛᵣ) > 2aᵣ aₛ.

Multiply to obtain (2). All three inequalities for pairs of
slots can also be used without logarithms by squaring (1),(2).

## 2. Direct paths cannot close up

For labels a,b a direct path joins a basis missing a at its
b-labelled ray to a basis missing b at its a-labelled ray. It
therefore uses slot r = a ⊕ b at both ends. By (1) the two
d values there sum to at least 1.

Any cycle of direct contacts that uses **different slots** on
entering and leaving each basis is impossible. Sum by edges
to get at least the cycle length, and by vertices using (2)
to get a negative sum. If only one direct path per label pair
is chosen, any cycle would have this property. Six such edges
in a forest need at least seven bases.

There is also a rule when keeping **all** direct contacts, even
many for the same label pair. Order the bases by nondecreasing
M(F) = max dᵣ(F). All contacts to earlier bases use the same
maximising slot. Indeed if another slot can attain M(F), (2)
bounds the used slot by less than −1/2−M(F). This would give
M(G) > 3/2+M(F) at the other end G. Moreover a contact to an
earlier basis requires M(F) ≥ 1/2.

## 3. Allowing longer paths

The path for a,b starts at a basis missing a and ends at one
missing b. Internal bases contain both labels. All its bases
are distinct. Consecutive bases are disjoint and have just one
perpendicular pair across them, by 060h. Thus all the contacts
on the six paths use **distinct unordered pairs of bases**,
since distinct paths use different pairs of ray labels.

At least four bases are needed to miss the four labels. With at
most five bases, any basis uniquely missing its label must be
an endpoint three times. It cannot be internal on any path,
which would cost two further incident edges. With four bases this
makes all paths direct, impossible by §2.

With five bases exactly one missing label occurs twice. All
three paths involving this label are direct, since neither of
its two bases could be internal on such a path. Among the other
three paths at most one can be indirect. Indeed each endpoint
of such a path must use the one remaining contact it can have
to the two bases with the doubled missing label. Any two
indirect paths among the three would share an endpoint.
That would leave at least five direct paths on five bases, again
impossible.

For six bases suppose just seven contacts suffice. There is
exactly one length-two path. Assign missing labels up to
permutations, then consider every possible choice of the
endpoints and the one internal basis. Keep distinct basis pairs,
apply §2 to the five direct paths, and apply the order test
of [060i §2](060i-which-paths-generate.md) to all the edges.

| Missing labels | Distinct pairs | Direct forest | Also pass order |
|---|---:|---:|---:|
| 001123 | 288 | 72 | 0 |
| 000123 | 108 | 18 | 0 |

For this test use eighteen formal slots, with all internal
basis edges and the seven prescribed contacts. For each cyclic
order of the four labels up to reversal, orient edges advancing
one place and omit opposite-label edges. A directed cycle is
impossible, since projected azimuth within a quadrant would
increase strictly around it. This argument allows the same
actual ray in different formal slots. The test removes sinks
until none remain.

## 4. Examples

Write τ(x,y,z) = (z,x,y). Use all three cyclic images of each
of these bases, with the displayed ray labels in parentheses.

    U   (1) −165    13     12      F   (0)   2    6   21
        (2) −773     3 −10632          (2) 138  −67    6
        (3)  246  3138    −17          (3)   3    6   −2

Write U₁,U₂,U₃ and F₁,F₂,F₃ for the original bases and their
successive images. Each U misses 0 and Fᵢ misses i. For 0,1 take
the direct contact U₁(1) ⟂ F₁(0). For 1,2 take

    F₁(2) → U₂(1) → U₂(2) → F₃(1) → F₃(2) → F₂(1).

Rotate both paths to obtain the other four. There are exactly
30 perpendicular pairs on these 18 rays. One further geometric
basis consists of F₁(3), F₂(1), F₃(2). Even including it, taking
the slots of labels 1,2,1,2,1,0 respectively in the order
U₁,U₂,U₃,F₁,F₂,F₃ gives a colouring.

For seven bases with six direct paths, start with a basis missing
0. For each a < b attach a new basis missing b to the first
basis missing a. Change signs by label b so that the old
contact ray x has all coordinates positive. Permute coordinates
so the required new ray y has its exceptional sign first.
Choose y = (−h,k,l) with k,l positive and h fixed by x ⟂ y.
Add z = (d,−e,(hd+ke)/l) with d,e positive and d/e > h/k.
The signs of y × z are +,+,−, so the three new rays miss 0
in these changed coordinates. Undo the permutations and flips.

Run the [integer checker](direct_contacts.py) in this directory.

    python3 -B direct_contacts.py

It checks the table and both constructions, including that
there are no coincident rays. The seven-basis example has
exactly 27 perpendicular pairs and seven geometric bases.
