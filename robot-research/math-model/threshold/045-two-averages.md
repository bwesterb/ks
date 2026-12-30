# At least 35 contacts from two spherical averages

**Theorem.** Take distinct real rays in dimension three and any list
of distinct orthogonal triples, called bases. A colouring selects
exactly one ray in each listed base and never selects a perpendicular
pair. A **contact** is an unordered pair of disjoint listed bases
with a perpendicular pair between them. There is only one such
perpendicular pair for a given contact, by uniqueness of the common
normal to two rays.

If **eleven bases covering at least 29 rays** have no colouring,
then at least **35 contacts** are necessary. The same holds for
any number of bases whenever the incidence graph has no cycle with
an odd number of bases. In particular any uncolourable family of
pairwise disjoint bases, of any size, needs **35 extra right angles**.
This improves the 33 from
[044](../winner-contact/044-simultaneous-winners.md) under the stated
hypotheses. A bound on contacts alone does not give a new lower bound
on the number of rays.

One right angle can account for several contacts. The columns below
are indexed by occurrences (A,x) of rays in bases. Put

    m = number of contacts at (A,x),
    r = number of distinct opposite rays in these contacts,
    N = total number of contacts,
    D = Σ (m−r),             H = Σ (r−2)₊.

Thus Σ m = 2N. Under either hypothesis a more precise bound is

    100000 ≤ 2926 N − 187 D − 122 H.                           (1)

This is useful also with repeated blockers and with more than two
bases through a ray. All angle checks are on functions of one
variable. Run `python3 -B check.py` in this directory.

## 1. Choosing representatives of bases

First ask only for a representative in each base such that no contact
has both its ends chosen in its two bases. These choices may be made
independently at different occurrences of the same ray. This condition
is necessary for a colouring. Under the cycle hypothesis it is also
sufficient.

Indeed let X be the set of distinct representatives. If x,y in X
are perpendicular, every pair of bases choosing them must intersect.
A common ray different from both is impossible. It would put x and
y in both bases by uniqueness of the perpendicular completion.
So there is a unique listed base B containing x,y together. Either
B chooses x, and no other base chooses x, or the same holds for y.
In the first case draw y → x, in the second x → y.

Each vertex receives at most one arrow. If B chooses x and both other
members are representatives elsewhere, the two outside bases choosing
them would violate the preceding paragraph. Every incoming arrow
to x uses the unique base choosing x. A directed cycle therefore
gives a cycle of distinct bases and distinct rays in the incidence
graph. In the absence of odd directed cycles select alternate vertices
of each directed cycle. Select vertices with no incoming arrow. Then
work outwards, selecting each remaining vertex just when its parent
is unselected. This covers the graph since tracing parents ends at a
root or a cycle.

No perpendicular pair is selected. Every base remains hit, since
a dropped representative has just one base choosing it and its
selected parent lies in that base. Rays outside X get zero.

A cycle of three distinct bases and rays in the incidence graph is
impossible. The three rays would be pairwise perpendicular, making
their three bases identical. A cycle using five or more bases needs
at least five distinct shared rays. Eleven bases covering at least
29 rays have at most 33−29 = 4 repeated occurrences. This proves
the claimed special case.

For an arbitrary list with odd cycles the rest of the proof still
gives (1) whenever no choice of representatives avoids the contacts.

## 2. Two experiments

Fix a uniform direction p. Use unit representatives and ignore ties
and threshold equalities, which have probability zero. For the rest
of the proof assume that no choice of representatives avoids all
contacts.

**Winners.** Choose the strongest ray of each base by |p·x|. Some
contact has both its ends chosen. Its weaker end x is strongest in
its own base A and beaten by a mark, meaning an opposite ray of a
contact at (A,x). Call the probability of this event W at the
occurrence. Then Σ W ≥ 1.

**One or two candidates.** Keep as candidates exactly the rays with
|p·x| > 1/√3. Each base has one or two candidates since its three
squared projections sum to one. At an occurrence of a candidate x
let n be the number of contacts at that occurrence with the opposite
ray also a candidate. Charge the occurrence

    n/2                        if x is alone in A,
    (n−1)₊/2                   if A has two candidates.

Charge zero to other occurrences. Write C for the expectation of the
charge. Again **Σ C ≥ 1**.

To prove this, take a smallest subcollection of bases for which
the candidates cannot be chosen avoiding contacts between these
bases. Count the contacts between candidates in the subcollection,
with both ends restricted to it. Write e for the count and b for
the number of two-candidate bases there. Each candidate of a
two-candidate base must be involved at least once, since otherwise
a solution on deleting that base extends.

We claim e ≥ b+1. If all the contacts could be assigned to distinct
two-candidate bases at their ends, we could choose the other candidate
at each assigned base and succeed. By Hall's theorem some subset of
contacts therefore has fewer available bases than contacts. Equivalently
some subset of bases contains more contacts between candidates than
two-candidate bases. If the subcollection itself has e ≤ b, the latter
subset is proper. Choose a subset maximising this positive excess,
breaking ties by largest size. There is a solution inside it by
minimality. All remaining contacts, including those crossing its
boundary, can be assigned to distinct two-candidate bases outside it.
Otherwise Hall's theorem again supplies contacts whose outside
end bases can be added to increase the excess. This extends the
solution and proves the claim.

The charges restricted to the subcollection now sum to e−b ≥ 1,
because each of the 2b candidates there has at least one incident
contact. Restoring any omitted contacts and bases cannot decrease
the sum. This proves the second experiment's bound.

The advantage of combining the experiments is that evenly spread
marks can be expensive in W but cheap in C. Several nearly coincident
marks behave the other way round.

## 3. Angles around a ray

Fix an occurrence (A,x). Put q = π/2 and a = 1/√3. Work in the
projective circle of length π perpendicular to x. The two mates
of x in A divide this circle into two quarters of length q. The
marks lie away from the mates since the supplying bases are disjoint
from A. In terms of the gaps g between consecutive mates and marks,
the first experiment gives

    W = Σ f(g) − 2/3,          f(u) = 2 asin(sin(u/2)/√2)/π.

Indeed |p·x| is uniform in [0,1] independently of the projected
azimuth. At distance s to the nearest mate or mark its strength
exceeds |p·x| just below height cos s / √(1+cos² s). Integrate
over each gap and subtract the result for mates alone, as in
[036](../frame-average/036-ten-bases-always-colour.md).

For the second experiment define

    τ(u) = √(1−a²/cos²(u/2)),
    h(d) = (1/π) ∫_d^q (τ(u)−a) du       for 0 ≤ d ≤ q,

and extend h by zero for d ≥ q. At height t = |p·x| ≥ a, the
candidates in the plane occupy an arc of length

    ℓ(t) = 2 acos(a/√(1−t²)) ≤ q

when t ≤ √(1−a²), and otherwise none. A fixed interval of length d
lies inside this arc with probability (ℓ(t)−d)₊/π. Integrating in
t gives h(d), by reversing the order of integration. In particular
h₀ = h(0) is the probability that a fixed orthogonal pair are both
candidates. In any base the expected candidate count is 3(1−a)
and the probability of two is 3h₀, giving h₀ = (2−√3)/3.

The charge formula now reads

    2C = m h₀ − Pr[x, some mate and some mark are candidates].   (2)

The two mate events are disjoint. A duplicate mark increases C
by h₀/2, without changing W.

## 4. A local bound independent of the number of bases

Use the mixture M = (5W+2C)/7. We show

    100000 M ≤ 1463 min(2,r) + 1341 (r−2)₊ + 1276 (m−r).      (3)

Duplicates are covered since h₀/7 ≤ 1276/100000. Hence take m = r.
The case m = 0 is immediate.

**One occupied quarter.** At any one mark the two possible mate
intersections have probabilities h(t) and h(q−t), with t the mark
position. Since h is convex their sum is at least 2h(q/2). Since
f is concave, the gap bound and (2) give

    7M ≤ 5[(m+1) f(q/(m+1)) − 1/3] + m h₀ − 2h(q/2).          (4)

Check m = 1, 2, 3 and the increment from 3 to 4. All subsequent
increments are smaller by concavity of the perspective of f.

**Both quarters occupied.** At one mate take the lengths u,v of
the two incident gaps, and write s = u+v. Use t for the corresponding
sum at the other mate. Then s+t ≤ π, with equality for m = 2. For
the first mate the two nearest marks alone give a contribution to
the probability in (2) of

    h(u)+h(v)−h(s) ≥ D(s),      D(s) = 2h(s/2)−h(s).

Indeed an arc containing both marks and their intervening mate
has to span s. Also f(u)+f(v) ≤ 2f(s/2). Bound each remaining
gap by f(g) ≤ g f′(0). Combining these bounds gives

    7M ≤ 5(1/√2−2/3) + m h₀ + T(s)+T(t),                       (5)
    T(s) = 10 f(s/2)−5s/(π√2)−D(s).

For m = 2 bound T(s)+T(π−s) in one variable. For m ≥ 3 use twice
the maximum of T. It suffices to check m = 3 since h₀/7 ≤ 1341/100000.

The resulting upper bounds on M, in units of 10⁻⁸, are

| m | One quarter | Both quarters | Allowed |
|---:|---:|---:|---:|
| 1 | 1462207 | | 1463000 |
| 2 | 2925582 | 2925595 | 2926000 |
| 3 | 4265825 | 4265889 | 4267000 |

This proves (3). Summing it gives (1) since Σ M ≥ 1. Even with
D = H = 0, 34 contacts yield only 99484 out of 100000.

## 5. Checking the constants

[check.py](check.py) uses the directed intervals of
[enclosures.py](../enclosures.py) and no floating-point functions.
Set Δ = q/256. At all multiples of Δ/2 it encloses h by using the
trapezoid sum below and midpoint sum above on intervals of length
Δ/2. These bounds follow since τ is concave. Indeed

    −τ′(u) = a² sec²(u/2) tan(u/2)/(2τ(u))

is nonnegative and increasing on [0,q]. Hence 0 ≤ h″ ≤ 1/(π√3)
there, and h and h′ join continuously to the zero extension.

For (5) check s in steps of Δ from zero to π. On the smooth pieces
of [0,π], |T″| ≤ 1/2 by |f″| ≤ 1/15 on [0,q] from 036 and the
bound on h″. The first derivative is continuous. Linear interpolation
therefore costs at most Δ²/16 for T, or Δ²/8 for T(s)+T(π−s).
These errors are included in the table.
