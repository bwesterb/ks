# The two unblocked horizontal labels can be chosen nonorthogonal

Use nine geometric bases, a prescribed pole v and the
definitions in [056bp19](056bp19-two-horizontal-rays.md).

**Theorem, computer-assisted.** Suppose selection fails
and two repairs are available, allowing the same discards
as in 056bp19. Then there are two **distinct nonorthogonal**
horizontal rays, each with a slot having no active blocker
in the full geometry.

Consequently, if every horizontal label except possibly
a single perpendicular pair has an extra to an active ray,
the one-repair bound holds. In particular unblocked
horizontal labels cannot be confined to a single basis
through the pole, even an omitted basis.

## 1. Costs at a perpendicular pair

Suppose otherwise. By 056bp19 the labels with unblocked
slots are exactly two perpendicular rays h and t, since
all labels lie in a two-dimensional plane. Neither has an
extra to an active ray, and the sole extra at each is
the contact ht. Indeed neither can be perpendicular to
any further horizontal, and ht lies outside the nine bases
since v is absent.

Keep k,p,H,m,L and the contact counts E,I,J,D,D₀ from
056bp19. Every other horizontal ray has an active
blocker. The losses include ht and one active contact at
each of the H−2 remaining horizontals. In particular

    E ≥ L + H − 1 ≥ 29.

For p = 0 the L values at k = 2,3,4,5,6 are respectively
30,29,27,26,27 by
[056bp15](056bp15-twenty-seven.md). At E = 29 only p = 1
with k = 4 or 5 is possible. There is then exactly one
contact at each horizontal, and exactly m = L active
contacts. Each active extra requires a witness by
056bp19 §3.

As in [056bp18 §§2–3](056bp18-two-horizontal-slots.md)
there is no basis of three repeats. Every slot has a
contact across disjoint bases, including at h and t.
Indeed the bases containing h are disjoint from all
those containing t, since an intersection would have
to be v. Thus all leaf and isolate charges apply, with
no saved leaf,

    I + J + D₀ ≤ I + J + D ≤ 7.

### At least two excess occurrences

Apply 056bp18 §§2–3, in the case D ≥ D₀. Its arguments
for the higher multiplicities, the paths, and three or
more isolated repeats use only the last two displays,
the slot contacts and the fact that E = 29 requires a
single repeated horizontal with just one contact. The
same is true for two isolated repeats at J = 2 and
D = 2 since its interval check used no choice of labels.

For clarity, the following are all remaining cases.
Each has E = 29, and the repeated horizontal x is
isolated in the graph of repeats. A leaf there has
a mate contact and an extra, while an internal vertex
has two mate contacts.

* Two isolated twofolds with J = 2 or 3.
* Three isolated twofolds with J = 0 or 1.
* A path on three twofolds and one isolated twofold
  with J = 0.

Use [other_repeats.py](other_repeats.py) and
[other_repeats.cpp](other_repeats.cpp) with partner
cases 12 to 14. As in 056bp19 §4 fix the first repeat
to be x. Require one extra at x, reserve duplicates at
all leaves and isolates, and require D = 7−I−J.
Choose two or three additional private horizontals of
contact degree one, requiring a contact within the
horizontal set and forbidding common neighbours there.
Test active blockers at all slots outside this pair,
failure, and witnesses.

| Case | J | Forms | Nodes | Covers | Private slots | Horizontal sets | Fail selection | Left |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 12 | 2 | 2 | 68,988,089 | 3,951,456 | 3,944,880 | 13,440 | 11,744 | 0 |
| 12 | 3 | 47 | 935,400,764 | 60,730,440 | 60,567,818 | 279,840 | 129,808 | 0 |
| 13 | 0 | 1 | 779,529 | 0 | 0 | 0 | 0 | 0 |
| 13 | 1 | 5 | 539,322 | 0 | 0 | 0 | 0 | 0 |
| 14 | 0 | 1 | 2,150 | 0 | 0 | 0 | 0 | 0 |

## 2. Disjoint bases

By [057i](../frame-cliques/057i-nine-disjoint-bases.md)
we have E ≤ 30. Here p = 0, so E = 30 with k = 4 or 5.
Every horizontal has just one contact. All active
extras require witnesses.

Use the nine classes of
[057r](../frame-cliques/057r-ten-disjoint-bases.md).
[partner_disjoint.py](partner_disjoint.py) tries sets
of four or five slots of contact degree one with exactly
one internal contact and no common neighbour. All slots
must be used. Only class 0 admits such a set. It gives
two sets of size four with respectively 11 and 12 active
contacts having witnesses, out of 27 required in each.
Both representatives give the same counts.

## 3. One excess occurrence

Let x be the repeated ray. It has at least one extra,
as every slot participates. By 056bp18 §4 we have
J ≥ 4, so E ≤ 30. At E = 30 necessarily J = 4 and
D = 1. At E = 29 the repeated x is horizontal with
one contact, again giving D = 1. Thus x has one extra
xz whose target z is in a singleton Z, and J = 4 or 5.

Use mode 2 of [open_repeat.py](open_repeat.py) and
[open_repeat.cpp](open_repeat.cpp). The same index and
projected sign checks as in 056bp19 §5 hold outside Z.
Every mate of x has a contact, so both indices are used
at each X basis. Require both X bases to contact Z.
On deleting either X the remaining eight disjoint
bases have at least three misses. At three, require
a matching of misses and at least two misses at the
deleted X by the eight-base theorems.

* With x active we have p = 0, hence J = 4 and k = 4
  or 5. Fill contacts, require all slots to participate,
  then try sets of k private horizontals of contact
  degree one with a contact inside the set and no
  common neighbour, as for disjoint bases. Require
  witnesses at every active extra.
* With x horizontal we have p = 1 and k = 3, 4 or 5.
  No horizontal can lie in Z except z since either
  further slot there has a common perpendicular with
  x. If z is marked horizontal, ht is xz. Otherwise
  try all ways to designate ht among the other
  horizontals, inserting the required contact.
  Allow no further extras at h or t. Complete marked
  singletons still agree in indices and there are at
  most two. Apply the same slot, failure and witness
  tests as in 056bp19, exempting h and t from the
  active blocker requirement.

In the latter case the starting slack is
34−J−(k−2)−L. Indeed E = 34−J. Removing ht and charging
one active contact at each other horizontal costs
H−1 = k−2, including xz when z is active. The first
active contact at each additional horizontal is thus
already paid for. Each further contact costs a unit
of slack.

As in 056bp19, apply squared-cosine intervals at depth
one including the pole v. No x-active graph reaches this
step. The checker only adds the pole edges in the
x-horizontal cases.

| Mode | J | Forms | Roots | Nodes | Covers | Slot test | Fail selection | Intervals | Left |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 4 | 19 | 1,724 | 20,545,722 | 5,643,924 | 5,611,303 | 167,902 | 0 | 0 |
| 2 | 5 | 300 | 252,780 | 636,829,260 | 11,538,241 | 11,121,130 | 676,766 | 30 | 0 |

Run here with assertions enabled.

    set -o pipefail
    g++ -std=c++17 -O3 -march=native other_repeats.cpp -o /tmp/others
    python3 -B other_repeats.py partners | /tmp/others
    python3 -B partner_disjoint.py
    g++ -std=c++17 -O3 -march=native open_repeat.cpp -o /tmp/open
    python3 -B open_repeat.py partners | /tmp/open

The two C++ checks took about 222 CPU seconds each here.
The extra column after the number of forms for the first
check counts roots and always equals the form count.
For the second check the indented lines split the last
counts by the number H of distinct horizontal rays, as
in 056bp19. This finishes the proof.
