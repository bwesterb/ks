# Three choices among the missed bases

Use all geometric bases and perpendicularities on distinct real
rays in dimension three. Fix an independent selection S. Call an
unhit basis a vacancy. A slot in a vacancy is available if its
ray is perpendicular to no member of S, and marked otherwise.
A mark counts the slot once, even with several blockers in S.

In this note assume the vacancies are **pairwise disjoint**.
In particular this holds after choosing an independent maximum
matching of ordinary rays in the flat case. Here the matching
must be maximum in the graph of bases, as in
[097i](../six-choices/097i-seven-independent-choices.md).

Every available ray belongs to just one basis. It cannot be in
a hit basis, since the choice in that basis would block it.
Thus a triangle on available rays must lie within one vacancy.
Two disjoint bases have at most one cross contact. Contacts
sharing an endpoint force a common axis, and two disjoint
contacts make a four-cycle. There are no four-cycles since two
distinct rays have a unique common perpendicular.

## 1. Adding three choices

Suppose at least three vacancies have nonempty lists of available
rays. If one cannot add three independent available rays, there
are **at most five available rays in total**. The following
alternatives are exhaustive, and each prevents three choices.

* One list has size three. Apart from this list there are just
  two available rays, in different vacancies and perpendicular
  to one another.
* All lists have size at most two. The graph of perpendicularities
  on the available rays, **including** those within each list, is
  one of the following.

| Available rays | Graph |
|---:|---|
| 5 | A pentagon |
| 4 | A path on four vertices or two disjoint edges |
| 3 | One edge and an isolated vertex, or a path on three vertices |

Indeed any compatible pair outside a full list extends to that
list. In the first case the rest must therefore form a clique.
It cannot contain a triangle since it meets two or more lists
and no ray outside a triangle can be perpendicular to all three
axes. In the second case the graph has neither a triangle nor
an independent triple. Every vertex has degree at most two,
since its neighbours are independent. Every vertex also has at
most two non-neighbours, by the same argument in the complement.
On five vertices every degree is two. On four vertices every
degree is one or two and there is no square. This proves the
table.

For **three nonempty lists**, the obstruction to meeting all
three can be written more directly.

1. Two singletons clash. The third list has any size.
2. Two compatible singletons block opposite ends of a double.
3. With sizes 1,2,2 the singleton blocks one member of each
   double, and the two remaining members clash.

For example, the last pattern is the only one with three
nonempty lists of which just one is a singleton. The three
cross contacts and two within-list contacts form its pentagon.
For four nonempty lists the maximum of five available rays can
occur only with sizes 1,1,1,2 and a pentagon. For five nonempty
lists the only obstruction is five singletons in a pentagon.

There is a useful refinement at three vacancies. Suppose that
whenever two choices can be added, **each slot of the last
vacancy has at most one blocker** in the enlarged selection.
No available ray can have two available neighbours in other
vacancies. Such neighbours belong to different lists, and are
compatible since a triangle across lists is impossible. Taking
them gives two blockers at the original ray. This removes case
3. In case 1 with three nonempty lists there can be no further
cross contact between available rays. Case 2 has just the two
displayed cross contacts, since the singleton pair is compatible.

## 2. A sharp angle at four vacancies

Suppose there are four vacancies and just three marked slots.
Assume it is impossible to hit all four with S fixed, but possible
to hit any three. Then there are a forced ray x in one vacancy A
and a marked ray b in another vacancy B with

    |x·b|² ≥ 8/9

using unit representatives. The angle of their lines is at most
arcsin(1/3). Moreover there are two perpendicular rays c,d of
the remaining vacancies and a choice y in B such that in the
frame (c,d,c×d) the three coordinate products of x and y are

    p, p, −p,              where p = x·y ≠ 0.

**Proof.** Each list is nonempty. If all have at least two
members, apply the four-basis lemma in
[041d §1](../matching/041d-five-loose-bases.md). Consequently
A has just one available ray x. The other mark is at B.
Take x. There are at most four marks in total on B,C,D since
x can add at most one in each. The new lists are still feasible
in pairs, by the assumption on triples containing A. By §1 they
must have sizes 1,2,2. Thus x blocks a new member of each,
leaving y forced at B. In particular x has zero component on
the third ray of B, distinct from b and y.

The choices x,y each block a different member of C and likewise
of D. The remaining members c,d clash. Expanding the dot product
in C and D gives

    x·y = (x·c)(y·c) = (x·d)(y·d).

The third product in the stated frame must be −p. Cauchy–Schwarz
on the absolute coordinates gives 3|p| ≤ 1. Expanding x in B
now gives |x·b|² = 1−p² ≥ 8/9.

**Sharp example.** Read these integer vectors by rows as the four
vacancies. The first column is x,y,c,d and b is last in B.

    (1,1,1)     (1,2,−3)    (−5,4,1)
    (1,1,−1)    (1,−1,0)    (1,1,2)
    (1,0,0)     (0,1,1)     (0,1,−1)
    (0,1,0)     (1,0,1)     (1,0,−1)

Take S = {(−4,−1,−2), (−3,−4,1), (−4,−2,3)}. Number the
twelve entries from 0 to 11 in row order. The members of S
mark respectively 1,2,5 and no others. The cross contacts are

    0–4, 0–8, 0–11, 3–7, 3–10, 6–9.

There are no other bases. Omitting A,B,C,D respectively permits
(3,6,11), (0,6,10), (0,3,9), (0,3,6). Taking all four forces
0,3,6,9 and fails, with equality in the angle bound. This is
sharp for extension of a **fixed** S. It supplies no obstruction
when S is free to change.
