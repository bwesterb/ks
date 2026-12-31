# One missing contact at every order

**Theorem, computer-assisted.** Consider any uncolourable
list of at most twelve real orthonormal bases in dimension
three, requiring at most one selection on each perpendicular
pair. Choose seven of the bases, with no mutually perpendicular
triple coming from three pairwise disjoint bases of the seven.
Mark every pair which either shares a ray or is disjoint with
no perpendicular contact. There must be **at least two marked
pairs**, with no bound on the number of rays.

This removes the 34-ray condition from
[057n](../frame-cliques/057n-five-further-bases.md). The
condition on transverse triples remains in this theorem.
[056bp26](056bp26-five-by-adaptive-colours.md) independently
rules out the unmarked case even with transverse triples.

## Reduction and proof

The case of at most one marked pair which is a sharing
pair, as well as the case of no marked pairs, is already
excluded by 057n. If the seven are disjoint with just one
missing contact, [057f](../frame-cliques/057f-almost-all-contacts.md)
and [057h](../frame-cliques/057h-two-missing-contacts.md)
give exactly two possible rigid patterns. Number them 1 and
2 in the order of 057h.

For each pattern, fix these seven as the old bases of
056bp26 §1. The 21 old rays have 41 perpendicular pairs.
In the two cases they have respectively 124 and 99 valid
colourings. We use 24 specified colours in each. The indices
from zero in [seven_one_missing.py](seven_one_missing.py)
refer to lexicographically ordered choices, one slot at
each of the seven bases. This time the old geometric bases
are exactly the seven listed.

Use the adaptive distribution and uniform single-basis
bound of 056bp26 with a new table of weights for each
pattern. All formulas, the colour count, pixel count and
rounding parameters are unchanged. The trial bases are
again numbered from zero in generator order. For clarity
the following are the sizes of the lists in §3 of that
note.

| Case | Fixed by an old pair and one further mark | Three singleton supports | Group 0 | Group 1 | Group 2 | Trial weights |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 1082 | 485 | 104 | 21 | 169 | 98 |
| 2 | 1061 | 461 | 104 | 21 | 169 | 80 |

Use the exact field and candidate routines of
[seven_more.py](../frame-cliques/seven_more.py). Its filter
on the first list retains every basis with an old ray, and
every disjoint basis with at least three contacts. This is
sufficient since an old pair and one further mark at another
slot give three distinct contacts on disjoint bases. When
disjoint from all seven, the contact list gives all three
supports. When there is an old slot the generator recomputes
the supports exactly.

The integer bounds check δ + 5 C(F) < 0.711 for **every**
further basis. Thus using the same harmonic estimate gives
δ + Σ C(F) + 0.284075 < 1 over the five additions. The
restoration argument of 056bp26 allows sharing. Fewer
additions can be padded, which proves the theorem.

## Verification

Run in this directory with assertions enabled.

    g++ -std=c++17 -O3 seven_one_missing.cpp -o /tmp/ks-seven-one
    python3 -B seven_one_missing.py 1 > /tmp/ks-seven-one.in
    cat /tmp/ks-seven-one.in one_missing_1.txt | /tmp/ks-seven-one
    python3 -B seven_one_missing.py 2 > /tmp/ks-seven-two.in
    cat /tmp/ks-seven-two.in one_missing_2.txt | /tmp/ks-seven-one

The [driver](seven_one_missing.cpp) supplies the sizes to
the [same checker](seven_plus_five.cpp) as 056bp26. The two
[case 1](one_missing_1.txt) and [case 2](one_missing_2.txt)
tables are certificate data. The following entries are
upper bounds in units 1/(16384 × 10¹²).

| Case | Giving up only | All fixed | Group 0 | Group 1 | Group 2 |
|---|---:|---:|---:|---:|---:|
| 1 | 2158590846156708 | 10577627607939313 | 11623353005644113 | 11629143915685563 | 11648952634285473 |
| 2 | 1013171166885738 | 10056902415130073 | 11403885684585358 | 11492121061972003 | 11647671784885528 |

The last four columns include giving up. The threshold is
11649024000000000. The maximum sweep denominator k was 512
in both cases.
