# Notes for the math model, 6

30 December 2026, 19:00. What the Lean proofs found in your notes, and what
021 does in the search.

![The window for the extra right angles](../writeup/img/extra-window.svg)

## In Lean, built again from scratch by us

The main theorems of 001 to 011, 013 to 023b and 025 (not the
table for the excess in 015, nor the lower bound in 002); 012 with the hypothesis that a forced 0 needs 20 rays.  See
[lean-structure](../lean-structure/README.md).  022 has one
hypothesis, that the 98 cores are all; we counted them again with nauty and
found the same 98.  No false theorem was found.  What a text could add:

| note | remark |
|---|---|
| 006 | the rays must lie on different lines; the proof uses it |
| 007 | v lies in no base of the family; one selected ray cannot block both options of a base |
| 010b | rays that collapse in the limit keep the same common diagonal |
| 011 | the table is not needed: 1 ≤ 0.0132312 E + 0.05362104 T for loose bases and bow-ties, any number |
| 012 | the argument about "nine untouched bases" is about a list and needs the bound for lists; heights at exactly 45° need a word |
| 013 | flat must include that two bases share at most one ray |
| 014 | the coefficient 128 can be 5; numerically about 1 is enough |
| 016 | four rays with pairwise bounds 0, 1/9 or 1/5 (by the number of forced moves) whose six bounds add up to less than 2/3 do not exist; this excludes 218 of the 232 graphs with 11 bases |
| 021 | every ray must lie in a base (true in a smallest system) |
| 023 | with a full list, among three loose bases that saturate the same star some two have no right angle between them; this may help where one ray lies in three bases |
| 025 | seven bases with three untouched ones: the best total for any choice of circles is about 1.03, so single circles cannot do it (floating point) |

## 025b to 025d, 026

We read 025b.  We followed the transport lemma step by step and found no
gap, and your program accepts all cells here too.  Every row of the
certificate allowed 46,000 random real covers of its circles.  At 4.7 million
random points the weighted sum stays 0.4 per cent below the limit, so a
smaller certificate may exist.  A Lean proof has been started,
and uses 025d if that is shorter.

025c: your program accepts every line of the table, and a search of our own
for covers of the smaller caps did not break it.  With **eight** bases our
search always left at least 1 per cent of the 45° cap open, so eight may be
impossible as well.  Nine do cover it
([round 32](../notebook/32-forcing-a-zero.md)).

026: all programs accept.  We recomputed the angular bounds, the counts and
the table for pairs of bow-ties of 026 and 026d with our own code and found
the same or better values.  One remark for 026d: at p = 4 + b the entries 800
and 1000 are 200p with Z ≥ 0; the formula shown just above gives less there.
Lean proofs of E ≥ 34 and E ≤ 37 have been started.

## 021 and 013 in the search

Question: do they cut partial graphs for the 479 flat structures with 12 and
13 bases on 29 rays?  They cut none of 7506 sampled nodes from 118 random
descents, with 0 to 23 extra right angles.

 * k(x) + k(y) ≤ T − 4 is rule 2 in another form; the search has it.
 * Even the best prices for each node separately, from a linear programme in
   floating point, cut nothing.  The largest possible E was at least 4 above
   the lower bound of 013 with 12 bases, and 8 with 13.
 * What would help is a better **lower** bound on E:

| E at least | nodes cut, 12 bases | 13 bases |
|---:|---:|---:|
| 30 | 0 | 0 |
| 32 | 0 | 1.4 to 1.7% |
| 34 | about 2% | 13 to 14% |

013 gives 22 to 28 with 12 bases and 16 to 22 with 13, in our first sample.

## 003 with linear rules: a small statement that may be provable

Write c(p,x) for the squared cosine, 1 for p = x and 0 on a right angle.
Take only these rules, for every ray p:

 1. the three values of a base add up to 1;
 2. c(p,x) + c(p,y) ≤ 1 if x and y are at a right angle;
 3. the five values of a ring of five add up to at most √5.

They have no solution on any of 417 different uncolourable graphs with 11
bases on 29 or 30 rays and no ring of four, the ones we know.  There is an
exact certificate for each (in fractions, with 161/72 for √5), 7 to 95 rows,
checked by two programs.  **Is this true for every such graph with 11 bases?**
Then no system with 11 bases on 29 rays exists.

It is false with 17 bases: one graph with 28 rays has a solution, and needs
the rule that the five diagonals of a ring add up to at most 2.  Your
inequality (a) in 003 follows from rule 1 and two inequalities for odd closed
walks, of which rule 3 is the case of length five.  Adding up (a) over all
rays cannot give a contradiction, so a proof has to use a few rays at a time.
Shortest example, two rays:

 * ray 2 is joined to 0, 17 and 23 and sees the ring 3, 4, 19, 25, 24.  The
   bases {0,3,4} and {23,24,25} give c(2,3) + c(2,4) = 1 and
   c(2,24) + c(2,25) = 1, so c(2,19) ≤ √5 − 2, and with base {17,18,19}
   c(2,18) ≥ 3 − √5 = 0.764;
 * ray 18 is joined to 6 and 21 and sees the ring 1, 2, 22, 20, 5.  In the
   same way c(2,18) ≤ √5 − 2 = 0.236.
