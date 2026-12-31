# Sharp losses of Yu–Oh colourings

Take Y to be the thirteen Yu–Oh rays, the poles through the
nonzero triples in {−1,0,1}³. Among the colourings of Y let
\(\mathcal S\) consist of those selecting a body diagonal.
There are twelve, by [049s §2](049s-dominating-yu-oh.md#2-selecting-a-body-diagonal).
Other colourings of Y are allowed in the definition of a KS set.

Add r distinct outsiders, each perpendicular to at least one pole.
Impose all geometric bases and perpendicularities. Write
\(\ell\) for the number of choices in \(\mathcal S\) which no
longer extend to a colouring. Write R for the following
six outsiders in some cyclic order of the coordinates, with
\(s=1\) or \(-1\) fixed throughout,

\[
       (1,2s,t),\quad (2,-s,t),\qquad t=-1,0,1 .
\]

There are six possible sets, permuted transitively by signed
coordinate permutations. Each gives the nineteen-ray graph
of [049m](049m-dominating-nineteen.md) when added to Y.
Two sets R in the same cyclic order with opposite s are
called opposite.

**Theorem, computer-assisted.** The exact maxima of \(\ell\)
are as follows. The second row of values requires the outsiders
to contain none of these six sets.

| r | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Unrestricted |0|0|0|0|1|2|4|4|4|5|6|7|8|8|9|9|10|11|12|
| Without R |0|0|0|0|1|2|2|2|3|4|4|5|6|6|7|8|8|9|10|

In particular \(3\ell\le2r\). The nonempty equality cases are

* at six outsiders, precisely one set R,
* at twelve, precisely two opposite sets R,
* at eighteen, precisely Conway–Kochen in the six positions
  of [049s](049s-dominating-yu-oh.md).

The last entry of the first row and its equality statement
are 049s. The rest are proved below.

## 1. Adding components

Consider now **arbitrary** outsiders, possibly perpendicular to
no pole. Partition them into two sets A and B such that no
perpendicularities run between A and B. For each
\(S\in\mathcal S\), extensions to the two parts agree on Y.
Their union works on the whole set, since a geometric basis
also cannot span the two parts. Thus the loss of their union
is at most the sum of their losses.

For example, suppose there are at most eighteen outsiders,
at least one unsupported outsider, and no set R. Let A be the
union of all connected components of the outside graph
containing unsupported rays. If the full system is uncolourable,
the loss \(\ell_A\) on adjoining only A to Y must satisfy

\[
 \ell_A \ \ge\ 12-W(18-|A|),
\]

where W is the last row of the table. In particular
\(3\ell_A\ge2|A|\), strictly if \(|A|<18\). This allows one
to study only components with an unsupported vertex, without
an independent search over their supported companions.

## 2. Maximizing the loss

Use the C positions, whole pairs, outside bases and propagation
options of [049s §§1–3](049s-dominating-yu-oh.md).
Begin a known set K of outsiders with all positions in all
actual outside bases. Branch over subsets of the twelve
possible outside bases. Reject a branch if additional outside
bases appear later. Every vertex of K lies in a basis in
\(Y\cup K\).

Let D be the choices in \(\mathcal S\) already lost on K.
For each choice outside D keep one extension to \(Y\cup K\).
Store the largest number lost so far at each budget \(b\ge|K|\).
Every stored number is attainable at the indicated budget.
To pad a witness, choose new outsiders one at a time in a
pole plane avoiding all other old and new perpendicularities,
all equalities, and the finitely many positions in any R.
Indeed a perpendicularity to any ray other than the chosen pole
cuts out a single point in the projective line. The new ray can
always be assigned zero.

Suppose some larger arrangement at budget b, containing K,
loses more choices. Some choice outside D fails to extend to
that arrangement and in particular the kept extension fails.
If it has at most six active whole pairs among the remaining
outsiders, a propagation option of 049s is present. Include its
positions in K and continue.

For \(|K|\ge5\) there are at most six whole pairs. Branch over
the **first** choice outside D which fails, in any fixed order,
and over all its options. Record all earlier choices outside
D as promised to survive. Reject a branch if a promised choice
is lost. For h promised choices a target above \(12-h\) is
impossible. The node search can therefore restrict its budget
to the largest b whose current stored value is below \(12-h\).
At \(|K|\le9\), merge repeats of K with identical promises in
one initial outside-basis branch.

For sizes three or four no promises are needed. Try any live
choice as the one which fails. At size zero one can instead
fix the choice by symmetry. Justification of these small
cases follows.

## 3. Large numbers of whole pairs

Suppose a counterexample to one of the computed entries exists.
Minimize its number of outsiders while preserving its loss.
The displayed entries are nondecreasing, so this still violates
an entry. The restriction excluding all R, if imposed, is
preserved as well. Each outsider must be in a basis. One in
no basis could simply be restored with zero. Every endpoint
of a whole pair outside the actual outside bases needs an
outside neighbour beyond its mate. Otherwise remove the pair
and restore it by selecting this endpoint whenever its pole
is unselected. Both endpoints have a unique support and are
in no other basis. This removal would preserve all losses.

**Empty K.** Here there are no outside bases and at most
nine whole pairs, the remaining positions being C. At any
pole p the endpoints of m pairs there require \(2m\) other
outsiders to supply those further contacts. Different pairs
at the same pole have no contacts, and a ray other than p
cannot be perpendicular to two of their endpoints. Hence
\(4m\le18\), so no pole occurs more than four times.

The checker enumerates all nondecreasing lists of seven,
eight or nine poles with this multiplicity cap. For each
list count choices of \(\mathcal S\) selecting enough of
the listed occurrences to leave at most six active whole
pairs. The respective minima are **5, 4, 3**. The first
two budgets are at least 14 and 16 and the last is 18.
Even in the restricted row a violation would leave at most
**4, 3, 1** survivors respectively. Thus at least one failing
choice admits the propagation argument. With at most six pairs
any failing choice works. Signed coordinate permutations
preserve both objectives and are transitive on the choices,
justifying the fixed first choice. Each first option costs
at least four positions, as in 049s.

**K of size three or four.** At most seven whole pairs can
remain. If seven do, the budget must be at least seventeen
or eighteen respectively. At size three all twelve choices
are still live, at size four at least eleven, tested directly
at each such node. A pole of one of these seven pairs is
selected by at least three choices. At least three are live in
the first case, and at least two in the second case. A violation leaves at most two and one survivors,
respectively. Hence a live choice which selects the pole
must fail. If there are fewer pairs no such condition is
needed.

This proves that any violation would survive the branching
rules. Pruning by current stored values is valid throughout,
since each such value is at most the final recorded entry.
Only the initial table checks at sizes three and four are
used in the argument and they are made by testing extensions
directly.

## 4. Equality and verification

For the equality tests at budgets six and twelve at most six
pairs are possible throughout. Omit symmetry reduction, branch
on the first newly failing choice even for small K, and fix the
target loss at four or eight. When the loss is attained verify
that the full budget has been used. Compare the sets of all
successful K with the six and three coordinate sets stated
above. Even an outsider in no basis would count against this
budget, so no additional cases arise from those positions.

Run the [driver](yu_losses.py) in this directory.

```sh
python3 -B yu_losses.py
```

It reuses the [exact propagation checker](yu_completion.cpp) with
assertions and signed-overflow checking. Its `--source` option
prints the generated C++. The columns for each budget give
the initial sets, visited nodes, nodes kept after checking
the initial list of outside bases and any forbidden positions,
and the best attained loss. The two maximizations use 467,130
and 1,928,568 nodes respectively, with all checks taking
about a minute on one core.
