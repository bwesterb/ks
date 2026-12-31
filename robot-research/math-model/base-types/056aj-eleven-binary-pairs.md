# Eleven binary pairs still suffice for extension

**Hand theorem.** Prescribe a real ray x at one in dimension
three. Impose all perpendicular pairs. In a list of at most
**twelve** orthogonal triples suppose at most one consists
entirely of active rays, meaning distinct from x and
nonorthogonal to it. Then a colouring exists.

This extends [056ai](056ai-ten-binary-pairs.md) by another pair.
We use the same projection graph. The three labels reaching a
common long option give two projection paths entering it, after
possibly replacing that option by an earlier branching point.
A short path forces a large count for the **other** label.
This lets us count the one- and two-label options available
before the first three-label option.

## 1. The labels

Suppose no colouring exists. As in 056ai, there must be a full
triple, with roots a,b,c in planar slope coordinates at x.
There must be exactly eleven distinct binary pairs of active
choices. Put h(a) = 1/(1+|a|²) and similarly at b,c, so
h(a)+h(b)+h(c) = 1.

Use §1 of 056ai. Order the binary pairs Tᵢ,Sᵢ by nonincreasing
length of their long options Tᵢ. Label Tᵢ by the roots reaching
it in the directed graph. We have an edge from a root or an
earlier long option to Tᵢ when its slope dot product with Sᵢ
is −1. Along an edge the new vector is the orthogonal projection
of the old one onto its line. Label sets can only grow along a
path.

Each Tᵢ has at least one label. Otherwise remove the pair and
apply 056ai. Keep the chosen root and choices in its reachable
pairs, restoring every other pair by its short option as in
056ai §1. This gives a colouring, impossible.

Write kᵣ for the number of long options with label r for
each root r. We have the following strict upper bounds on
h(r) according to kᵣ, from 056ai §1 with one further entry
calculated in the same way.

| kᵣ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Bound | .113 | .201 | .258 | .297 | .3254 | .347 | .364 | .3773 | .389 | .398 |

Consequently

    kᵣ ≥ 4,        K = kₐ+k_b+k_c ≥ 20.                            (1)

Indeed .201+2·.398 < 1 and at total nineteen the split 6,6,7
maximises the sum, less than one. The table has decreasing
first differences. Similarly if K ≤ 20, at most one of the
indices reaches eight. The best split with two such indices
would be 4,8,8, giving .258+2·.364 < 1.

Call a long option with labels a,b only a double ab, with a
only a single a, and with all three labels a triple. Let t be
the number of triples, s the number of singles, and sᵣ the number
of singles r. Thus

    K = 22+t−s.

## 2. Two angle estimates

For two of the roots a,b use R = |a| |b| and α = arccos(1/R).
If h(c) < M, then

    R² = 1 + h(c)/(h(a)h(b)) < 1 + M/(.398 · (.602−M)).             (2)

Indeed h(a),h(b) < .398 and their sum exceeds 1−M, so expand
(.398−h(a))(.398−h(b)).

**First double.** If there is a double ab, then sₐ+s_b ≥ 1.
If sₐ+s_b = 1, then **k_c ≥ 8**.

To prove this take the first double ab. Trace paths to it from
a and b. Before the double, only singles a,b can be used, since
labels persist. Both paths cannot be single edges. Their common
target would have short option perpendicular to two roots,
thus equal to the third, impossible by length. With just one
single available, there are three steps between the roots.
Their angles sum to at least π−α, the smaller separation of
the roots, and their cosines multiply to at least 1/R by
telescoping toward the common target. As in 056ah §3, put

    u = R cos³((π−α)/3) ≥ 1.

Then (4u+1)³ = 27R²u. This requires R² ≥ 125/27 by monotonicity
on u ≥ 1. It contradicts (2) with M = .347 if k_c ≤ 7.

**First triple.** Suppose t ≥ 1 and take the first triple.
Use the tree of 056ai §2 leading to that option. Rename the
roots so a,b have the extreme lifted angles in the tree. Let
d be the number of edges on their path. This path can include
only the two roots, the terminal triple and options earlier
than it, and among singles only those of a,b. Hence

    d ≤ 13−t−s_c.                                                   (3)

The tree gives d angles with sum at least π+α and cosine
product at least 1/R. By concavity of log cos this requires

    log cos α − D log cos((π+α)/D) ≤ 0                              (4)

for any integer D ≥ d with D ≥ 10, by padding with zeros.
Here are strict contradictions to (4) whenever d ≤ D and
h(c) < M in the indicated row.

| D | M | Upper bound R₀ for R by (2) | Lower bound u for arccos(1/R₀) |
|---:|---:|---:|---:|
| 10 | .398 | 2.44 | 1.14 |
| 11 | .3773 | 2.30 | 1.11 |
| 12 | .347 | 2.11 | 1.07 |

For clarity the left side in (4) is concave in α on the interval
from zero to arccos(1/R₀), since its second derivative is
−sec² α + sec²((π+α)/D)/D < 0. It is positive at zero. At
the other endpoint use the following rational checks on the
three rows with y = (3.14+u)/D.

    R₀ (1−u²/2+u⁴/24−u⁶/720) > 1,
    R₀ (1−y²/2+y⁴/24)^D < 1.

The first gives the asserted lower bound u and the second
gives positivity. Thus only **d = 11 with k_c ≥ 10**, or
**d = 12 with k_c ≥ 8**, is possible.

## 3. Counting the first triple

Suppose first d = 11. Then t+s_c ≤ 2 and k_c ≥ 10. Thus at
most one option lacks label c.

* If s_c = 0, the first long option must be a single, say a.
  No single b or double ab can then occur. Without singles b,c
  a double bc cannot occur either. This leaves k_b ≤ t ≤ 2.
* Otherwise t = s_c = 1. At least one of a,b has no single,
  say b. Since k_b ≥ 4, a double bc must occur. The first
  double estimate gives kₐ ≥ 8. If there is a second single,
  then K ≤ 21, contradicting 8+4+10 = 22. If the single c
  is the only one, double ab is impossible. A double ac must
  occur, so k_b ≥ 8 too, again impossible.

Next suppose d = 12. Then t = 1, s_c = 0 and k_c ≥ 8.
At most three options lack label c. There must be a double
ac and a double bc. For example, without ac, label a could
appear only on the triple and on up to three options missing
c. To reach kₐ ≥ 4, all three must contain a. But a double
bc is needed for k_c ≥ 8 and requires a single b, impossible.

Both a and b now have singles. Also **there is no double ab**.
Indeed the twelve-step path uses all eleven long options. On
each of its two directed arms at most one type of double can
occur, since label sets only grow. The two types ac and bc
already exhaust this allowance.

Thus s = sₐ+s_b is two or three. If both counts are one,
the first double estimate gives kₐ,k_b ≥ 8 in addition to
k_c ≥ 8, whereas K = 21. If s = 3, at least one of kₐ,k_b
is again at least eight, whereas K = 20 cannot accommodate
two such indices. This rules out every triple.

## 4. No triples

Now K = 22−s, so at most two singles occur. If all singles
have the same label a, there can be no double bc. Then
kₐ = 11 and k_b+k_c ≤ 10. This fails by .398+2·.297 < 1.

The only case left is one single a and one single b. Here
K = 20. Both ac and bc must occur. Without ac every option
except the single a would have label b, giving k_b = 10
and kₐ+k_c = 10, again impossible. Likewise for bc.
The first double estimate now gives kₐ,k_b ≥ 8, the final
contradiction.
