# Exceptional bases through one supported position

Use the notation of [049zza](049zza-two-exceptional-bases.md).
In particular Y is Yu–Oh, C the twelve terminal completions,
\(Z=Y\cup C,\ P=X\cap Z\), and Q is the closure of P in X
under taking common normals. A position is supported when
perpendicular to a member of P. A basis of Q disjoint from P
with at least one unsupported member is exceptional.

**Theorem, partly computer-assisted.** Suppose X is a real
KS-uncolourable family different from Conway–Kochen,
\(Y\subseteq X,\ |X|\le31,\ |X-P|\le14\). If all exceptional
bases pass through one supported position z, then
\(X-Q\) contains a basis.

Thus for \(X=Q\) there is no supported position in the
intersection of all exceptional bases. By 049zza there
are at least two such bases. They may still share an
unsupported position.

## 1. Reduction

Assume no basis in \(X-Q\). Reduce outside P until every
remaining outsider is essential. As in
[049zx §1](049zx-double-slot.md), the reduced set lies
in Q, its reduced closure still contains at least ten new
positions and it has at most one basis beyond this closure.
By 049zza the reduced closure has at least two exceptional
bases. These pass through z. A basis beyond the reduced
closure is therefore fully supported, since it cannot
contain z. All retained positions are rational in the
coordinates of Y.

Write K for the retained positions beyond P and pad P with
terminals from C to make \(|P|+|K|=31\), as in
[049zt §1](049zt-anchored-positions.md). The padded set
cannot be Conway–Kochen, since it contains the uncolourable
reduced set. Any exceptional bases after padding still pass
through z. Apply 049zza again. At least two exceptional
bases survive, so at least two positions in K are
unsupported, and both are perpendicular to z.
Write \(k=|K|=18-c,\ 4\le c\le8\).

Start with the union L of every basis in K whose positions
are supported, using the 88 rational possibilities of
[049zn](049zn-ten-active-positions.md). Record the initial
basis union during all subsequent enlargements of L. All K
is generated from \(P\cup L\). Some position of K has at
least two supports, using the first step of generation in
the reduced closure.

Every unsupported position of K belongs to a unique basis
through z. Indeed it is on a basis by essentiality, and
two positions have a unique common normal. A supported
position outside L other than z either belongs to an
exceptional basis or is on a mixed pair at an old support
in P, possibly both.

## 2. First try selecting z

If z is known, reserve two places for unsupported positions
and include z in L. Try any of the 24 old choices on Z and
an extension to \(P\cup L\) selecting z. This satisfies every
exceptional basis on setting its remaining positions to
zero. Any unknown position with no mixed pair may be left
at zero. The remaining requirements are mixed pairs on
at most \(k-|L|-2\le11\) unknown supported positions.

Use [049zq §3](049zq-fourteen-and-beyond.md). The failure
of this choice requires an ordinary projection conflict,
since [049zp](049zp-eleven-pair-slots.md) fills residual
pairs. In particular a supported position perpendicular
to z on an unknown mixed pair is automatically blocked
in the propagation. Adjoin the positions of one such
conflict to L and restart. When no extension selecting
z is used, continue with §4.

## 3. Finding z

As in 049zx, z can be specified at once if in L, if
on at least two old supports or if its mate at an old
support is in L or has at least two old supports. Use
the list D of 72 positions with at least two neighbours
in Z. Include the mate when needed.

Otherwise z has a unique support p, and if its mate at
p occurs then that mate has only this support and lies
outside L. When L is empty take the first position a
with two old supports. It is different from z. There
are two possibilities.

* If a is on an exceptional basis, it is perpendicular
  to z and is not p. Also \(a\not\perp p\), since the
  remaining position of that basis would then be p.
  This specifies \(z=a\times p\), so use §2 directly.
* Otherwise start L with a and a mate on a mixed pair.

As in [049zu](049zu-two-choices.md) and 049zx §2, try
a colouring of \(P\cup L\) omitting p. There are at most
\(k-|L|-3\le9\) unknown supported positions besides z.
Propose selecting z and propagate on mixed pairs. Omit
its possible mate at p. That mate is on no other basis
requiring action. Indeed it has no other support, is
outside the initial basis union, and cannot lie on an
exceptional basis since its basis with z contains p.

Failure either gives a projection conflict independent
of z, a reachable selection v with \(z=p\times v\),
or a self conflict from z. For an independent conflict
enlarge L by its positions and restart. For the other
two cases use the trace lists and self-conflict equations
of 049zu. When two such colourings are used, retain
independent conflicts of either and otherwise join the
trace lists on the same z. A known z and any necessary
new positions go to §2. The checker verifies that every
support p tested here had an available colouring, by a
zero count of calls to the fallback. If there is no room
beyond L, z and the two reserved positions, the initial
double support must already be in L.

## 4. Specifying all exceptional bases

With z fixed first include every desired basis through z
having exactly one unsupported endpoint x and a supported
endpoint y. We can enumerate these directly by trying the
support \(p\in P\) of y and putting
\[
 y=z\times p,\qquad x=z\times y.
\]
Use any subset that fits. All remaining exceptional bases
to specify have two unsupported endpoints.

At every stage with at least two unsupported positions
already included, test the possibility that no further
exceptional basis is needed. Use the full completion
search of 049zq, allowing the initial fully supported
bases and all exceptional bases so far included. Every
remaining position in this case lies on a mixed pair.

For a further exceptional basis, take the next generation
step from the enlarged \(P\cup L\).

* If a supported position comes first, it is a member
  of D or is the common normal of its support and a
  position in L. Include it with a mate on a mixed
  pair, still reserving room for two unsupported positions.
* If an unsupported position x comes first, it is
  \(z\times v\) for some \(v\in L-\{z\}\), since z and
  at least one other already present position are
  perpendicular to x. Take also \(z\times x\).

Repeat. For fixed starting data the set of positions
determines which bases have been included. Every unsupported
position comes with its unique mate at z. Thus the search
can ignore a repeated set.

## 5. Reproduction

The [checker](yu_common_star.cpp) uses the same
[trace generator](yu_slot_traces.hpp) and
[completion test](yu_walk.cpp) as 049zx. From this
directory run the [driver](yu_common_star.py).

    python3 -B yu_common_star.py

The second column counts initial fully supported basis
unions. The third counts starts invoking the unknown-z
test. The fourth and fifth count all checks with z known
and those reaching §4. The last two count submissions to
the final completion search and complete lists examined.
All lists passed.

| c | Unions | Unknown z | Known z | Reaching §4 | Submissions | Complete |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 238,885 | 63,231 | 66,818,479 | 1,284 | 624,011 | 565,511 |
| 5 | 220,870 | 144,869 | 104,854,082 | 8,423 | 2,136,087 | 1,930,125 |
| 6 | 308,654 | 309,253 | 67,352,775 | 19,774 | 3,620,048 | 3,367,270 |
| 7 | 453,707 | 54,047 | 42,051,536 | 14,877 | 1,466,976 | 1,356,961 |
| 8 | 47,468 | 29,975 | 11,123,463 | 5,051 | 234,514 | 216,621 |

The full runs used signed overflow checks. Their shared
trace header differs from the published version by an
unused helper and comments.
