# Closing at four terminal completions forces a new basis

Use the notation of [049zd](049zd-fourteen-rays.md). Thus Y is
the Yu–Oh set, C is the set of twelve possible terminal
completions of height two and \(P=X\cap(Y\cup C)\).
Let X contain Y, with \(|X|\le31\) and \(|X\setminus P|\le14\).

Call a subset Q of X closed in X if every ray of X with two
distinct neighbours in Q is itself in Q. Equivalently, whenever
two members of Q have their common perpendicular in X it too
belongs to Q.

**Theorem, computer-assisted.** Suppose \(Q\supseteq P\) is
closed in X and X is uncolourable. Then Q has a basis meeting
\(K=Q\setminus P\).

Apply this to the smallest closed subset containing P,
obtained by repeatedly adjoining available common perpendiculars.
Every position so obtained is rational in coordinates of Y.
Also any basis meeting K contains at least two members of K.
In fact no member of \(X\setminus P\) completes a perpendicular
pair within P, by the description of C in 049zd. Thus for an
uncolourable X the process generates at least two new rational
rays and a new basis. In particular this holds if X contains
one of the covered 17-ray obstructions of
[073](../three-colours/073-seventeen-to-need-four.md).

The proof uses the freedom to set **one** additional ray to
one, in addition to the 24 choices of 049zd. It does not impose
rationality on K.

## 1. Keeping the additional rays at zero

Suppose Q has no basis meeting K. If K is empty apply 049zd.
Otherwise every old choice on P extends to Q by setting K to
zero. Retain all of Q and minimise the uncolourable system by
deleting other rays. Closedness is preserved. As in 049zd call
the remaining outside graph H, of order h. Again it has minimum
degree at least two and

\[
      3\le h\le13,\qquad
      |K|\le\min(14-h,18-h-|P\cap C|).
\]

Search H, mixed matchings M and their roles as in 049zd.
Give each role one of 26 labels, either its support in P or
a blank. A blank may stand for a support in K or no support
at all. A role on a matched edge must have a support, as must
a singleton role of degree two. Call these roles required.

The signed rows of 049zd §2 still apply, using all blanks
as unselected. The early test for A empty and at most two
roles in B still works. For B empty with one role in A,
that role must be blank. Use the same distance tests on
nonblank labels. Use also the 506-entry list of 049zd §3
on triangles carrying three nonblank labels. When at most
one label of a triangle remains to be determined this can
exclude some nonblank labels. Here we omit the paired
triangle test.

At any stage the required roles already forced blank must
be coverable by at most \(|K|\) classes. Roles whose vertices
are at distance one or two in H cannot be in the same class,
by 049zd §1. Test the bound above on \(|K|\), counting only
members of C required so far. Reserve at least one place for K.

## 2. Selecting one additional ray

At a complete labelling consider the classes of blank roles
having a common support in K. Enumerate disjoint classes
covering all required blank roles. Allow each class to include
optional blank roles too. It suffices to include the classes
that meet the required roles.

Consider such a class V and its support \(k\in K\). Test
the rows of 049zd §2 again. This time count every role in V
as having a selected support and all other blanks as having
unselected support. For each row collect the old choices
which select all labels in A and none in B. Let \(D(V)\)
be their union over the rows. The reduction of rows in
049zd is still valid. A dropped row contributes only a subset
of what the smaller row already contributes.

**Necessary condition.** Every choice in \(D(V)\) must
select a member of \(N(k)\cap P\). Indeed, otherwise that
choice on P together with k alone from K is a colouring
of Q. By the definition of the class V, the selected labels
on all roles then agree exactly with this row test. The
corresponding choice on H would complete the colouring.

Let \(U\subseteq N(k)\cap P\) be an inclusion-minimal set
meeting every old choice in \(D(V)\). If \(D(V)\) is empty,
take U empty. If U has two or more elements, they include
two nonperpendicular positions in Z whose common perpendicular
is outside Z. Here \(Z=Y\cup C\) as in 049zd. Enumerate all
such pairs, take the members of Z perpendicular to the common
normal, and try every subset of size at least two. Together
with the 25 singletons this gives 169 possible nonempty U
before testing the covering condition.

The budget must allow one additional ray for each class and
all C positions occurring in the chosen sets U. Apply the
four-cycle test. In particular no member of U can be the
label of a role adjacent to the class. Construct the graph
of Y, all required C positions, one additional vertex per
class and H. Include for each additional vertex its edges
to the corresponding U and all vertices of the class.
Other omitted positions or contacts can only weaken the
[squared-cosine interval test](../squared_intervals.hpp).

## 3. Reproduction

Use the files of 049zd §5 and run
```sh
g++ -std=c++20 -O3 -march=native -fsanitize=signed-integer-overflow \
    -fno-sanitize-recover=all -DKS_SILENT -I.. yu_closed.cpp -o "$work/silent"
cat "$work/labels" "$work/g11" "$work/g12" | "$work/silent"
cat "$work/labels" "$work/g13" | "$work/silent"
```
The extra routines are in [yu_silent.inc](yu_silent.inc).

| h | Assignment nodes | Complete labellings | Interval tests | Unresolved |
|:---|---:|---:|---:|---:|
| through 12 | 6,396,286 | 739,699 | 523,813 | 0 |
| 13 | 306,525,383 | 8,459,184 | 9,816,536 | 0 |

An interval test is counted for every remaining class and
support assignment. The interval depth is one.
