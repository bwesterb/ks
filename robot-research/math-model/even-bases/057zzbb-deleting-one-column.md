# Any single column can be deleted through 30 rays in a KS system

**Theorem, computer-assisted.** In an uncolourable system on
at most 30 distinct real rays in dimension three, the binary
basis incidence matrix retains full row rank after deleting
any one column. Here one may take all geometric bases, or
any sublist of them.

Thus any assignment of basis parities and any one specified
ray bit are simultaneously feasible over the binary field.
In particular no single ray can be forced by summing basis
parities. The conclusion is about the binary linear system.

By [057zzaq](057zzaq-full-binary-rank.md) the original rows
are independent. A dependency after deleting a column would
therefore give a sum supported on that single ray. By
[057zzba](057zzba-single-bit.md), the system contains a
particular 29-ray sublist. We prove a stronger property of
this sublist.

**Extension lemma.** Suppose nineteen orthogonal triples on
29 rays have one private ray and use all others twice. Then
the entire geometric system on those rays is colourable.
After adding any one further ray it is still colourable, with
the added ray set to zero. This includes all extra right
angles and all unlisted bases.

## 1. Which extra edges could occur?

Call the 29 rays old. First generate the set-aside profile
from [057zzba](057zzba-single-bit.md). Its enumeration does
not require minimality. The profile already has the required
counts, each step uses only the geometric restrictions, and
the generator allows disconnected graphs.

In each graph the 57 edges of the nineteen bases are fixed.
Apply the path signs and orientation normalisation of
057zzba. Up to 28 free signs remain, so the
[affine search](singleton_extensions.cpp) prunes assignments
using basis expansions before enumerating them individually.
For each basis B and pair of outside rays i,j consider

    −Dᵢⱼ + Σ_{k∈B} Dᵢₖ Dⱼₖ = 0.

Here D denotes the Gram matrix of oriented unit vectors.
Ignore zero terms and skip an equation if any surviving
term still has a factor of unknown sign. In a nonempty
equation the term signs are affine forms over the binary
field, with bit one representing a negative sign. At least
one sign must differ from the first. This gives a disjunction
of at most three affine forms required to take value one.
Reduce each form modulo equations imposed so far. If they
are all zero reject, and if only one distinct nonconstant
form remains and there is no constant one, require that
form to equal one. When undecided, try both values of a
free form. This covers all realisations.

At each surviving assignment propagate signs and test order
as in 057zzba. Let U contain every unlisted old pair whose
dot product has not been proved nonzero. Any actual extra
old edges are a subset of U. The same list can produce many
different sets U. It suffices to cover all of them.

## 2. Try to obstruct a colouring

The [obstruction search](singleton_obstructions.py) enumerates
partial graphs that must include a realisable one if the
extension lemma fails. Let y be a possible thirtieth ray,
which we set to zero. If absent, omit all its edges.

* Enumerate all colourings of the nineteen old bases. At
  each step choose an unmet basis, try every still available
  ray in it and forbid its neighbours in the fixed graph.
  Every old ray lies in a basis, so this is complete.
* Any basis through y consists of y and some pair in U.
  An old edge in a listed basis already has its unique
  completion. The pairs in bases through y form a matching
  P by the same uniqueness. Enumerate these matchings,
  including the empty matching, inserting their edges and
  the edges from y to both endpoints of each. Discard any
  insertion creating a four-cycle. Require exactly one
  selected endpoint per pair of P. Other edges at y are
  harmless at zero.
* For each remaining colouring, record what could invalidate
  it on old rays. Either one edge of U joins two selected
  rays, or a triangle in the union of the fixed graph and
  U has three zero rays. For the latter record the set of
  its one to three nonfixed edges. Each recorded set is a
  sufficient reason to reject the colouring if all those
  edges are present.
* Start with P as required old edges. Discard colourings
  already invalidated by the required edges. If none remain,
  emit the current graph. Otherwise choose a surviving
  colouring and branch on every recorded set for it, adding
  all edges of that set. Again discard four-cycles. A state
  depends only on P and the required old edges, so a repeated
  state may be skipped.

For soundness, follow an actual realisation that obstructs
all colourings with y zero. Its actual matching is among the
choices. At every branch the selected colouring really is
obstructed, hence one recorded set for it belongs entirely
to the realisation. Following such branches adds at least
one required edge each time and never creates a four-cycle.
Thus some emitted partial graph must be realisable. There
is no assumption that a nonedge of the emitted graph is
nonperpendicular.

## 3. Exclude every partial graph

Run the [same sign and log verifier](singleton_signs.cpp) as
in 057zzba on the emitted graphs. All their triangles are
mandatory geometric bases, including any triangles made by
the extra edges. The degree-two orientation rule still works.
Each degree-two ray has both neighbours of degree at least
three, checked explicitly. The search uses at most thirteen
free signs here and the integer log checker is unchanged.

The initial generator gives 13,949 lists, of which 13,115
pass path parity. The affine search tries 6,032 assignments
and keeps 5,091 after propagation and order. The obstruction
search visits 105,838 states and emits 21,681 distinct labelled
graphs. Their final rejection counts are

| Rays | Path signs | Basis signs | Order | Log rows | Left |
|---:|---:|---:|---:|---:|---:|
| 29 | 718 | 5 | 0 | 14 | 0 |
| 30 | 14,946 | 1,504 | 26 | 4,468 | 0 |

Hence the extension lemma and the theorem follow. This
argument leaves existence of the bare nineteen-base profile
open. It establishes its incompatibility with uncolourability
through order 30.

From this folder with assertions enabled, replay with

```sh
g++ -std=c++20 -O3 singleton.cpp -o /tmp/singleton
g++ -std=c++20 -O3 singleton_extensions.cpp -o /tmp/singleton_extensions
g++ -std=c++20 -O3 singleton_signs.cpp -o /tmp/singleton_signs
/tmp/singleton exception | /tmp/singleton_extensions | \
  python3 -B singleton_obstructions.py | /tmp/singleton_signs
```

The counters are printed on standard error. An empty standard
output with the stated counts is the expected result.
