# At multiplicity sum seven at least five bases are interior

**Theorem, computer-assisted.** Suppose a ray-critical KS family
of 29 distinct real rays in dimension three has fourteen geometric
bases. Use all perpendicularities. Write r(x) for the number of
bases through x and k(x) for the number missing x and containing
a neighbour of x. On every basis F with multiplicity sum seven,

    Σ_{x∈F} k(x) ≤ 12.

Thus among the nine bases disjoint from F, at least five use
only rays with three nonzero coordinates in F.

## Proof

By [092i](092i-four-interior-bases.md) the number g of these
interior bases is at least four, and g = 17 − Σ k(x) by
[092g](092g-three-interior-bases.md). If equality g = 4 occurs,
choose such an F. The other five disjoint bases each have
one slot in a coordinate plane. There are at most three such
slots per plane. The multiplicities in F must be 331 or 322
by [092h](092h-no-fourfold-at-fourteen.md).

Apply the search of 092i to this new number of interior bases.
For **every** basis of multiplicity sum seven the running lower
estimate of the k sum may reach thirteen, never fourteen. This
uses only 092i. The tests on the other bases are unchanged.

| Type | Words | Generator visits | Records | Nodes | Branch rows |
|---|---:|---:|---:|---:|---:|
| 331 | 692 | 639,887,090 | 256,725,151 | 1,369,243,524 | 842,775,583 |
| 322 | 1,757 | 1,421,806,188 | 673,591,695 | 5,225,850,190 | 3,332,614,382 |

No interval tests were reached. No case remains.

## Effect on the archive

Use the basic extra-neighbour reservations of 092i. The
gap-four entries in [count_gap.py](count_gap.py) are 11,017
patterns with a 331 basis and 10,905 with a 322 basis and no
331 basis. This leaves **60,059 of the previous 81,981**
patterns. Equivalently 36.7% of the original 163,604 after the
older filters remain. These counts give every pattern equal
weight regardless of the cost of the extra-pair search.

## Replay

[transfer.py](transfer.py) connects the two C++ programs made
by [ranked_nine.py](ranked_nine.py) by passing the signed plane
labels and ordered basis slots directly to the residual search.
It eliminates the intermediate text stream. Use assertions,
Bash and a C++20 compiler.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/four.XXXXXXXX")
python3 -B transfer.py "$w"
for t in 331 322
do
    python3 -B nine.py "$t" 4 4 | "$w/run14" "${t}29" stream
done
python3 -B count_gap.py
~~~

The calculation used 72 and 171 batches. We regenerated both
multisets of words, checked coverage with multiplicity and
verified that each batch consumed every generated record. The
combined source and log-order header match the replay. On one
test word of each type the separate programs gave exactly the
same counts as the combined one. To use the separate programs
run the commands of 092i with arguments 4 4 in place of 3 3.
