# At multiplicity sum seven at least four bases are interior

**Theorem, computer-assisted.** Use all perpendicularities and
all fourteen geometric bases of a ray-critical KS system on 29
distinct real rays in dimension three. Let r(x) count bases at
x and k(x) count bases missing x but containing a neighbour of
x. At any basis F with sum of multiplicities seven,

    Σ_{x∈F} k(x) ≤ 13.

Equivalently **at least four bases are entirely interior to F**.
All three coordinates of all their rays must be nonzero in F.
The bound also applies while assigning extra pairs.

By [092g](092g-three-interior-bases.md) the number g of such bases
is at least three, with g = 17 − Σ k(x) at F. If g = 3 is possible,
choose such an F. No basis of multiplicity sum seven can have a
larger k sum. By [092h](092h-no-fourfold-at-fourteen.md) the only
remaining types at F are 331 and 322.

Use the generator and residual search of 092g with the extra
rules of 092h §2. Use **all** types of sum seven for the ranking.
In the notation of 092g there are six side bases, with at most
three in each plane. Generate all side counts subject to the
generator tests of 092g. There is no 421-specific restriction on
the side counts. For any basis of multiplicity sum seven impose
the upper bound 14 on its k sum from the previous result. In
particular, no stronger bound from the conclusion is used.

| Type | Words | Generator visits | Records | Nodes | Branch rows |
|---|---:|---:|---:|---:|---:|
| 331 | 601 | 143,500,103 | 76,559,448 | 802,158,311 | 519,661,794 |
| 322 | 1,697 | 364,862,290 | 203,130,804 | 2,884,497,437 | 1,890,979,656 |
| 421 | 547 | 133,939,786 | 24,572,756 | 289,233,752 | 188,259,718 |

The 421 row is an independent check at g = 3 and is unnecessary
if using 092h. No interval tests were reached. No case remains.

In the 14-basis archive, after 092h, the new bound removes
7,030 patterns with a 331 basis and 4,238 with a 322 basis
and no 331 basis. Thus **81,981 of the previous 93,249**
patterns survive. This compares counts without weighting them
by their search times. The numbers use only the basic reservation
of one extra neighbour at a private ray or at a shared ray with
at most one shared mate, as in 092g.

## Replay

Use [ranked_nine.py](ranked_nine.py) and [nine.py](nine.py)
with assertions, Bash and a C++20 compiler.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/three.XXXXXXXX")
python3 -B ranked_nine.py all "$w"
for t in 331 322 421
do
    python3 -B nine.py "$t" 3 3 | "$w/ranked" "${t}29" stream | "$w/run14"
done
python3 -B count_gap.py
~~~

The three original runs used 36, 81 and 18 batches. The
multisets of words and both generated C++ sources were checked
against the replay commands. Each input record produced must
be consumed by the solver. The pattern counts use the gap-three
entries in the 331 and 322 rows of
[count_gap.py](count_gap.py).
