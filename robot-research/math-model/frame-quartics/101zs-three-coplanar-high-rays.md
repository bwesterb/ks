# Three coplanar high rays suffice without a high normal

**Theorem, computer-assisted.** Let at most thirty distinct
real rays in dimension three form an uncolourable family. Use every
geometric basis and every perpendicular pair. Suppose three
distinct coplanar rays are pairwise nonperpendicular and
each occurs in at least three bases. Then the geometric
basis quartics have **rank ten**, whether or not the family
contains the normal to the plane.

Call the three rays leaves d₁,d₂,d₃ and the normal e. The
case of e in at least three bases is
[101q](101q-full-rank-at-a-high-star.md). The other cases
have a smaller budget for available rays. They require a
change in how the leaf bases are put back into the graph.

## 1. Adding and removing the normal

By [101h §3](101h-high-rays-force-factors.md#3-three-high-rays)
rank loss requires the sum of

    P(X) = (e·X)(d₁·X)(d₂·X)(d₃·X)

to vanish on every geometric basis of the family, taking
unit representatives. Keep only the N covered rays, since a colouring
would extend by zeros. Put h = 1 if e is now absent, 0
otherwise. By
[057zh](../azimuth-order/057zh-six-untouched-through-thirty.md)
at least six bases avoid the horizontal plane of the leaves.
With at least nine leaf bases this gives at least fifteen
bases on the original rays.

When h = 1, **adjoin e** and all its geometric constraints
temporarily. Each new basis is level since all three terms
are zero. The number of bases avoiding horizontals is
unchanged. Uncolourability is preserved, so we may use the
same geometric restrictions as in 101q and
[101o](101o-stars-need-a-blocked-basis.md). We will invoke
the final solver only on the original order N.

Count on this enlarged family, including e even when it
belongs to no basis. As in 101o §1 write k for the number
of leaf bases, c for those also through e, a for the number
of other bases through e, g for the number of blockers besides
e in no leaf basis, and n for the number of available rays.
Let cᵢ indicate the presence of the horizontal mate mᵢ
of leaf i with e, so c = Σ cᵢ. Then

    N+h = 4+2k−c+g+n ≤ 30+h,       k ≥ 9+hc.

Indeed adding e introduces precisely c leaf bases. Each
enlarged leaf size rᵢ thus obeys rᵢ−hcᵢ ≥ 3. Multiplicities
are at most five even at 31 rays by
[030e](../active-extension/030e-nineteen-companions.md).
Consequently

| h | restriction at e | bound on n |
|---:|:---|:---|
| 0 | 1 ≤ a+c ≤ 2 | n ≤ 8+c ≤ 10 |
| 1 | a+c ≤ 5 | n ≤ 9−c ≤ 9 |

## 2. Residual graphs

Use [low_stars.py](low_stars.py). Write z for the number
of completely blocked bases. For z = 1 or 2 use the graphs,
assignments and sign equations of 101q with just the changed
ranges in §1. Apply the forced contacts of 101q §4 at every
size. These use [051l](../connectivity/051l-quadrant-switches.md),
which imposes no order bound.

For z = 0 use [star_frames.py](star_frames.py) as in
101o §§2–3. The graph restrictions are valid here because
the [shared-ray bound](../two-misses/096c-a-bound-on-shared-rays.md)
has no order limit, and because an independent transversal
of the available requirements together with the leaves would
colour the enlarged family. The graph check of 101o already
gives n ≥ 9 and a = 0 for n ≤ 10. Thus in both rows k = 9,
so every leaf size is three. In the external case n = 9,
c = 0, N = 30.

Try every triple of flags cᵢ allowed by the table. At leaf i
use 3−cᵢ free bases. The routine in 101o takes one fixed mate
per leaf. To reuse it, temporarily include each missing mᵢ
and the basis on e,dᵢ,mᵢ, using the size parameter 4−cᵢ.
Never choose a missing mate as a pair blocker. The size
parameter distinguishes the two flags, so ordering unused
equivalent leaves by first use does not exchange different
flags. A marked hexagon distinguishes its labels as in 101o.
These temporary slots serve only to number the free bases
and the fixed rays in the graph.

## 3. Projecting the records

Remove each temporary mate and, when h = 1, remove e.
Drop every basis meeting a removed ray but retain its edges
between surviving rays. In particular removing a temporary
mate leaves the actual edge between its leaf and e when
h = 0. Keep all other pair data and sign equations on the
remaining rays. Skip a graph if an original ray is uncovered.
When no such deletion is needed this is just a 101q record.

The solver of 101q §5 now applies unchanged. The covered
order lies in [26,30] and there are at least fifteen bases.
The upper bound of 24 bases still holds since the pencil
bound of 101h permits only e and the leaves to occur more
than twice.

## 4. Replay

Use Bash, Python 3.10 or later and a C++20 compiler with
assertions enabled from this directory. The parameter s
equals z for z > 0. For z = 0 use s = 0 for positive
overlap product σ of the leaves and s = −1 for negative σ.
The table omits rows with no records.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/lowstars.XXXXXXXX")
python3 -B build_blocked.py "$w"
for h in 1 0
do
    for s in 0 -1 1 2
    do
        for n in 4 5 6 7 8 9 10
        do
            if (( n>10-h || s<=0 && n<9 ))
            then
                continue
            fi
            python3 -B low_stars.py "$h" "$s" "$n" | "$w/blocked_edges"
        done
    done
done
~~~

| h | s | n | Records | Nodes | Branching nodes | Intervals | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 9 | 244 | 1,153 | 833 | 0 | 0 |
| 1 | 1 | 8 | 70 | 42,096 | 29,096 | 0 | 0 |
| 1 | 1 | 9 | 228 | 922,506 | 717,421 | 0 | 0 |
| 1 | 2 | 8 | 382 | 164,109 | 124,358 | 0 | 0 |
| 1 | 2 | 9 | 826 | 1,670,804 | 1,124,448 | 0 | 0 |
| 0 | 0 | 9 | 8,974 | 60,226 | 46,449 | 0 | 0 |
| 0 | 0 | 10 | 115,660 | 988,923 | 715,560 | 0 | 0 |
| 0 | −1 | 10 | 25,662 | 109,487 | 74,204 | 0 | 0 |
| 0 | 1 | 8 | 2,307 | 104,201 | 77,936 | 0 | 0 |
| 0 | 1 | 9 | 7,804 | 4,319,003 | 3,078,730 | 0 | 0 |
| 0 | 1 | 10 | 9,700 | 22,376,642 | 16,325,586 | 0 | 0 |
| 0 | 2 | 7 | 2,334 | 46,828 | 32,845 | 0 | 0 |
| 0 | 2 | 8 | 15,082 | 3,527,254 | 2,564,880 | 0 | 0 |
| 0 | 2 | 9 | 25,560 | 42,822,899 | 29,049,081 | 32 | 0 |
| 0 | 2 | 10 | 17,943 | 102,570,467 | 68,914,539 | 0 | 0 |

This closes all 232,776 records. Only 32 search nodes need
the interval test, all in the same row of the table.
Together with 101q this rules out rank loss for every
possible multiplicity of the normal.
