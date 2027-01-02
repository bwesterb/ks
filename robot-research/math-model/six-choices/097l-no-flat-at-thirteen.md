# No flat system on 29 covered rays with thirteen bases

**Theorem, computer-assisted.** Let 29 distinct real rays in
dimension three be covered by their thirteen geometric bases.
Impose every perpendicularity and every basis. If each ray
belongs to at most two bases, the system is colourable.

In particular a ray-critical KS family on 29 rays with thirteen
bases has **one or two threefold rays**, by
[098](../threefold/098-two-at-thirteen.md). The flat case does
not need to be searched again pattern by pattern. The theorem
does not address 30 rays or extra geometric bases.

## 1. Seven choices and a vacancy

Suppose there is a counterexample. Every ray deletion permits
a colouring by [087g](../path-frames/087g-thirteen-bases-through-twenty-nine.md).
Call rays in one basis private and rays in two ordinary. Write
r for the number of bases at a ray. An extra pair is a right
angle outside a common basis.

By [094i](../loose-thirteen/094i-no-full-basis.md) every basis
has a private ray and just fifteen incidence graphs remain.
The graph on bases consists of three paths, possibly with one
cycle, at most two isolates and exactly three odd components.
Ordinary rays are edges of this graph. By
[094g](../loose-thirteen/094g-no-extra-ordinary-pair.md)
there are no extra pairs between ordinary rays.

By [097i](097i-seven-independent-choices.md) an independent S of
**five ordinary rays and two private rays** meets twelve bases.
The ordinary rays form a maximum matching, leaving one vacancy
in each odd component. Hence the bases of the two private choices
and the missed basis F lie in three different components.

Use F as frame. Write q for the number of its ordinary axes and
h for the number of interior choices in S, having no zero
coordinate. Each of the other 7−h choices is a blocker,
perpendicular to exactly one axis. Each axis needs a blocker
since otherwise we could add it. Thus

    0 ≤ q ≤ 2,      0 ≤ h ≤ 4.

Each ordinary axis lies in an old basis besides F. That old
basis is matched by an ordinary choice since it belongs to
the component of F. Its third ray is private, or the basis
would be full. This accounts for q of the blockers, one per
ordinary axis, with distinct private mates.

Among all such selections S, first minimise h, then maximise
q, then maximise the sum of k on F, where

    k(x) = Σ (r(y)−1) over basis mates of x
           + Σ r(y) over extra neighbours of x.

These last two priorities are needed only at h = 4.

## 2. A move when there are exactly three blockers

If h = 4 is minimal, **every** independent selection of this
type has exactly one blocker per axis. Take one axis x and
its blocker y. When r(x) = r(y), exchange y for x. The new
set is independent by uniqueness of the blocker and still
has five ordinary and two private choices. It misses precisely
the unique basis of y not containing x.

Indeed if x is ordinary, y is the chosen ray at its old basis
and x takes over that basis. If x is private and y is private
they have no basis together and the vacancy changes from the
basis of x to that of y. This allows both movement along an
alternating path and movement **between different components**.

Apply these moves to the partially specified graph using only
known edges, starting with S. At any reached set, each missed
axis already having a known blocker has no other blocker in
any valid completion. Thus

* reject if the reached selections fail independence or an axis
  has two known blockers,
* forbid extra pairs within every reached selection and between
  every already blocked missed axis and the other choices,
* reject a higher q than at the start, and remember the missed
  bases tying q for the k-sum comparison.

Soundness is inductive in any proposed valid completion.
Every reached selection exists in it. The known blocker has
to be the sole one, so the exchange producing the next
selection works there. We do not need to discover all valid
moves. This argument uses the earlier cases h < 4, which are
searched without the moves.

## 3. Generating frames

Use [097e §2](097e-three-single-blockers.md) with seven choices
instead of six, and [097g](097g-moving-the-missed-basis.md)
for the incidence checks. The q old bases and F leave 12−q
other bases. Each contains either one normal in a coordinate
plane and two interiors, called a side, or three interiors.
Here are the changes and counting details.

* Assign multiplicities summing to twelve, a projective octant
  to each selected interior, and an octant edge to each blocker.
  Give each blocker an old-basis flag, allowed only at multiplicity
  two. Each label occurs with a flag at most once. Every blocker
  has a side since its multiplicity exceeds the flag.
* At a selected interior, each side label occurs at most once.
  A side of label i has octants c and c xor i, where c is the
  centre's octant in the indexing of 097e. Record only the
  omitted octant of each wholly interior basis there. For each
  axis and each of the four closed octants require a miss as in
  [064p §1](../island-skeleton/064p-blockers-by-octants.md).
  The elementary bound of six bases untouched by each axis and
  its perpendicular plane gives at most 6−q sides per label.
* On sides through selected interiors link equal normals at
  the same label and sign, at most twice. None can be a selected
  blocker by independence or an old mate by privacy. If d of
  these uses repeat a normal then 5−q−d of the ten ordinary
  rays remain to be assigned, by identifying pairs of interior
  slots. There are exactly 3+(7−h)+q+u noninteriors where
  u is the number of distinct such linked normals. Require at
  least fifteen interiors by
  [047f](../interior/047f-fourteen-interiors.md).
* Compare with images under octant permutations and exchanges
  of identical data as in 097e. Join only slots of the same
  octant. Two sides with the same label cannot share an
  interior. Require maximum degree two and girth at least five
  in the graph on bases, using the three vacancy components and
  isolate and cycle tests of §1.

For a sole blocker at a label, some side through it must have
**both** interior mates blocked by other choices. Otherwise
replace the blocker by the axis and select a free mate in
each vacated side. Such mates from distinct sides cannot be
perpendicular. They lie in the same plane normal to the
blocker, where each has a unique perpendicular. The program
checks for possible future blocking edges here, as in 097e.

## 4. Checking completions

Use the residual search of
[092c](../eight-off/092c-extra-pairs-through-twenty-nine.md)
with its private-ray test, preserving the independence of the
seven choices. Require two extra neighbours at any ordinary
ray with four private mates by the deletion in 094i §1.
For q = 2 and h ≤ 2 we used the weaker restriction on extra
ordinary pairs of [094f](../loose-thirteen/094f-shared-mates-at-an-extra-pair.md),
at most three ordinary mates in total. Everywhere else
forbid such pairs by 094g.

At h = 4 apply §2 once all known basis and axis pairs are
present. The sum of k on F is now exact, as its three
neighbourhoods are known. Compare with the running lower
bound at each tied missed basis, also after new edges.

Here forms count the words after linking normals, records
are emitted by the generator and nodes count completion
search including roots. The original runs used the two
versions in §5. No terminal interval tests or unresolved
cases remained.

| q | h | Forms | Generator visits | Records | Nodes | Branch rows |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 7 | 6,688 | 1,237 | 83,791 | 52,769 |
| 0 | 1 | 266 | 615,640 | 121,412 | 3,454,367 | 2,244,608 |
| 0 | 2 | 10,573 | 42,023,729 | 9,009,143 | 95,947,702 | 63,808,127 |
| 0 | 3 | 196,334 | 1,185,871,877 | 270,518,374 | 1,990,256,213 | 1,329,463,412 |
| 0 | 4 | 1,387,882 | 10,351,126,597 | 2,426,102,673 | 2,787,630,424 | 1,934,925,299 |
| 1 | 0 | 19 | 12,898 | 2,254 | 55,920 | 35,874 |
| 1 | 1 | 835 | 1,039,071 | 192,728 | 3,730,391 | 2,462,818 |
| 1 | 2 | 28,163 | 54,492,438 | 10,319,558 | 107,716,288 | 73,018,975 |
| 1 | 3 | 418,287 | 1,077,627,817 | 187,588,028 | 1,845,681,301 | 1,262,060,932 |
| 1 | 4 | 2,116,790 | 5,860,831,094 | 778,300,795 | 869,170,657 | 613,123,320 |
| 2 | 0 | 15 | 4,881 | 1,178 | 410,188 | 265,056 |
| 2 | 1 | 728 | 373,186 | 96,386 | 16,157,195 | 10,574,585 |
| 2 | 2 | 20,548 | 14,525,842 | 4,175,830 | 285,401,276 | 190,221,294 |
| 2 | 3 | 231,684 | 190,755,686 | 57,199,510 | 1,215,392,499 | 844,037,348 |
| 2 | 4 | 784,642 | 616,410,534 | 185,832,101 | 1,963,505,022 | 1,405,459,684 |
| All | | 5,196,773 | 19,395,717,978 | 3,929,461,207 | 11,184,593,234 | 7,731,754,101 |

## 5. Replay

Use Bash, Python 3 and a C++20 compiler with assertions enabled.
[seven.py](seven.py) extends [many.py](many.py) to the seven
choices, builds the modified frame generator and the two
completion programs, and includes the
[vacancy moves](vacancies.inc) for the second program.
The first digit of the key is q and the second h.

~~~bash
set -eo pipefail
export TMPDIR="$HOME/tmp"
mkdir -p "$TMPDIR"
w=$(mktemp -d "$TMPDIR/ks-097l.XXXXXXXX")
python3 -B seven.py build "$w"
for k in 00 10 20 01 11 21 02 12 22 03 13 23 04 14 24
do
    t=sl7
    case "$k" in 20|21|22) t=run ;; esac
    python3 -B seven.py "$k" | "$w/gen" stream | "$w/$t"
done
~~~

This is a long check. For sl7 one may also run
`python3 -B inline_seven.py "$w"` after building, then replace
the generator and solver together by `"$w/unite"`. This
[variant](inline_seven.py) passes arrays directly, skipping
the conversion to and from text. It uses the same generation
and completion rules.

The three run inputs were checked whole. The other twelve
inputs were processed as 458 batches by the text and direct
versions. Each split keeps the symmetry list of a word with
it. The post-run checks regenerated all fifteen word files
byte for byte and compared the batch contents to the original
files by word index. Both solver variants and the generator
were reproduced at source level. This calculation relies on
the earlier necessity check 097i as well as the exclusion of
full bases in 094i.
