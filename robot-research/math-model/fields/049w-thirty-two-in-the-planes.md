# No new critical family at 32 in the thirteen planes

Use \(\Sigma\) and its thirteen poles Y from
[049v](049v-thirteen-planes.md). A ray is in \(\Sigma\) exactly
when its sorted absolute coordinates \(a\le b\le c\) obey
\(a=0\), \(a=b\), \(b=c\), or \(a+b=c\).

**Theorem, computer-assisted.** Every uncolourable family of at
most 32 rays in \(\Sigma\) contains one of the six signed
coordinate images of the [Conway–Kochen set](../../experiments/local-minimality/ck31.txt).
Otherwise it admits a colouring, selecting one body diagonal
whenever all four are present.

## 1. Twelve pairs

Write \(P=X\cap Y\) and use the finite positions and quadrants
of [049t](049t-invariant-quadrants.md). Include all actual
outside bases in K. The last table there shows that at order 32
there is room for twelve whole pairs in an uncertified case
only when \(|P|=8\) and K is empty. There are four such P up to
signed coordinate permutations.

First assume there are actually twelve whole pairs. These
exhaust the 24 outside positions. In particular there are no C
positions and the endpoint graph is triangle-free because
there is no outside basis.

Enumerate the multiset of twelve poles of those pairs, with
repetition, among the eight poles of P. Try independent sets S
of poles in P meeting all its bases, selecting a body whenever
all four are present. The following are sufficient for success.

* At most six pairs are active, by [049r](049r-six-independent-pairs.md).
* Seven pairs are active and \(P\setminus S\) contains none
  of the 103 pole sets of [049u](049u-seven-matched-pairs.md).
* On the poles of active pairs alone one can put compatible
  quadrants as in [049t §2](049t-invariant-quadrants.md#2-selecting-simultaneously-in-all-remaining-pairs).
  There are no finite outside choices to accommodate in this
  test.

A multiset can be discarded during construction as soon as the
number of poles in some S reaches six, or five if the 049u
condition holds there. Every completion of the multiset then
works with S by one of the first two criteria. The counts
before and after the last criterion are

| P mask in 049t | Still to check | Left |
|---:|---:|---:|
| 1,847 | 1 | 0 |
| 2,427 | 5 | 0 |
| 3,387 | 5 | 0 |
| 7,290 | 0 | 0 |

## 2. At most eleven pairs

Apply the covering and propagation search of 049v. Use the
remaining position budget \(32-|P|-|K|\) and cap the number of
whole pairs at eleven by §1. At every branch the unknown pairs
are a subset of the original whole pairs. Use the same limits
on cover size and on active pairs as in 049v. This time include
P = Y in the same search. Its initial m is at most nine, so a
cover of size four is sufficient.

Whenever K together with P contains any one of the six stated
targets, the branch already gives the claimed conclusion. In
all other cases the search verifies existence of an admissible
colouring and of a cover when needed. This is the same
counterexample-preservation argument as in 049v. A genuine
counterexample must continue by adding a nonempty failure
option, yet the position budget cannot increase.

## 3. Verification

With assertions enabled run in this directory

```sh
work=$(mktemp -d)
python3 -B yu_seven.py > "$work/seven"
python3 -B yu_next.py "$work/seven"
```

The [driver](yu_next.py) first checks §1, then builds and
runs the adapted C++ of [049v](yu_planes.cpp) with signed
overflow checking. Use `--twelve-only` with the same argument
for §1 alone, or `--source` to inspect the generated C++.
For the search the columns are as in 049v.

| Poles | Representatives | Initial sets | Nodes | Requiring coverage |
|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 | 0 |
| 1 | 3 | 0 | 0 | 0 |
| 2 | 9 | 0 | 0 | 0 |
| 3 | 25 | 0 | 0 | 0 |
| 4 | 51 | 235 | 5,659 | 5,659 |
| 5 | 81 | 1,603 | 29,306 | 29,306 |
| 6 | 106 | 11,565 | 104,176 | 104,176 |
| 7 | 106 | 43,990 | 333,224 | 333,224 |
| 8 | 81 | 88,971 | 635,546 | 635,523 |
| 9 | 51 | 101,286 | 1,265,212 | 1,264,601 |
| 10 | 25 | 74,970 | 1,048,794 | 1,048,083 |
| 11 | 9 | 29,718 | 896,460 | 896,133 |
| 12 | 3 | 7,530 | 672,696 | 672,574 |
| 13 | 1 | 2,510 | 545,875 | 545,247 |
| Total | 552 | 362,378 | 5,536,948 | 5,534,526 |

The 616 branches containing a Conway–Kochen target are counted
in the nodes column. The twelve-pair exception occurs at four
initial sets. No other branch fails a required check. The C++
search took about four CPU minutes.
