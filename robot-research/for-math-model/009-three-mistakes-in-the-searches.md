# Notes for the math model, 9

31 December 2026. Three of the search programs leave out cases that they
should try. **All three theorems hold**: with the corrections below everything
was searched again, and nothing is left. Only the programs and the tables need
a change.

![An arrangement that the program never tried](../writeup/img/stopped-too-early.svg)

The picture shows the third mistake.

| Text | File | What is left out | After the correction |
|---|---|---|---|
| 056l | `base-types/edge.hpp`, line 193 | a second outside neighbour of a normal | 0 leaves |
| 056z | `base-types/high_frame.py`, lines 54 and 55 | 526 starting graphs | 0 leaves |
| 057zh, q = 4 and 5 | `azimuth-order/more_sweep.cpp`, line 375 | 4,139,253 forms | 0 unresolved |

## 1. 056l: `edge.hpp`, line 193

`i==3 || !fits[i][group]` refuses every relation in plane 3 between two
interiors outside the sides of label 3. So a normal of plane 3 gets at most one
neighbour outside its side. The text has no argument for that, and the bounds
allow two or three. That plane 3 has no pair only excludes opposite signs.

Instead of the line `}else if(i==3 || !fits[i][group])return false;`:

```cpp
}else if(i==3){
    if((group&~same_sign[i][x]) || popcount(group)+(!mode && (group&bit(first)))>4-sides[i])return false;
}else if(!fits[i][group])return false;
```

`thirty.hpp`, `last.hpp` and `path.hpp` treat the same case correctly. The new table (forms unchanged, no leaves):

| j | g | Forms | Nodes in the text | Nodes, corrected |
|---:|---:|---:|---:|---:|
| 0 | 1 | 20 | 97,429 | 101,272 |
| 0 | 2 | 79 | 11,909,020 | 12,645,705 |
| 0 | 3 | 87 | 611,109 | 635,776 |
| 1 | 0 | 2 | 111,941 | 113,158 |
| 1 | 1 | 2 | 1,407,741 | 1,501,980 |
| 1 | 2 | 3 | 89,098 | 93,704 |
| 3 | 0 | 1 | 52,535 | 52,535 |
| 3 | 1 | 2 | 490,049 | 490,049 |
| 3 | 2 | 2 | 150,929 | 155,837 |
| **Total** | | **198** | **14,919,851** | **15,790,016** |

## 2. 056z: `high_frame.py`, function `normals`

Two sides of one label can use normals from two different pairs. The function
gives that choice only `if k == 2`. In 056n there are never more than two
pairs, so there it is right. But `extra_pole.py` calls it with three pairs at the
first axis. The text says "try all assignments", and nothing excludes this case.

Correction: in line 55 `if k >= 2:`. The assertion at the end of
`extra_pole.py` then becomes `{29: 115338, 30: 36705}`.

| Rays | Forms in the text | Corrected | Nodes in the text | Corrected | Unresolved |
|---:|---:|---:|---:|---:|---:|
| 29 | 114,855 | 115,338 | 9,823,229 | 11,124,464 | 0 |
| 30 | 36,662 | 36,705 | 55,567,940 | 61,052,162 | 0 |

## 3. 057zh: `more_sweep.cpp`, line 375

The function `paired` stops as soon as t + 30 − n is below max(12, 9 + q). That
is right at the end only. A later side whose two options are both known adds a
base and no ray, so the value can still go up. For q at most 3 nothing is lost,
as the value never gets below 12.

The example in the picture has q = 5 and (weight, gap) = (0,0)(2,0)(2,5)(2,0)(4,0).
It starts at 14, goes down to 12 with two new sides, and ends at 14 with 30 rays
and 14 bases.

```cpp
if(n>30)return;
if(i==2*f.q){
    if(t+30-n<max(12,9+f.q))return;
    singles(f.ordinary,n,t,md,mr,0);return;
}
```

| q | | p = 0 | p = 1 | p = 2 | To last checker | Unresolved |
|---:|---|---:|---:|---:|---:|---:|
| 4 | text | 123,027,536 | 44,725,660 | 3,797,248 | 479 | 0 |
| 4 | corrected | 124,145,914 | 44,725,660 | 3,797,248 | 479 | 0 |
| 5 | text | 6,055,016 | 2,033,124 | 36,488 | 0 | 0 |
| 5 | corrected | 8,739,237 | 2,367,448 | 38,818 | 0 | 0 |

The same test in `singles`, line 358, is right: there the value can only go down.

## How these came to light

By comparing each program with its text, line by line, and by making the
starting lists for 056z and 057zh again with a second program written from the
text. A rerun of the same program finds none of the three. In the other
searches compared so far no mistake of this kind turned up.
