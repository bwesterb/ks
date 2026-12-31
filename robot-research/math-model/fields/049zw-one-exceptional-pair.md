# One exceptional pair at a rational pole

Use the thirteen Yu–Oh rays Y and the twelve signed
permutations of \((1,1,2)\) up to sign, together denoted Z.
All rays below are real in dimension three. A pair means
a pair of perpendicular rays and its pole is the common
normal. A rational ray has a nonzero rational representative.

**Theorem, partly computer-assisted.** Prescribe pairs on
a set U of at most seven distinct rays outside Z. Every
prescribed pair has its pole in Z. Add a further pair x, y,
with \(x,y\notin U\cup Z\) and pole \(z\notin U\cup Z\).
There is an independent selection hitting every prescribed
pair and also the further pair under either hypothesis below.

* \(|U|\le6\).
* z is rational and has a neighbour in Z.

Independence excludes any perpendicularity between selected
rays, whether or not that pair was prescribed. There are no
old selections to respect in this theorem. The prescribed
pairs on U can overlap and their poles may repeat.

Both bounds are sharp. In the second assertion rationality
of z is needed even when U consists of rational rays.

## 1. Two obstructions

For the first bound take seven ordinary positions
\[
 a=(2,-3,-3),\quad b=(1,4,-7),\quad r=(3,1,1),
\]
\[
 c=(1,-5,2),\quad d=(2,-5,-1),\quad
 c'=(2,0,-1),\quad d'=(1,0,2).
\]
Prescribe \(ar,br,cc',dd'\), each with pole in Z.
Since \(r\perp c,d\) and \(c'\perp d'\), selecting r
is impossible. Thus a and b are both forced.

Put \(s=(0,1,-1)\) and take
\[
 t=\frac{33+\sqrt{1001}}{22},\qquad
 x=tr+s,\qquad y=x\times b,\qquad z=x\times y.
\]
Then \(x\perp a,\ y\perp b\), so neither endpoint
can be selected. The condition \(z\perp(1,0,0)\)
is exactly \(11t^2-33t+2=0\). The ray x is irrational.
The map \(x\mapsto x\times b\) on \(a^\perp\) is
invertible onto \(b^\perp\) over the rationals since
\(a\cdot b\ne0\), so y is also irrational. If z were
rational, x would be the rational common normal of z
and a, which are distinct by the first coordinate of a.
This gives a real obstruction even with a support in Z
at the exceptional pole.

For the rational obstruction take
\[
 x=(19,-13,3),\quad y=(12,15,-11),\quad z=(2,5,9).
\]
The support \((2,1,-1)\) is perpendicular to z.
In the following two rows every consecutive pair is
perpendicular, including the last and first.

~~~
x   (19,22,-25)  (12,1,10)   (11,-2,-13)  (5,8,3)
y   (4,-1,3)     (2,-7,-5)   (6,1,1)      (1,-3,-3)
~~~

In each row prescribe the second and third positions as
one pair and the fourth and fifth as another. These four
pairs all have poles in Z. Selecting the first position
would force the third and fourth together. Thus neither x
nor y can be selected. In fact there is a colouring of Z
selecting the displayed support and blocking none of the
ten endpoints.

## 2. Minimal failures

Suppose no selection exists. Delete prescribed requirements
while preserving failure, until minimal. Keep just the
endpoints that occur. The exceptional pair remains, by
[049zp §2](049zp-eleven-pair-slots.md) on at most seven
ordinary endpoints. Its endpoints each have prescribed
degree one.

As in 049zp §3, the graph H of all perpendicularities
on the remaining endpoints is connected and has minimum
degree two. If a vertex had only its mate as neighbour it
could always be selected when necessary. H is square-free.
No prescribed edge lies in a triangle since its pole lies
outside H. The prescribed degree at each ordinary endpoint
is at most three. Its incident pairs have different poles
and the 72 possible positions D outside Z perpendicular to
at least two members of Z each have at most three neighbours
in Z.

For every H through order nine, enumerate the minimal
unsatisfiable lists M by the hitting-set procedure of
049zp §3. Choose each edge of M with prescribed degree
one at both ends as the distinguished pair \(xy\).
Two finite checks simplify the remainder.

1. The induced graph \(H-\{x,y\}\) is connected.
2. There is an ordinary endpoint of prescribed degree
   at least two.

The second check gives a rational starting position in D.
Try all four orbits of D under the signed coordinate
permutations. The first check allows propagation to all
ordinary positions. Use the common normal of two assigned
neighbours whenever possible. With just one assigned
neighbour take the common normal with each possible pole
in Z of any incident prescribed pair. Test every ordinary
edge, nonedge and prescribed pole. In particular every
ordinary endpoint has now been shown rational.

## 3. Locating the exceptional pair

Take ordinary neighbours \(a,b\) of x and y respectively.
They exist by the minimum degree, are distinct since z lies
outside H, and are nonperpendicular by square-freeness.

If either x or y has two ordinary neighbours, their common
normal gives that endpoint. The other follows by taking
a common normal as well. Test all incidences and distinctness,
excluding endpoints in Z. All survivors have order nine and
z has no neighbour in Z.

In the remaining case both have exactly one ordinary
neighbour, and every surviving ordinary assignment has
order nine. Assume \(z\perp p\in Z\) and z is rational.
Then \(x\sim z\times a\) is rational. The dot products
\(p\cdot a,\ p\cdot b\) are nonzero since otherwise
there would be a four-cycle. Write
\[
 l=a\times b,\quad r=l\times a,\qquad
 x=ul+vr,\quad y=x\times b
\]
where the vectors l and r may be rescaled to primitive
integer representatives. Then \((u:v)\) is rational. From
\(p\cdot(x\times y)=0\) obtain
\[
\begin{aligned}
 0={}&(l\cdot l)(p\cdot b)u^2
       -(r\cdot b)(p\cdot l)uv\\
     &+\big((r\cdot r)(p\cdot b)-(r\cdot b)(p\cdot r)\big)v^2 .
\end{aligned}
\]
The leading coefficient is nonzero. All 1,104 tested
discriminants are negative or nonsquares. This completes
the proof.

## 4. Verification

The [checker](yu_exception.cpp) uses the graphs from
[047](../interior/047-twelve-interior-rays.md). It checks
the discriminant with integer comparisons, using a floating
estimate only to begin the integer square root. From this
directory run the [driver](yu_exception.py), which also
checks the examples.

~~~sh
python3 -B yu_exception.py
~~~

| Order | H | M | Distinguished choices | Nodes | Ordinary placements | Fixed pair survives | Single neighbour each | Quadratics |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| 6 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 7 | 10 | 3 | 2 | 10 | 0 | 0 | 0 | 0 |
| 8 | 28 | 10 | 16 | 1,454 | 224 | 0 | 0 | 0 |
| 9 | 112 | 21 | 44 | 112,687 | 17,322 | 140 | 48 | 1,104 |

Orders below five have no eligible list. The counts before
and after distinguishing a pair count labelled choices on
one representative of each H.

A useful consequence for a projection search is that, with
z as in the second assertion and at most seven ordinary
endpoints remaining, the pair \(xy\) can be included in the
residual list. Failure after selecting earlier rays requires
an actual conflict of the implications. In particular if
ordinary implications alone cause no conflict, some ordinary
reachable selection must block x or y. Otherwise remove the
ordinary pairs already met by those implications. No pending
pair endpoint is blocked, and the theorem fills every
remaining pair including \(xy\).
