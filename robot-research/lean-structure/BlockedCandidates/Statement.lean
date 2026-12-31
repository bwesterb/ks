import HighMultiplicity.Main
import SixCycles.Main

/-!
# Blocked candidates and three winners at twelve bases: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 056r (`base-types/056r-blocked-candidates.md`), by another model.

`x : V → E` gives the rays, vectors of Euclidean 3-space; `G` is a graph (joined = at a right angle; it need not contain all right angles), `T` a finite
list of bases, triangles of `G`.  From other libraries: `IsEmbedding G x` (nonzero vectors on different lines, joined ones orthogonal),
`GraphUncolourable G T` (every set of vertices without two joined ones misses some `t ∈ T`), `RayCritical G T`; `through T v` (the bases through
`v`), `Shared T v` (in two or more bases: a *centre*), `Flat T` (every ray in at most two bases), `sharedIn T t` (the centres of `t`), `priv T` (the
*private* rays: in exactly one base), `ex G T v` = **m** (extra neighbours: joined, both in bases, in no common base), `numExtra G T` = **E** (the extra
pairs), `numEnds G T` = **M** `= ∑ m` over the centres, `surplus G T` = **H** `= ∑ (m - 2)₊` over the private rays, `pOne G T` = **δ** (private rays with
`m = 1`), `cen T a b` (the centres with `a` and `b` other centres in their two bases, `a ≥ b`: code `ab`), `oddRings T` = **o** (sets of rays of simple
odd cycles of bases), `uu a b m` (the table of 046), `vv` = **V**.
On the sphere: `dir` the uniform probability measure on directions, `share p v = ⟪p, v⟫² / ‖v‖²`, `at' b c t = cos t • b + sin t • c`,
`Cand p v` (the projection on the unit vector `v` is above `1/√3`: `v` is a *candidate* at `p`), `Lost a b c y` (`a` is stronger than `b`, `c` and weaker
than `y`), `Blocked a v z` (neither at `p` nor at its mirror image in the plane orthogonal to `a` is `v` stronger than `z`).

Units: `10⁻⁷` of the sphere; `A = 155524`, `K = 145450`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget (Flat numExtra sharedIn numShared)
open SharedOnce (numEnds)
open OddCycles (oddRings)
open ReflectedRepairs (ex cm priv OfType cen pOne surplus uu vv RayCritical Lost)
open PatternRule (dir)
open TakeOver (share)
open TwoAverages (Cand)
open Mates (at')

/-! ### 1. Numbers that belong to one angle

`ax 0`, `ax 1`, `ax 2` is the standard base.  In `LL`, `JJ`, `CC` the private ray is `ax 1`, its mates are `ax 0` and `ax 2`, and its only extra neighbour is
at the angle `θ` from `ax 0` in the plane of the mates. -/

/-- The standard base. -/
noncomputable def ax (i : Fin 3) : E := EuclideanSpace.single i 1

/-- **`L(θ)`**: the private ray wins its base and loses to its extra neighbour. -/
noncomputable def LL (θ : ℝ) : ℝ := 10 ^ 7 * dir.real (Lost (ax 1) (ax 0) (ax 2) (at' (ax 0) (ax 2) θ))

/-- **`J(θ)`**: the mate `ax 0` wins the base, its share is at most `1/2`, and the private ray is above its extra neighbour at neither of the two mirror
images.  Near side `θ ≤ π/4`, far side `θ ≥ π/4`. -/
noncomputable def JJ (θ : ℝ) : ℝ := 10 ^ 7 * dir.real
  ({p | (share p (ax 1) < share p (ax 0) ∧ share p (ax 2) < share p (ax 0)) ∧ 2 * share p (ax 0) ≤ ‖p‖ ^ 2} ∩
    SinksCandidates.Blocked (ax 0) (ax 1) (at' (ax 0) (ax 2) θ))

/-- **`c(θ)`**: half the probability that the private ray and its extra neighbour are candidates and no mate is. -/
noncomputable def CC (θ : ℝ) : ℝ := 10 ^ 7 / 2 * dir.real
  {p | (Cand p (ax 1) ∧ Cand p (at' (ax 0) (ax 2) θ)) ∧ ¬(Cand p (ax 0) ∨ Cand p (ax 2))}

/-! ### 2. The savings of a base (046f, section 3) as inequalities between these numbers -/

/-- The own saving of a private ray with one extra neighbour, in inequality (1) (`false`) and in inequality (2) (`true`, divided by 17). -/
noncomputable def own (b : Bool) (θ : ℝ) : ℝ := 155524 - LL θ + if b then (25 * 145450 - 17 * 155524 - 8 * CC θ) / 17 else 0

/-- The kinds of a winner that takes an offer: `many` a private ray with two or more extra neighbours; `one i` the only centre of the base, with `i` other
centres in its other base; `two i` one of two centres of the base, with `i` other centres in its other base. -/
inductive Kind
  | many
  | one (i : ℕ)
  | two (i : ℕ)

/-- The saving of a winner of the given kind if the bad directions have mass `J`. -/
noncomputable def save (b : Bool) : Kind → ℝ → ℝ
  | .many, J => max 0 ((if b then 159764 else 311048) - J) / 2
  | .one 0, J => max 0 (min (79414 - J / 2) (158827 - J)) / 2
  | .one 1, J => max 0 (226976 - J) / 2
  | .one _, J => max 0 (311048 - J) / 2
  | .two 0, J => max 0 (min (71452 - J / 2) (208697 - J)) / 2
  | .two 1, J => max 0 (min (155524 - J / 2) (223952 - J)) / 2
  | .two _, J => max 0 (311048 - J) / 2

/-- The table `D`, `D'` for a base with one private ray with `m = 1`: the kinds of the two other rays, `D`, `D'`. -/
def singles : List (Kind × Kind × ℕ × ℕ) :=
  [(.many, .many, 187901, 120221), (.many, .one 0, 114641, 103767), (.many, .one 1, 145865, 133206), (.many, .one 2, 187901, 155626),
   (.two 0, .two 0, 71451, 71959), (.two 0, .two 1, 89991, 113995), (.two 0, .two 2, 114641, 155626), (.two 1, .two 1, 132027, 156031),
   (.two 1, .two 2, 144353, 185339), (.two 2, .two 2, 187901, 228887)]

/-- With two private rays with `m = 1`: the kind of the third ray, `D`, `D'`. -/
def doubles : List (Kind × ℕ × ℕ) :=
  [(.many, 215703, 216050), (.one 0, 153147, 196246), (.one 1, 178553, 239143), (.one 2, 215703, 279084)]

/-- **The table of 046f, section 3, as a statement about `L`, `J`, `c`.**  For one, two and three private rays with `m = 1` in the base; `θ`, `θ'` the
angles of their extra neighbours.  (Two entries are a little smaller than in the text, because the improved bound for one blocker is not used.) -/
def SavingsTable : Prop := ∀ b : Bool,
  (∀ r ∈ singles, ∀ θ ∈ Set.Icc 0 (Real.pi / 2),
    (if b then (r.2.2.2 : ℝ) else r.2.2.1) ≤ own b θ + save b r.1 (JJ θ) + save b r.2.1 (JJ (Real.pi / 2 - θ))) ∧
  (∀ r ∈ doubles, ∀ θ ∈ Set.Icc 0 (Real.pi / 2), ∀ θ' ∈ Set.Icc 0 (Real.pi / 2),
    (if b then (r.2.2 : ℝ) else r.2.1) ≤ own b θ + own b θ' + max 0 (LL θ' - JJ (Real.pi / 2 - θ) / 2) / 2 +
      max 0 (LL θ - JJ (Real.pi / 2 - θ') / 2) / 2 + max (save b r.1 (JJ θ)) (save b r.1 (JJ θ'))) ∧
  ∀ θ ∈ Set.Icc 0 (Real.pi / 2),
    (if b then (234809 : ℝ) else 226103) ≤ 3 * (own b θ + LL θ / 2 - (JJ θ + JJ (Real.pi / 2 - θ)) / 8)

/-- The entry of the table for a base with `q` centres, whose numbers of other centres in their other bases are `i ≤ j`, and `k` private rays with `m = 1`. -/
def tab (b : Bool) (q i j k : ℕ) : ℕ :=
  let r : List (ℕ × ℕ) := match q, i, j with
    | 0, _, _ => [(187901, 120221), (215703, 216050), (226103, 234809)]
    | 1, 0, _ => [(114641, 103767), (153147, 196246)]
    | 1, 1, _ => [(145865, 133206), (178553, 239143)]
    | 1, 2, _ => [(187901, 155626), (215703, 279084)]
    | 2, 0, 0 => [(71451, 71959)]
    | 2, 0, 1 => [(89991, 113995)]
    | 2, 0, 2 => [(114641, 155626)]
    | 2, 1, 1 => [(132027, 156031)]
    | 2, 1, 2 => [(144353, 185339)]
    | 2, 2, 2 => [(187901, 228887)]
    | _, _, _ => []
  if k = 0 then 0 else (fun p : ℕ × ℕ => if b then p.2 else p.1) (r.getD (k - 1) (0, 0))

/-! ### 3. Inequality (3) of the text -/

/-- The candidates are `ax 0` and `ax 1`, and `ax 1` is the only candidate of its other base; `s` is the angle of that base about `ax 1`. -/
def Mark (s : ℝ) : Set E :=
  {p | (Cand p (ax 0) ∧ Cand p (ax 1)) ∧ ¬(Cand p (at' (ax 0) (ax 2) s) ∨ Cand p (at' (ax 0) (ax 2) (s + Real.pi / 2)))}

/-- `C(z) - 2 H(z,y)`, twice, as a probability: `z = ax 1`, `y` at the angle `β` from `z`, orthogonal to `x = ax 0`. -/
noncomputable def KK (β s : ℝ) : ℝ := dir.real (Mark s) - 2 * dir.real (Mark s ∩ {p | Cand p (at' (ax 1) (ax 2) β)})

/-- **(3)** with the bound `B` in place of `131713`: `C(z) - 2 H(z,y) + C(w) - 2 H(w,y) ≤ B`. -/
def PairedMarks (B : ℝ) : Prop :=
  ∀ β ∈ Set.Icc 0 (Real.pi / 2), ∀ s s' : ℝ, 10 ^ 7 / 2 * (KK β s + KK (Real.pi / 2 - β) s') ≤ B

/-- **The better bound of section 5** for a mark: `s` is the angle between the two bases of the centre, `F = cos² 2s`. -/
def MarkTurn : Prop := ∀ s : ℝ, 10 ^ 7 / 2 * dir.real (Mark s) ≤ 122963 - 40000 * (Real.cos (2 * s) ^ 2 + (Real.cos (2 * s) ^ 2) ^ 2 / 3)

/-! ### 4. Three winners (section 3 of the text) -/

/-- The target at the axis `i`: orthogonal to `ax i`, at the angle `φ`. -/
noncomputable def target (i : Fin 3) (φ : ℝ) : E := at' (ax (i + 1)) (ax (i + 2)) φ

/-- The target at the axis `i` wins its base number `ψ`: this base consists of the target and of two rays at the angles `ψ`, `ψ + π/2` about it. -/
def Win (i : Fin 3) (φ ψ : ℝ) : Set E :=
  {p | share p (at' (ax i) (target i (φ + Real.pi / 2)) ψ) < share p (target i φ) ∧
    share p (at' (ax i) (target i (φ + Real.pi / 2)) (ψ + Real.pi / 2)) < share p (target i φ)}

/-- **The lemma of section 3**, with bounds `J 0, …, J 3`: the three targets win at the same time, where those in `S` may win one of two bases. -/
def ThreeWinners (J : ℕ → ℝ) : Prop :=
  ∀ (φ ψ ψ' : Fin 3 → ℝ) (S : Finset (Fin 3)),
    10 ^ 7 * dir.real {p | ∀ i, p ∈ Win i (φ i) (ψ i) ∨ (i ∈ S ∧ p ∈ Win i (φ i) (ψ' i))} ≤ J S.card

/-- The bounds of the text. -/
def jText : ℕ → ℝ
  | 0 => 490000
  | 1 => 550000
  | 2 => 590000
  | _ => 630000

/-! ### 5. The two inequalities, for any number of bases and rays -/

section
variable {V : Type} [Fintype V]

/-- **`R`**: `∑ min (m, 2)` over the centres in a base with three centres. -/
noncomputable def capped (G : SimpleGraph V) (T : Finset (Finset V)) : ℕ :=
  ∑ v with Shared T v ∧ ∃ t ∈ through T v, cm T t v = 2, min (ex G T v) 2

/-- The number of private rays with `m = 1` in the base `t`. -/
noncomputable def ones (G : SimpleGraph V) (T : Finset (Finset V)) (t : Finset V) : ℕ :=
  (t.filter fun v => (through T v).card = 1 ∧ ex G T v = 1).card

omit [Fintype V] in
/-- The number of other centres in the other base of `v ∈ t`. -/
noncomputable def far (T : Finset (Finset V)) (t : Finset V) (v : V) : ℕ := ∑ s ∈ (through T v).erase t, cm T s v

/-- The saving `D` (`false`) or `D'` (`true`) of the base `t`. -/
noncomputable def saving (b : Bool) (G : SimpleGraph V) (T : Finset (Finset V)) (t : Finset V) : ℕ :=
  tab b (sharedIn T t).card (sInf {i | ∃ v ∈ sharedIn T t, i = far T t v}) ((sharedIn T t).sup (far T t)) (ones G T t)

/-- **`U`** for a centre in two bases of code `ab`: the table of 046, and `2A + V(m + b)` at `a = 2`. -/
def price (a b m : ℕ) : ℕ := if a = 2 then 2 * 155524 + vv (m + b) else uu a b m

end

/-- **Inequality (1)**, for any number of bases; `a v b v` the code of the centre `v`. -/
def FirstInequality : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → Flat T →
    GraphUncolourable G T → ∀ a b : V → ℕ, (∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) →
    (∀ v ∈ priv T, 1 ≤ ex G T v) → (∀ v, Shared T v → a v + b v ≤ 1 → 1 ≤ ex G T v) →
    10 ^ 7 + 129284 * surplus G T + ∑ t ∈ T, saving false G T t ≤
      155524 * ∑ v ∈ priv T, ex G T v + ∑ v with Shared T v, price (a v) (b v) (ex G T v)

/-- **Inequality (2)** with the rebate `R` for candidates that are not available (`57000` in the text), for any number of bases. -/
def SecondInequality (rebate : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → Flat T →
    GraphUncolourable G T → ∀ a b : V → ℕ, (∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) →
    (∀ v ∈ priv T, 1 ≤ ex G T v) → (∀ v, Shared T v → a v + b v ≤ 1 → 1 ≤ ex G T v) →
    25 * 10 ^ 7 + 63500 * surplus G T + 17 * ∑ t ∈ T, saving true G T t + 8 * rebate * capped G T ≤
      25 * 145450 * ∑ v ∈ priv T, ex G T v + 17 * ∑ v with Shared T v, price (a v) (b v) (ex G T v) +
        8 * ∑ v with Shared T v, (446582 * ex G T v + 122963 * (a v + b v)) + 25 * 46429 * (oddRings T).card

/-- **Inequality (5)** (section 4), for any number of bases: `B` a base of rays in no other base, each with one extra neighbour; the other private rays have at most two.
`c + 60000 k` bounds three winners of which `k` may win one of two bases; in the text `c = 490000`. -/
def DeletedBase (c : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)) (B : Finset V), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → Flat T →
    GraphUncolourable G T → B ∈ T → (∀ v ∈ B, ¬Shared T v) → (∀ v ∈ B, ex G T v = 1) → (∀ v ∈ priv T, ex G T v ≤ 2) →
    ∀ a b : V → ℕ, (∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) →
    10 ^ 7 + 155524 * 6 ≤ ∑ v with Shared T v, max (price (a v) (b v) (ex G T v))
      (if ex G T v = 0 then 0 else price (a v) (b v) (ex G T v - 1) + 155524 + if a v = 2 then 0 else 60000) + 155524 * ∑ v ∈ priv T, ex G T v + c

/-! ### 6. The theorem -/

/-- The first exception (lines 1 and 2 of `flat12.txt`): five bases in a ring, two more bases, attached to two different bases of the ring; all other
pairs of bases of the list are disjoint. -/
def FiveRing {V : Type} (T : Finset (Finset V)) : Prop :=
  ∃ (B : ZMod 5 → Finset V) (C D : Finset V) (i j : ZMod 5), i ≠ j ∧ Function.Injective B ∧ C ≠ D ∧ (∀ k, B k ∈ T ∧ B k ≠ C ∧ B k ≠ D) ∧ C ∈ T ∧ D ∈ T ∧
    ∀ s ∈ T, ∀ t ∈ T, s ≠ t → ((s ∩ t).Nonempty ↔ (∃ k, (s = B k ∧ t = B (k + 1)) ∨ (t = B k ∧ s = B (k + 1))) ∨
      (s = C ∧ t = B i) ∨ (t = C ∧ s = B i) ∨ (s = D ∧ t = B j) ∨ (t = D ∧ s = B j))

/-- The number of centres of the codes `00, 10, 11, 20, 21, 22`. -/
noncomputable def codes {V : Type} [Fintype V] (T : Finset (Finset V)) : List ℕ := [cen T 0 0, cen T 1 0, cen T 1 1, cen T 2 0, cen T 2 1, cen T 2 2]

/-- **The theorem, 29 rays**: at least 25 extra pairs, or five bases in a ring with two more attached, and at least 24. -/
def TwentyNine : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → Flat T →
    GraphUncolourable G T → RayCritical G T → T.card = 12 → (T.biUnion id).card = 29 →
    25 ≤ numExtra G T ∨ (numExtra G T = 24 ∧ FiveRing T)

/-- **The theorem, 30 rays**: at least 27 extra pairs, or one of two code multisets, `10 20 20 20 21 22` or `11 11 11 20 21 21`, and at least 26. -/
def Thirty : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → Flat T →
    GraphUncolourable G T → RayCritical G T → T.card = 12 → (T.biUnion id).card = 30 →
    27 ≤ numExtra G T ∨ (numExtra G T = 26 ∧ (codes T = [0, 1, 0, 3, 1, 1] ∨ codes T = [0, 0, 3, 1, 2, 0]))

/-- The theorem at 30 rays with one more exception, the ring of six bases (all six centres of code `11`), which the text excludes in its section 5. -/
def ThirtySix : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → Flat T →
    GraphUncolourable G T → RayCritical G T → T.card = 12 → (T.biUnion id).card = 30 →
    27 ≤ numExtra G T ∨ (numExtra G T = 26 ∧ (codes T = [0, 1, 0, 3, 1, 1] ∨ codes T = [0, 0, 3, 1, 2, 0] ∨ codes T = [0, 0, 6, 0, 0, 0]))

/-- **Without any hypothesis**: the same with three more patterns excepted at 29 rays and two more at 30 rays. -/
def Unconditional : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → Flat T →
    GraphUncolourable G T → RayCritical G T → T.card = 12 →
    ((T.biUnion id).card = 29 → 25 ≤ numExtra G T ∨ (numExtra G T = 24 ∧
      (FiveRing T ∨ codes T = [0, 1, 3, 0, 3, 0] ∨ codes T = [0, 0, 4, 1, 2, 0] ∨ codes T = [0, 0, 0, 5, 0, 2]))) ∧
    ((T.biUnion id).card = 30 → 27 ≤ numExtra G T ∨ (numExtra G T = 26 ∧
      (codes T = [0, 1, 0, 3, 1, 1] ∨ codes T = [0, 0, 3, 1, 2, 0] ∨ codes T = [0, 0, 0, 4, 2, 0] ∨ codes T = [0, 0, 6, 0, 0, 0])))

end BlockedCandidates
