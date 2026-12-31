import HeightSupports.Bounds

/-!
# Section 3 of 056bc: how the search uses the intervals

* `base_sum`, `pair_sum`, `path_rule`: the three rules for squared inner products `d(p,q)`.
* `Box`: intervals with whole ends, scale `2^23`.  `Narrow C b b'`: `b'` arises from `b` by the steps of the program (`meet` with a sum rule, a pair rule, a
  product, a quotient, all rounded outwards), by a common part of both halves, or by nothing.  `Refuted C b`: the box is excluded, with bisections.
* `sound`: no solution of the rules lies in an excluded box.
* `no_realisation`: a retained graph whose starting box is excluded is not realisable.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart (nn nn_norm nn_orth nn_sq sum_one)

namespace HeightSupports

set_option linter.unusedSectionVars false

/-! ### The three rules -/

theorem cosSq_symm (u w : E) : cosSq u w = cosSq w u := by unfold cosSq; rw [real_inner_comm, mul_comm]

/-- **The three entries of a ray to a base sum to one.** -/
theorem base_sum {p a b c : E} (hp : p ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) :
    cosSq p a + cosSq p b + cosSq p c = 1 := by
  have := sum_one (nn_norm hp) (nn_norm ha) (nn_norm hb) (nn_norm hc) (nn_orth hab) (nn_orth hac) (nn_orth hbc)
  rwa [nn_sq, nn_sq, nn_sq] at this

/-- **For an orthogonal pair the sum is at most one.** -/
theorem pair_sum {p a b : E} (hp : p ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : ⟪a, b⟫_ℝ = 0) : cosSq p a + cosSq p b ≤ 1 := by
  obtain ⟨n, -, -, -, h⟩ := pair_bound.third_axis ha hb hab
  linarith [h p hp, cosSq_nonneg' p n]

/-- **A path `p, a, b, q` of perpendicular pairs**: `d(p,q) = (1 - d(p,b)) (1 - d(a,q))`.  (`p = b`, `q = a` or `p = q` are allowed.) -/
theorem path_rule {p a b q : E} (hp : p ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (hpa : ⟪p, a⟫_ℝ = 0) (hab : ⟪a, b⟫_ℝ = 0) (hbq : ⟪b, q⟫_ℝ = 0) :
    cosSq p q = (1 - cosSq p b) * (1 - cosSq a q) := by
  obtain ⟨n, n0, na, nb, h⟩ := pair_bound.third_axis ha hb hab
  have e1 : 1 - cosSq p b = cosSq p n := by
    have := h p hp
    rw [(cosSq_eq_zero hp ha).2 hpa] at this; linarith
  have e2 : 1 - cosSq a q = cosSq q n := by
    have := h q hq
    rw [(cosSq_eq_zero hq hb).2 (by rw [real_inner_comm]; exact hbq), cosSq_symm q a] at this; linarith
  rw [e1, e2]
  have hx := SevenApart.expand (nn_norm ha) (nn_norm hb) (nn_norm n0) (nn_orth hab) (nn_orth (by rw [real_inner_comm]; exact na))
    (nn_orth (by rw [real_inner_comm]; exact nb)) (nn q)
  have z1 : ⟪nn p, nn a⟫_ℝ = 0 := nn_orth hpa
  have z2 : ⟪nn q, nn b⟫_ℝ = 0 := nn_orth (by rw [real_inner_comm]; exact hbq)
  rw [← nn_sq p q, ← nn_sq p n, ← nn_sq q n]
  have : ⟪nn p, nn q⟫_ℝ = ⟪nn q, nn n⟫_ℝ * ⟪nn p, nn n⟫_ℝ := by
    nth_rw 1 [hx]
    simp only [inner_add_right, real_inner_smul_right, z1, z2]; ring
  rw [this]; ring

/-! ### Intervals with whole ends -/

/-- The scale of the program. -/
def One : ℤ := 2 ^ 23

/-- An interval for a number in `[0, 1]`, ends in units of `1 / One`. -/
structure Iv where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

/-- `d` lies in the interval. -/
def Iv.Has (I : Iv) (d : ℝ) : Prop := (I.lo : ℝ) ≤ d * One ∧ d * One ≤ I.hi

/-- `meet`: the common part. -/
def Iv.meet (I : Iv) (l h : ℤ) : Iv := ⟨max I.lo l, min I.hi h⟩

/-- `[One - hi, One - lo]`. -/
def Iv.compl (I : Iv) : Iv := ⟨One - I.hi, One - I.lo⟩

/-- Rounding up. -/
def ceil (a b : ℤ) : ℤ := (a + b - 1) / b

theorem one_pos : (0 : ℝ) < One := by norm_num [One]

theorem Iv.Has.meet {I : Iv} {d : ℝ} (h : I.Has d) {l u : ℤ} (h1 : (l : ℝ) ≤ d * One) (h2 : d * One ≤ u) : (I.meet l u).Has d := by
  unfold Iv.meet Iv.Has
  push_cast
  exact ⟨max_le h.1 h1, le_min h.2 h2⟩

theorem Iv.Has.compl {I : Iv} {d : ℝ} (h : I.Has d) : I.compl.Has (1 - d) := by
  unfold Iv.compl Iv.Has
  push_cast
  constructor <;> nlinarith [h.1, h.2]

theorem floor_le {a b : ℤ} {r : ℝ} (hb : 0 < b) (h : (a : ℝ) ≤ r * b) : ((a / b : ℤ) : ℝ) ≤ r := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : (a / b) * b ≤ a := Int.ediv_mul_le a hb.ne'
  have h2 : ((a / b : ℤ) : ℝ) * b ≤ a := by exact_mod_cast h1
  exact le_of_mul_le_mul_right (h2.trans h) hb'

theorem le_ceil {a b : ℤ} {r : ℝ} (hb : 0 < b) (h : r * b ≤ a) : r ≤ (ceil a b : ℤ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : a ≤ ceil a b * b := by
    unfold ceil
    have := Int.lt_ediv_add_one_mul_self (a + b - 1) hb
    nlinarith
  have h2 : (a : ℝ) ≤ (ceil a b : ℤ) * (b : ℝ) := by exact_mod_cast h1
  exact le_of_mul_le_mul_right (h.trans h2) hb'

/-- `up(p, q)` for the thresholds: a rational number `p / q`, rounded up to the scale. -/
theorem le_up {p q : ℤ} (hq : 0 < q) {r : ℝ} (h : r ≤ p / q) : r * One ≤ (ceil (p * One) q : ℤ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine le_ceil hq ?_
  rw [le_div_iff₀ hq'] at h
  push_cast
  nlinarith [one_pos]

/-- Bounds for `z = a b` from those of `a` and `b`; all numbers at least 0. -/
def Iv.prod (I J : Iv) : ℤ × ℤ := (I.lo * J.lo / One, ceil (I.hi * J.hi) One)

/-- Bounds for `a` from `z = a b`, `a ≤ 1`; zero divisors are allowed. -/
def Iv.quot (Z J : Iv) : ℤ × ℤ := (if J.hi = 0 then 0 else Z.lo * One / J.hi, if J.lo ≤ Z.hi then One else ceil (Z.hi * One) J.lo)

theorem prod_has {I J : Iv} {a b : ℝ} (hI : I.Has a) (hJ : J.Has b) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (i0 : 0 ≤ I.lo) (j0 : 0 ≤ J.lo) :
    ((I.prod J).1 : ℝ) ≤ a * b * One ∧ a * b * One ≤ (I.prod J).2 := by
  have hO := one_pos
  have hO' : (0 : ℤ) < One := by norm_num [One]
  have i0' : (0 : ℝ) ≤ I.lo := by exact_mod_cast i0
  have j0' : (0 : ℝ) ≤ J.lo := by exact_mod_cast j0
  constructor
  · refine floor_le hO' ?_
    push_cast
    calc (I.lo : ℝ) * J.lo ≤ (a * One) * (b * One) := mul_le_mul hI.1 hJ.1 j0' (by positivity)
      _ = _ := by ring
  · refine le_ceil hO' ?_
    push_cast
    calc a * b * One * One = (a * One) * (b * One) := by ring
      _ ≤ _ := mul_le_mul hI.2 hJ.2 (by positivity) (le_trans (by positivity) hI.2)

theorem quot_has {Z J : Iv} {a b : ℝ} (hZ : Z.Has (a * b)) (hJ : J.Has b) (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) :
    ((Z.quot J).1 : ℝ) ≤ a * One ∧ a * One ≤ (Z.quot J).2 := by
  have hO := one_pos
  constructor
  · unfold Iv.quot
    dsimp only
    split_ifs with h
    · push_cast; positivity
    · have h0 : (0 : ℝ) ≤ J.hi := le_trans (by positivity) hJ.2
      have h1 : 0 < J.hi := lt_of_le_of_ne (by exact_mod_cast h0) (Ne.symm h)
      refine floor_le h1 ?_
      push_cast
      calc (Z.lo : ℝ) * One ≤ (a * b * One) * One := mul_le_mul_of_nonneg_right hZ.1 hO.le
        _ = (a * One) * (b * One) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hJ.2 (by positivity)
  · unfold Iv.quot
    dsimp only
    split_ifs with h
    · nlinarith
    · have z0 : (0 : ℝ) ≤ Z.hi := le_trans (by positivity) hZ.2
      have h1 : 0 < J.lo := lt_of_le_of_lt (by exact_mod_cast z0) (not_le.1 h)
      refine le_ceil h1 ?_
      push_cast
      calc a * One * J.lo ≤ (a * One) * (b * One) := mul_le_mul_of_nonneg_left hJ.1 (by positivity)
        _ = (a * b * One) * One := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hZ.2 hO.le

/-! ### Boxes and the search -/

/-- An interval for every pair. -/
abbrev Box (ι : Type) := ι → Iv

/-- The rules that apply to a graph, as lists of names of pairs: `sums` (three entries to a base), `pairs` (two entries to a perpendicular pair),
`paths` (`(i, j, k)`: `d k = (1 - d i) (1 - d j)`). -/
structure Rules (ι : Type) where
  sums : Set (ι × ι × ι)
  pairs : Set (ι × ι)
  paths : Set (ι × ι × ι)

variable {ι : Type}

/-- `d` satisfies the rules and lies in `[0, 1]`. -/
structure Rules.Solution (C : Rules ι) (d : ι → ℝ) : Prop where
  low : ∀ i, 0 ≤ d i
  high : ∀ i, d i ≤ 1
  sum : ∀ t ∈ C.sums, d t.1 + d t.2.1 + d t.2.2 = 1
  pair : ∀ t ∈ C.pairs, d t.1 + d t.2 ≤ 1
  path : ∀ t ∈ C.paths, d t.2.2 = (1 - d t.1) * (1 - d t.2.1)

/-- The solution lies in the box. -/
def In (b : Box ι) (d : ι → ℝ) : Prop := ∀ i, (b i).Has (d i)

variable [DecidableEq ι]

/-- Narrow one entry. -/
def Box.meet (b : Box ι) (i : ι) (l h : ℤ) : Box ι := Function.update b i ((b i).meet l h)

/-- The coordinatewise hull. -/
def Box.hull (a b : Box ι) : Box ι := fun i => ⟨min (a i).lo (b i).lo, max (a i).hi (b i).hi⟩

/-- The lower half at `m`; the point `m` belongs to both halves. -/
def Box.left (b : Box ι) (i : ι) (m : ℤ) : Box ι := Function.update b i ⟨(b i).lo, m⟩

/-- The upper half at `m`. -/
def Box.right (b : Box ι) (i : ι) (m : ℤ) : Box ι := Function.update b i ⟨m, (b i).hi⟩

mutual
/-- **The steps of the program** that make a box smaller. -/
inductive Narrow (C : Rules ι) : Box ι → Box ι → Prop
  | refl (b : Box ι) : Narrow C b b
  | trans {a b c : Box ι} : Narrow C a b → Narrow C b c → Narrow C a c
  /-- a sum rule: the entry `i` lies in `[One - hi - hi, One - lo - lo]` (the rule is used for its three entries in turn) -/
  | sum (b : Box ι) {i j k : ι} (h : (i, j, k) ∈ C.sums ∨ (j, i, k) ∈ C.sums ∨ (j, k, i) ∈ C.sums) :
      Narrow C b (b.meet i (One - (b j).hi - (b k).hi) (One - (b j).lo - (b k).lo))
  /-- a perpendicular pair: at most `One - lo` -/
  | pair (b : Box ι) {i j : ι} (h : (i, j) ∈ C.pairs ∨ (j, i) ∈ C.pairs) : Narrow C b (b.meet i 0 (One - (b j).lo))
  /-- a path: the product, used only with ends of the right sign -/
  | prod (b : Box ι) {i j k : ι} (h : (i, j, k) ∈ C.paths) (hi : (b i).hi ≤ One) (hj : (b j).hi ≤ One) :
      Narrow C b (b.meet k ((b i).compl.prod (b j).compl).1 ((b i).compl.prod (b j).compl).2)
  /-- a path: the quotient -/
  | quot (b : Box ι) {i j k : ι} (h : (i, j, k) ∈ C.paths ∨ (j, i, k) ∈ C.paths) :
      Narrow C b (b.meet i (One - ((b k).quot (b j).compl).2) (One - ((b k).quot (b j).compl).1))
  /-- both halves survive: the hull of what is left of them -/
  | hull (b : Box ι) {l r : Box ι} (i : ι) (m : ℤ) : Narrow C (b.left i m) l → Narrow C (b.right i m) r → Narrow C b (l.hull r)
  /-- the upper half is excluded -/
  | keepLeft (b : Box ι) (i : ι) (m : ℤ) : Refuted C (b.right i m) → Narrow C b (b.left i m)
  /-- the lower half is excluded -/
  | keepRight (b : Box ι) (i : ι) (m : ℤ) : Refuted C (b.left i m) → Narrow C b (b.right i m)

/-- **The box is excluded.** -/
inductive Refuted (C : Rules ι) : Box ι → Prop
  /-- an empty interval -/
  | empty {b : Box ι} (i : ι) : (b i).hi < (b i).lo → Refuted C b
  | after {b b' : Box ι} : Narrow C b b' → Refuted C b' → Refuted C b
  /-- a split: both halves are excluded -/
  | split {b : Box ι} (i : ι) (m : ℤ) : Refuted C (b.left i m) → Refuted C (b.right i m) → Refuted C b
end

theorem In.meet {b : Box ι} {d : ι → ℝ} (h : In b d) {i : ι} {l u : ℤ} (h1 : (l : ℝ) ≤ d i * One) (h2 : d i * One ≤ u) : In (b.meet i l u) d := by
  intro j
  unfold Box.meet
  by_cases e : j = i
  · subst e; rw [Function.update_self]; exact (h j).meet h1 h2
  · rw [Function.update_of_ne e]; exact h j

/-- **Each bisection includes its midpoint on both sides**: a solution lies in one of the halves. -/
theorem In.halves {b : Box ι} {d : ι → ℝ} (h : In b d) (i : ι) (m : ℤ) : In (b.left i m) d ∨ In (b.right i m) d := by
  rcases le_total (d i * One) m with hm | hm
  · left; intro j
    unfold Box.left
    by_cases e : j = i
    · subst e; rw [Function.update_self]; exact ⟨(h j).1, hm⟩
    · rw [Function.update_of_ne e]; exact h j
  · right; intro j
    unfold Box.right
    by_cases e : j = i
    · subst e; rw [Function.update_self]; exact ⟨hm, (h j).2⟩
    · rw [Function.update_of_ne e]; exact h j

theorem In.hull_left {a b : Box ι} {d : ι → ℝ} (h : In a d) : In (a.hull b) d := fun i =>
  ⟨le_trans (by exact_mod_cast min_le_left _ _) (h i).1, (h i).2.trans (by exact_mod_cast le_max_left _ _)⟩

theorem In.hull_right {a b : Box ι} {d : ι → ℝ} (h : In b d) : In (a.hull b) d := fun i =>
  ⟨le_trans (by exact_mod_cast min_le_right _ _) (h i).1, (h i).2.trans (by exact_mod_cast le_max_right _ _)⟩

mutual
/-- No step loses a solution. -/
theorem narrow_sound {C : Rules ι} {d : ι → ℝ} (hd : C.Solution d) {b b' : Box ι} : Narrow C b b' → In b d → In b' d
  | .refl _, h => h
  | .trans h1 h2, h => narrow_sound hd h2 (narrow_sound hd h1 h)
  | .sum b (i := i) (j := j) (k := k) hs, h => by
      have e : d i + d j + d k = 1 := by
        rcases hs with hs | hs | hs
        · exact hd.sum _ hs
        · have := hd.sum _ hs; dsimp only at this; linarith
        · have := hd.sum _ hs; dsimp only at this; linarith
      have e' : d i * One + d j * One + d k * One = One := by rw [← add_mul, ← add_mul, e, one_mul]
      refine h.meet ?_ ?_ <;> push_cast
      · linarith [(h j).2, (h k).2]
      · linarith [(h j).1, (h k).1]
  | .pair b (i := i) (j := j) hs, h => by
      have e : d i + d j ≤ 1 := by
        rcases hs with hs | hs
        · exact hd.pair _ hs
        · have := hd.pair _ hs; dsimp only at this; linarith
      have hO := one_pos
      have := hd.low i
      refine h.meet ?_ ?_ <;> push_cast
      · positivity
      · nlinarith [(h j).1]
  | .prod b (i := i) (j := j) (k := k) hs hi hj, h => by
      have := prod_has (h i).compl (h j).compl (by linarith [hd.high i]) (by linarith [hd.high j]) (by unfold Iv.compl; dsimp only; linarith)
        (by unfold Iv.compl; dsimp only; linarith)
      rw [← hd.path _ hs] at this
      exact h.meet this.1 this.2
  | .quot b (i := i) (j := j) (k := k) hs, h => by
      have e : d k = (1 - d i) * (1 - d j) := by
        rcases hs with hs | hs
        · exact hd.path _ hs
        · have := hd.path _ hs; dsimp only at this; rw [this, mul_comm]
      have hk := h k
      rw [e] at hk
      have := quot_has hk (h j).compl (by linarith [hd.high i]) (by linarith [hd.low i]) (by linarith [hd.high j])
      refine h.meet ?_ ?_ <;> push_cast <;> linarith [this.1, this.2]
  | .hull b i m h1 h2, h => (h.halves i m).elim (fun h' => (narrow_sound hd h1 h').hull_left) fun h' => (narrow_sound hd h2 h').hull_right
  | .keepLeft b i m h1, h => (h.halves i m).resolve_right (sound hd h1)
  | .keepRight b i m h1, h => (h.halves i m).resolve_left (sound hd h1)

/-- **An excluded box contains no solution.** -/
theorem sound {C : Rules ι} {d : ι → ℝ} (hd : C.Solution d) {b : Box ι} : Refuted C b → ¬In b d
  | .empty i h, hb => by
      have := (hb i).1.trans (hb i).2
      exact absurd h (not_lt.2 (by exact_mod_cast this))
  | .after h1 h2, hb => sound hd h2 (narrow_sound hd h1 hb)
  | .split i m h1 h2, hb => (hb.halves i m).elim (sound hd h1) (sound hd h2)
end

/-! ### The graph with the pole -/

section
variable {V : Type} (g : SimpleGraph V)

/-- **The rules of a graph** (names of pairs: `V × V`, both orders).  The conditions are those of the program without its restrictions to avoid repeats,
so every rule that the program uses is one of these. -/
def rulesOf : Rules (V × V) where
  sums := {t | ∃ p a b c, g.Adj a b ∧ g.Adj a c ∧ g.Adj b c ∧ t = ((p, a), (p, b), (p, c))}
  pairs := {t | ∃ p a b, g.Adj a b ∧ t = ((p, a), (p, b))}
  paths := {t | ∃ p a b q, g.Adj p a ∧ g.Adj a b ∧ g.Adj b q ∧ t = ((p, b), (a, q), (p, q))}

/-- The squared cosines of any realisation solve the rules. -/
theorem solution_of {y : V → E} (h0 : ∀ v, y v ≠ 0) (hg : ∀ a b, g.Adj a b → ⟪y a, y b⟫_ℝ = 0) : (rulesOf g).Solution fun t => cosSq (y t.1) (y t.2) where
  low t := cosSq_nonneg' _ _
  high t := cosSq_le_one _ _
  sum := by
    rintro _ ⟨p, a, b, c, h1, h2, h3, rfl⟩
    exact base_sum (h0 p) (h0 a) (h0 b) (h0 c) (hg _ _ h1) (hg _ _ h2) (hg _ _ h3)
  pair := by
    rintro _ ⟨p, a, b, h1, rfl⟩
    exact pair_sum (h0 p) (h0 a) (h0 b) (hg _ _ h1)
  path := by
    rintro _ ⟨p, a, b, q, h1, h2, h3, rfl⟩
    exact path_rule (h0 p) (h0 a) (h0 b) (h0 q) (hg _ _ h1) (hg _ _ h2) (hg _ _ h3)

/-- **What the starting box may use**: `[0, 0]` on specified pairs, `[0, One]` elsewhere, and for pairs with the pole `o` any interval that contains the
support interval (1), computed with the rays without a specified right angle to `o`. -/
structure Start (o : V) (F : Finset (Finset V)) (b : Box (V × V)) : Prop where
  edge : ∀ p q, g.Adj p q → (b (p, q)).lo ≤ 0 ∧ 0 ≤ (b (p, q)).hi
  other : ∀ p q, ¬g.Adj p q → p ≠ o → q ≠ o → (b (p, q)).lo ≤ 0 ∧ One ≤ (b (p, q)).hi
  pole : ∀ v, ¬g.Adj o v → ∀ t ∈ ({(o, v), (v, o)} : Set (V × V)),
    ((b t).lo : ℝ) ≤ (1 - B (forceSize g {a | ¬g.Adj o a} F v)) * One ∧ B (forbidSize g {a | ¬g.Adj o a} F v) * One ≤ (b t).hi

/-- **056bc, the terminal test.**  Let `g` be the retained graph on rays with a pole `o`, `F` a list of its triples.  If the box made from the supports is
excluded, no different rays in space have all these right angles. -/
theorem no_realisation [DecidableEq V] {o : V} {F : Finset (Finset V)} (hF : ∀ t ∈ F, g.IsNClique 3 t) {b : Box (V × V)} (hb : Start g o F b)
    (hr : Refuted (rulesOf g) b) : ¬∃ y : V → E, IsRays y ∧ ∀ p q, g.Adj p q → ⟪y p, y q⟫_ℝ = 0 := by
  rintro ⟨y, hy, hg⟩
  have R : Realises g {a | ¬g.Adj o a} F y (y o) :=
    ⟨hy, hy.ne_zero o, fun t ht => (hF t ht).mono fun a b hab => ⟨hab.ne, hg a b hab⟩, hg, fun a ha hoa => ha (hg _ _ hoa)⟩
  refine sound (solution_of g hy.ne_zero hg) hr fun t => ?_
  obtain ⟨p, q⟩ := t
  have hO := one_pos
  by_cases h : g.Adj p q
  · obtain ⟨h1, h2⟩ := hb.edge p q h
    unfold Iv.Has
    dsimp only
    rw [(cosSq_eq_zero (hy.ne_zero p) (hy.ne_zero q)).2 (hg p q h), zero_mul]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · have key : ∀ v, ¬g.Adj o v → ∀ t ∈ ({(o, v), (v, o)} : Set (V × V)), (b t).Has (cosSq (y o) (y v)) := fun v hv t ht => by
      obtain ⟨h1, h2⟩ := hb.pole v hv t ht
      obtain ⟨h3, h4⟩ := support_interval R v
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right h3 hO.le), le_trans (mul_le_mul_of_nonneg_right h4 hO.le) h2⟩
    by_cases hp : p = o
    · subst hp; exact key q h _ (Or.inl rfl)
    by_cases hq : q = o
    · subst hq; dsimp only; rw [cosSq_symm]; exact key p (fun h' => h h'.symm) _ (Or.inr rfl)
    obtain ⟨h1, h2⟩ := hb.other p q h hp hq
    have h3 : ((b (p, q)).lo : ℝ) ≤ 0 := by exact_mod_cast h1
    have h4 : (One : ℝ) ≤ (b (p, q)).hi := by exact_mod_cast h2
    exact ⟨h3.trans (mul_nonneg (cosSq_nonneg' _ _) hO.le), le_trans (by nlinarith [cosSq_le_one (y p) (y q)]) h4⟩

end

/-! ### The thresholds of the program -/

/-- The entries of the array `cost`. -/
def cost : ℕ → ℤ
  | 0 | 1 => 0
  | 2 => ceil (1 * One) 9
  | 3 => ceil (1 * One) 5
  | 4 => ceil (279 * 279 * One) 250000
  | 5 => ceil (69 * 69 * One) 10000
  | 6 => ceil (49 * One) 64
  | 7 => ceil (31 * 31 * One) (33 * 33)
  | 8 => ceil (1599 * 1599 * One) (1600 * 1600)
  | _ => One

/-- **The array `cost` bounds the table from above.** -/
theorem cost_ge (k : ℕ) : B k * One ≤ cost k := by
  by_cases h : k ≤ 8
  · rw [B_nat h]
    interval_cases k <;> simp only [NineCuts.bud, cost]
    · simp
    · simp
    all_goals
      refine le_up (by norm_num) ?_
      norm_num
  · rw [B_big (by exact_mod_cast h)]
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 9 := ⟨k - 9, by omega⟩
    simp [cost]

/-- **From supports to the starting box**: a support of size `k` of the first kind justifies the upper end `cost k`, one of the second kind the lower end
`One - cost k`, for the intervals of `Start`. -/
theorem ends_from_supports {V : Type} {H : SimpleGraph V} {S : Set V} {F : Finset (Finset V)} {v : V} {k : ℕ} :
    (forbidSize H S F v ≤ k → B (forbidSize H S F v) * One ≤ cost k) ∧
    (forceSize H S F v ≤ k → ((One - cost k : ℤ) : ℝ) ≤ (1 - B (forceSize H S F v)) * One) := by
  have key : ∀ j : ℕ∞, j ≤ k → B j * One ≤ cost k := fun j hj =>
    (mul_le_mul_of_nonneg_right (B_mono hj) one_pos.le).trans (cost_ge k)
  refine ⟨key _, fun h => ?_⟩
  have := key _ h
  push_cast; linarith

end HeightSupports
