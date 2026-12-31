import VirtualContact.Costs

/-!
# The count

`Pair x T a b`: a list `T` of ten bases that has a colouring, all rays covered, with `a` and `b` in every colouring and `|cos| ≤ 1/3`; the three facts
about multiplicities are proved in `Reduce.lean`.  `reduce`: at most 27 rays are possible only with 27 rays, three rays in two bases, and
both `a` and `b` in one base.
-/

set_option linter.unusedSectionVars false

open scoped InnerProductSpace

namespace VirtualContact

open Classical TriangleRules Exchange Cutting
open FlatBudget
open NoFourfold (Covered Shared through)
open ReflectedRepairs (mass ex vv)
open HighMultiplicity (mult zz most occ mates mem_mates card_mates numSh)

variable {V : Type} [Fintype V] {T : Finset (Finset V)} {x : V → E} {a b : V}

/-- A purported counterexample to the forced-pair theorem on a list of ten bases. -/
structure Pair (x : V → E) (T : Finset (Finset V)) (a b : V) : Prop where
  rays : IsRays x
  base : ∀ t ∈ T, IsBase x t
  ten : T.card = 10
  ne : a ≠ b
  cov : ∀ v, Covered T v
  forced : ThreeForced.ForcedSet (orthGraph x) T {a, b}
  low : TwoTerminals.absCos (x a) (x b) ≤ 1 / 3
  /-- a neighbour of `a` or `b` is in one base -/
  priv : ∀ v, (orthGraph x).Adj a v ∨ (orthGraph x).Adj b v → mult T v = 1
  /-- `a` and `b` are in at most two bases -/
  twice : mult T a ≤ 2 ∧ mult T b ≤ 2

namespace Pair

lemma emb (S : Pair x T a b) : IsEmbedding (orthGraph x) x := ⟨S.rays.ne_zero, S.rays.not_parallel, fun _ _ h => h.2⟩
lemma pos (S : Pair x T a b) : TakeOver.Position (orthGraph x) x := pos_of S.emb
lemma lin (S : Pair x T a b) : Linear T := linear_of_embedding S.emb S.base
lemma symm (S : Pair x T a b) : Pair x T b a := ⟨S.rays, S.base, S.ten, S.ne.symm, S.cov, by rw [Set.pair_comm]; exact S.forced, by
  have : TwoTerminals.absCos (x b) (x a) = TwoTerminals.absCos (x a) (x b) := by
    unfold TwoTerminals.absCos ThreeSquares.cosSq; rw [real_inner_comm, mul_comm]
  rw [this]; exact S.low, fun v h => S.priv v h.symm, S.twice.symm⟩

lemma one_le (S : Pair x T a b) (v : V) : 1 ≤ mult T v := covered_iff.1 (S.cov v)

/-- A shared terminal has no shared mates. -/
lemma no_mates (S : Pair x T a b) : zz T a = 0 := by
  rw [← card_mates S.lin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨t, ht, h1, h2, h3, h4⟩ := mem_mates.1 hu
  have := S.priv u (Or.inl ((S.base t ht).isClique h1 h2 h3.symm))
  have := NoFourfold.shared_iff.1 h4
  unfold mult at *; omega

/-- What `v` uses of the budget. -/
noncomputable def use (x : V → E) (T : Finset (Finset V)) (v : V) : ℤ :=
  mult T v * (mult T v - 1) + (2 * mult T v - 1) * ex (orthGraph x) T v + if Shared T v then (2 * (mult T v : ℤ) - 3) * zz T v else 0

lemma use_nonneg (S : Pair x T a b) (v : V) : 0 ≤ use x T v := by
  have h1 : (1:ℤ) ≤ mult T v := by exact_mod_cast S.one_le v
  unfold use
  have a1 : (0:ℤ) ≤ mult T v * (mult T v - 1) := mul_nonneg (by linarith) (by linarith)
  have a2 : (0:ℤ) ≤ (2 * mult T v - 1) * ex (orthGraph x) T v := mul_nonneg (by linarith) (Int.natCast_nonneg _)
  split_ifs with h
  · have h2 : (2:ℤ) ≤ mult T v := by exact_mod_cast NoFourfold.shared_iff.1 h
    have a3 : (0:ℤ) ≤ (2 * mult T v - 3) * zz T v := mul_nonneg (by linarith) (Int.natCast_nonneg _)
    linarith
  · linarith

lemma sum_use (S : Pair x T a b) : ∑ v, use x T v ≤ 90 := by
  have := budget S.rays S.base S.lin
  unfold use
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [S.ten] at this; norm_num at this ⊢; exact this

lemma use_le (S : Pair x T a b) (v : V) : use x T v ≤ 90 :=
  (Finset.single_le_sum (fun v _ => S.use_nonneg v) (Finset.mem_univ v)).trans S.sum_use

/-- The charge of `v`: its losses, and at a terminal the directions in which it is farther. -/
noncomputable def ch (x : V → E) (T : Finset (Finset V)) (a b v : V) : ℝ :=
  mass (Lo (orthGraph x) T x v) + (if v = a then mass (Fr (orthGraph x) T x a b) else 0) + if v = b then mass (Fr (orthGraph x) T x b a) else 0

lemma sum_ch (S : Pair x T a b) : 10 ^ 7 ≤ ∑ v, ch x T a b v := by
  have := forced_mass S.pos S.base S.lin S.cov S.forced
  unfold ch
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a, Finset.sum_ite_eq' Finset.univ b]
  simpa using this

/-- The number of terminals among `v`. -/
noncomputable def te (a b v : V) : ℤ := if v = a ∨ v = b then 1 else 0

lemma ch_other {v : V} (h : ¬(v = a ∨ v = b)) : ch x T a b v = mass (Lo (orthGraph x) T x v) := by
  push Not at h; unfold ch; rw [ite_eq_right h.1, ite_eq_right h.2]; ring

lemma ch_a (S : Pair x T a b) : ch x T a b a = mass (Lo (orthGraph x) T x a) + mass (Fr (orthGraph x) T x a b) := by
  unfold ch; rw [ite_eq_left rfl, ite_eq_right S.ne]; ring

lemma ch_b (S : Pair x T a b) : ch x T a b b = mass (Lo (orthGraph x) T x b) + mass (Fr (orthGraph x) T x b a) := by
  unfold ch; rw [ite_eq_right S.ne.symm, ite_eq_left rfl]; ring

/-- A ray in one base. -/
lemma ch_priv (S : Pair x T a b) {v : V} (h : ¬Shared T v) : 2 * ch x T a b v ≤ ((517136 + 476164 * te a b v + 52480 * use x T v : ℤ) : ℝ) := by
  have h1 : mult T v = 1 := by
    have := S.one_le v; have := mt NoFourfold.shared_iff.2 h; unfold mult at *; omega
  have hu : use x T v = ex (orthGraph x) T v := by unfold use; rw [ite_eq_right h, h1]; ring
  rw [hu]
  by_cases ht : v = a ∨ v = b
  · have e : te a b v = 1 := ite_eq_left ht
    rw [e]; push_cast
    rcases ht with rfl | rfl
    · rw [S.ch_a]; have := terminal_one S.pos S.base S.lin S.low h1; linarith
    · rw [S.ch_b]; have := terminal_one S.pos S.base S.lin S.symm.low h1; linarith
  · have e : te a b v = 0 := ite_eq_right ht
    rw [e, ch_other ht]
    have := ReflectedRepairs.lo_private S.pos S.base S.lin h1
    have m2 : ((vv (ex (orthGraph x) T v) : ℕ) : ℝ) ≤ 258568 + 26240 * ex (orthGraph x) T v := by
      rcases Nat.lt_or_ge (ex (orthGraph x) T v) 2 with h | h
      · interval_cases (ex (orthGraph x) T v) <;> norm_num [vv]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
        rw [hm]; unfold vv; rw [min_eq_right (by omega), Nat.add_sub_cancel_left]; push_cast; linarith
    change _ ≤ ((vv (ex (orthGraph x) T v) : ℕ) : ℝ) at this
    push_cast; linarith

lemma use_shared {v : V} (hT : ∀ t ∈ T, IsBase x t) (h : Shared T v) :
    use x T v = bud (mult T v) (occ T 2 v + 2 * occ T 3 v) (ex (orthGraph x) T v) := by
  unfold use bud; rw [ite_eq_left h, (HighMultiplicity.zz_eq hT h).1]

lemma ch_term (S : Pair x T a b) (h : Shared T a) : 2 * ch x T a b a ≤ ((1148340 + 52480 * use x T a : ℤ) : ℝ) := by
  have h2 : mult T a = 2 := le_antisymm S.twice.1 (NoFourfold.shared_iff.1 h)
  have hu : use x T a = 2 + 3 * ex (orthGraph x) T a := by unfold use; rw [ite_eq_left h, h2, S.no_mates]; push_cast; ring
  rw [S.ch_a, hu]
  have := terminal_two S.pos S.base S.lin S.low h2 S.no_mates
  push_cast; linarith

lemma ch_symm (v : V) : ch x T b a v = ch x T a b v := by unfold ch; ring

/-- A shared terminal: one of `a`, `b`. -/
lemma ch_term' (S : Pair x T a b) {v : V} (h : Shared T v) (ht : v = a ∨ v = b) :
    2 * ch x T a b v ≤ ((1148340 + 52480 * use x T v : ℤ) : ℝ) ∧ mult T v = 2 ∧ occ T 2 v = 0 ∧ occ T 3 v = 0 := by
  rcases ht with rfl | rfl
  · have := (HighMultiplicity.zz_eq S.base h).1; rw [S.no_mates] at this
    exact ⟨S.ch_term h, le_antisymm S.twice.1 (NoFourfold.shared_iff.1 h), by omega, by omega⟩
  · have := (HighMultiplicity.zz_eq S.base h).1; rw [S.symm.no_mates] at this
    exact ⟨by rw [← ch_symm]; exact S.symm.ch_term h, le_antisymm S.twice.2 (NoFourfold.shared_iff.1 h), by omega, by omega⟩

/-- A ray in two or more bases, with a linear bound. -/
lemma ch_lin (S : Pair x T a b) {p e k : ℤ} (hl : okLin p e k = true) (hpe : 672176 ≤ p + e) {v : V} (h : Shared T v) :
    2 * ch x T a b v ≤ ((VirtualContact.lin p e k (mult T v) (occ T 2 v) (occ T 3 v) + 476164 * te a b v + 52480 * use x T v : ℤ) : ℝ) := by
  by_cases ht : v = a ∨ v = b
  · obtain ⟨h1, h2, h3, h4⟩ := S.ch_term' h ht
    have e1 : te a b v = 1 := ite_eq_left ht
    refine h1.trans ?_
    rw [e1, h2, h3, h4]; unfold VirtualContact.lin
    refine Int.cast_le.2 ?_
    norm_num; linarith
  · have e1 : te a b v = 0 := ite_eq_right ht
    rw [ch_other ht, e1]
    refine (lo_U2 S.pos S.base S.lin h).trans ?_
    have hb := use_shared S.base h
    have := lin_of hl (r := mult T v) (b := occ T 2 v) (c := occ T 3 v) (m := ex (orthGraph x) T v) (NoFourfold.shared_iff.1 h)
      (HighMultiplicity.zz_eq S.base h).2 (by rw [← hb]; exact S.use_le v)
    rw [← hb] at this
    have h' : ((U2 (mult T v) (occ T 2 v) (occ T 3 v) (ex (orthGraph x) T v) : ℤ) : ℝ) ≤ _ := Int.cast_le.2 this
    refine le_trans (by push_cast; exact le_rfl) (h'.trans (Int.cast_le.2 (by linarith)))

/-! ### Sums -/

/-- The number of rays in two or more bases. -/
noncomputable def h (T : Finset (Finset V)) : ℕ := (Finset.univ.filter (Shared T)).card

lemma sum_te (S : Pair x T a b) : ∑ v, te a b v = 2 := by
  unfold te
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : Finset.univ.filter (fun v => v = a ∨ v = b) = {a, b} := by ext v; simp
  rw [this, Finset.card_pair S.ne]; rfl

lemma sum_excess (S : Pair x T a b) : ∑ v with Shared T v, ((mult T v : ℤ) - 1) = 30 - Fintype.card V := by
  have h1 := HighMultiplicity.sum_mult (T := T) S.base
  have h2 : T.biUnion id = Finset.univ := by
    ext v; obtain ⟨t, ht, hv⟩ := S.cov v; simpa using ⟨t, ht, hv⟩
  rw [h2, Finset.card_univ, S.ten] at h1
  have h3 : ∑ v with Shared T v, ((mult T v : ℤ) - 1) = ((∑ v with Shared T v, (mult T v - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [Nat.cast_sub (S.one_le v)]; rfl
  rw [h3]; omega

lemma sum_sq (S : Pair x T a b) : ∑ v with Shared T v, (((occ T 2 v + 2 * occ T 3 v : ℕ) : ℤ) ^ 2 - 2 * occ T 3 v) ≤ (h T : ℤ) * (h T - 1) := by
  have m := HighMultiplicity.mate_count x (orthGraph x) T S.emb S.base
  have o := HighMultiplicity.sum_occ (T := T) 3
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have o' : (∑ v with Shared T v, (occ T 3 v : ℤ)) = 3 * HighMultiplicity.bases T 3 := by exact_mod_cast o
  have m' : (∑ v with Shared T v, ((occ T 2 v + 2 * occ T 3 v : ℕ) : ℤ) ^ 2) ≤ ((numSh T * (numSh T - 1) : ℕ) : ℤ) + 6 * HighMultiplicity.bases T 3 := by
    have : ∑ v with Shared T v, zz T v ^ 2 = ∑ v with Shared T v, (occ T 2 v + 2 * occ T 3 v) ^ 2 :=
      Finset.sum_congr rfl fun v hv => by rw [(HighMultiplicity.zz_eq S.base (Finset.mem_filter.1 hv).2).1]
    rw [this] at m; exact_mod_cast m
  have e : ((numSh T * (numSh T - 1) : ℕ) : ℤ) = (h T : ℤ) * (h T - 1) := by
    change ((h T * (h T - 1) : ℕ) : ℤ) = _
    rcases Nat.eq_zero_or_pos (h T) with h0 | h0
    · rw [h0]; simp
    · rw [Nat.cast_mul, Nat.cast_sub h0]; rfl
  rw [e] at m'; rw [o']; linarith

lemma split (f : V → ℝ) : ∑ v, f v = ∑ v with Shared T v, f v + ∑ v with ¬Shared T v, f v := (Finset.sum_filter_add_sum_filter_not _ _ _).symm

lemma card_priv : ((Finset.univ.filter fun v => ¬Shared T v).card : ℤ) = Fintype.card V - h T := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (Shared T)
  rw [Finset.card_univ] at this; unfold h; omega

/-- **The linear inequality** for a triple `(p, e, k)`. -/
lemma linear (S : Pair x T a b) {p e k : ℤ} (hl : okLin p e k = true) (hpe : 672176 ≤ p + e) (hk : 0 ≤ k) :
    (20000000 : ℤ) ≤ 517136 * (Fintype.card V - h T) + 952328 + 4723200 + p * (30 - Fintype.card V) + e * h T + k * ((h T : ℤ) * (h T - 1)) := by
  have a1 := S.sum_ch
  rw [split (T := T)] at a1
  have a2 := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) => S.ch_lin hl hpe (Finset.mem_filter.1 hv).2
  have a3 := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter fun v => ¬Shared T v) => S.ch_priv (Finset.mem_filter.1 hv).2
  rw [← Finset.mul_sum, ← Int.cast_sum] at a2 a3
  have a4 : ((20000000 : ℤ) : ℝ) ≤ ((∑ v with Shared T v, (VirtualContact.lin p e k (mult T v) (occ T 2 v) (occ T 3 v) + 476164 * te a b v + 52480 * use x T v) +
      ∑ v with ¬Shared T v, (517136 + 476164 * te a b v + 52480 * use x T v) : ℤ) : ℝ) := by
    rw [Int.cast_add]; push_cast at a2 a3 ⊢; linarith
  have a5 := Int.cast_le.1 a4
  refine a5.trans ?_
  have b1 := Finset.sum_filter_add_sum_filter_not Finset.univ (Shared T) fun v => te a b v
  have b2 := Finset.sum_filter_add_sum_filter_not Finset.univ (Shared T) fun v => use x T v
  rw [S.sum_te] at b1
  have b3 := S.sum_use
  have b4 := S.sum_excess
  have b5 := mul_le_mul_of_nonneg_left S.sum_sq hk
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [card_priv]
  have b6 : ∑ v with Shared T v, VirtualContact.lin p e k (mult T v) (occ T 2 v) (occ T 3 v) =
      p * ∑ v with Shared T v, ((mult T v : ℤ) - 1) + e * h T + k * ∑ v with Shared T v, (((occ T 2 v + 2 * occ T 3 v : ℕ) : ℤ) ^ 2 - 2 * occ T 3 v) := by
    unfold VirtualContact.lin
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold h; push_cast; ring
  rw [b6, b4]; linarith

/-- The two linear inequalities leave two cases. -/
lemma table : (List.range 28).all (fun n => (List.range 31).all fun h => decide (h ≤ 30 - n → h ≤ n →
    (20000000 : ℤ) ≤ 517136 * (n - h) + 952328 + 4723200 + -243908 * (30 - n) + 921316 * h + 20992 * (h * (h - 1)) →
    (20000000 : ℤ) ≤ 517136 * (n - h) + 952328 + 4723200 + 0 * (30 - n) + 809312 * h + 10000 * (h * (h - 1)) → n = 27 ∧ h = 3 ∨ n = 26 ∧ h = 4)) = true := by
  decide +kernel

lemma two_cases (S : Pair x T a b) (hV : Fintype.card V ≤ 27) : (Fintype.card V = 27 ∧ h T = 3 ∨ Fintype.card V = 26 ∧ h T = 4) ∧
    ∀ v, mult T v ≤ 2 := by
  have ge : ∀ v ∈ Finset.univ.filter (Shared T), (1:ℤ) ≤ (mult T v : ℤ) - 1 := fun v hv => by
    have : (2:ℤ) ≤ mult T v := by exact_mod_cast NoFourfold.shared_iff.1 (Finset.mem_filter.1 hv).2
    linarith
  have h1 := Finset.sum_le_sum ge
  rw [S.sum_excess, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  change (h T : ℤ) ≤ _ at h1
  have h2 : h T ≤ Fintype.card V := Finset.card_le_univ _
  have c := List.all_eq_true.1 (List.all_eq_true.1 table _ (List.mem_range.2 (show Fintype.card V < 28 by omega))) _ (List.mem_range.2 (show h T < 31 by omega))
  rw [decide_eq_true_eq] at c
  have c := c (by omega) h2 (S.linear ok_one (by norm_num) (by norm_num)) (S.linear ok_two (by norm_num) (by norm_num))
  refine ⟨c, fun v => ?_⟩
  by_contra hv
  have sv : Shared T v := NoFourfold.shared_iff.2 (by unfold mult at hv; omega)
  have h3 : ∑ v with Shared T v, (1:ℤ) < ∑ v with Shared T v, ((mult T v : ℤ) - 1) :=
    Finset.sum_lt_sum ge ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, sv⟩, by
      push Not at hv; have : (3:ℤ) ≤ mult T v := by exact_mod_cast hv
      linarith⟩
  rw [S.sum_excess, Finset.sum_const, nsmul_eq_mul, mul_one] at h3
  change (h T : ℤ) < _ at h3
  omega

/-- The number of shared rays of type `(b, c)`. -/
noncomputable def nt (T : Finset (Finset V)) (i j : ℕ) : ℕ := ∑ v with Shared T v, if occ T 2 v = i ∧ occ T 3 v = j then 1 else 0

/-- **The reduction**: only the case of 27 rays in 24 + 3 with both terminals in one base is left, and one of the
three shared rays has two shared mates. -/
theorem reduce (S : Pair x T a b) (hV : Fintype.card V ≤ 27) : Fintype.card V = 27 ∧ h T = 3 ∧ (∀ v, mult T v ≤ 2) ∧ mult T a = 1 ∧ mult T b = 1 ∧
    ∃ v, Shared T v ∧ zz T v = 2 := by
  obtain ⟨hc, h2⟩ := S.two_cases hV
  have h4 : h T ≤ 4 := by omega
  have r2 : ∀ {v}, Shared T v → mult T v = 2 := fun h => le_antisymm (h2 _) (NoFourfold.shared_iff.1 h)
  have hz : ∀ v, Shared T v → occ T 2 v + 2 * occ T 3 v + 1 ≤ h T := fun v hv => by
    rw [← (HighMultiplicity.zz_eq S.base hv).1, ← card_mates S.lin]
    have : insert v (mates T v) ⊆ Finset.univ.filter (Shared T) := fun u hu => by
      rcases Finset.mem_insert.1 hu with rfl | hu
      · simpa using hv
      · obtain ⟨_, -, -, -, -, h⟩ := mem_mates.1 hu; simpa using h
    have := Finset.card_le_card this
    rwa [Finset.card_insert_of_notMem fun h => by obtain ⟨_, -, -, -, h, -⟩ := mem_mates.1 h; exact h rfl] at this
  -- the five types
  have ty : ∀ v, Shared T v → (occ T 2 v = 0 ∧ occ T 3 v = 0) ∨ (occ T 2 v = 1 ∧ occ T 3 v = 0) ∨ (occ T 2 v = 2 ∧ occ T 3 v = 0) ∨
      (occ T 2 v = 0 ∧ occ T 3 v = 1) ∨ (occ T 2 v = 1 ∧ occ T 3 v = 1) := fun v hv => by
    have h1 := hz v hv
    have h3 := (HighMultiplicity.zz_eq S.base hv).2
    rw [r2 hv] at h3; omega
  -- a sum over the shared rays of a function of the type
  have lins : ∀ f : ℕ → ℕ → ℤ, ∑ v with Shared T v, f (occ T 2 v) (occ T 3 v) =
      f 0 0 * nt T 0 0 + f 1 0 * nt T 1 0 + f 2 0 * nt T 2 0 + f 0 1 * nt T 0 1 + f 1 1 * nt T 1 1 := fun f => by
    unfold nt
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rcases ty v (Finset.mem_filter.1 hv).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
  have n1 := lins fun _ _ => 1
  have n2 := lins fun i _ => i
  have n3 := lins fun _ j => j
  have n4 := lins fun i j => ((i + 2 * j : ℕ) : ℤ) ^ 2 - 2 * j
  have n5 := lins fun i j => price2 i j
  have q := S.sum_sq
  rw [n4] at q
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at n1
  change (h T : ℤ) = _ at n1
  have o2 : (∑ v with Shared T v, (occ T 2 v : ℤ)) = 2 * HighMultiplicity.bases T 2 := by exact_mod_cast HighMultiplicity.sum_occ (T := T) 2
  have o3 : (∑ v with Shared T v, (occ T 3 v : ℤ)) = 3 * HighMultiplicity.bases T 3 := by exact_mod_cast HighMultiplicity.sum_occ (T := T) 3
  rw [o2] at n2; rw [o3] at n3
  -- type `(1, 1)` needs four shared rays
  have n11 : h T = 3 → nt T 1 1 = 0 := fun h3 => Finset.sum_eq_zero fun v hv => by
    rw [ite_eq_right]; rintro ⟨a1, a2⟩; have := hz v (Finset.mem_filter.1 hv).2; omega
  -- the shared terminals
  set d : ℤ := ∑ v with Shared T v, te a b v with hd
  have d0 : d ≤ nt T 0 0 := by
    rw [hd]; unfold nt; push_cast
    refine Finset.sum_le_sum fun v hv => ?_
    unfold te
    by_cases ht : v = a ∨ v = b
    · obtain ⟨-, -, h3, h4⟩ := S.ch_term' (Finset.mem_filter.1 hv).2 ht
      rw [ite_eq_left ht, ite_eq_left ⟨h3, h4⟩]
    · rw [ite_eq_right ht]; split_ifs <;> norm_num
  -- a shared terminal has no shared mates, so it takes a place away
  have n20 : h T = 3 → 1 ≤ d → nt T 2 0 = 0 ∧ nt T 0 1 = 0 := fun h3 h1 => by
    obtain ⟨w, hw, tw⟩ : ∃ w ∈ Finset.univ.filter (Shared T), te a b w ≠ 0 := by
      by_contra hn; push Not at hn
      rw [hd, Finset.sum_eq_zero hn] at h1; norm_num at h1
    have tw : w = a ∨ w = b := by by_contra hn; exact tw (ite_eq_right hn)
    have sw := (Finset.mem_filter.1 hw).2
    obtain ⟨-, -, w3, w4⟩ := S.ch_term' sw tw
    have w0 : mates T w = ∅ := by
      rw [← Finset.card_eq_zero, card_mates S.lin, (HighMultiplicity.zz_eq S.base sw).1, w3, w4]
    have small : ∀ v, Shared T v → v ≠ w → occ T 2 v + 2 * occ T 3 v + 2 ≤ h T := fun v hv hne => by
      rw [← (HighMultiplicity.zz_eq S.base hv).1, ← card_mates S.lin]
      have nw : w ∉ mates T v := fun hm => by
        obtain ⟨t, k1, k2, k3, k4, k5⟩ := mem_mates.1 hm
        have : v ∈ mates T w := mem_mates.2 ⟨t, k1, k3, k2, k4.symm, hv⟩
        rw [w0] at this; simp at this
      have : insert w (insert v (mates T v)) ⊆ Finset.univ.filter (Shared T) := fun u hu => by
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact hw
        rcases Finset.mem_insert.1 hu with rfl | hu
        · simpa using hv
        · obtain ⟨_, -, -, -, -, h⟩ := mem_mates.1 hu; simpa using h
      have := Finset.card_le_card this
      rwa [Finset.card_insert_of_notMem (by simp [hne.symm, nw]), Finset.card_insert_of_notMem fun h => by
        obtain ⟨_, -, -, -, h, -⟩ := mem_mates.1 h; exact h rfl] at this
    constructor <;> refine Finset.sum_eq_zero fun v hv => ?_ <;> rw [ite_eq_right] <;> rintro ⟨a1, a2⟩ <;>
      have := small v (Finset.mem_filter.1 hv).2 (by rintro rfl; omega) <;> omega
  -- the total
  have a1 := S.sum_ch
  rw [split (T := T)] at a1
  have a2 := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) =>
    show 2 * ch x T a b v ≤ ((price2 (occ T 2 v) (occ T 3 v) + 599770 * te a b v + 52480 * use x T v : ℤ) : ℝ) by
      have hv := (Finset.mem_filter.1 hv).2
      by_cases ht : v = a ∨ v = b
      · obtain ⟨h1, -, h3, h4⟩ := S.ch_term' hv ht
        rw [h3, h4, show te a b v = 1 from ite_eq_left ht]
        refine h1.trans (Int.cast_le.2 ?_)
        norm_num [price2]
      · rw [ch_other ht, show te a b v = 0 from ite_eq_right ht]
        refine (lo_U2 S.pos S.base S.lin hv).trans ?_
        have hb := use_shared S.base hv
        have hle := S.use_le v
        rw [hb, r2 hv] at hle
        have := price2_le (b := occ T 2 v) (c := occ T 3 v) (m := ex (orthGraph x) T v) (by have := (HighMultiplicity.zz_eq S.base hv).2; rwa [r2 hv] at this)
          (by have := hz v hv; omega) hle
        rw [hb, r2 hv]
        have h' : ((U2 2 (occ T 2 v) (occ T 3 v) (ex (orthGraph x) T v) : ℤ) : ℝ) ≤ _ := Int.cast_le.2 this
        exact le_trans (by push_cast; exact le_rfl) (h'.trans (Int.cast_le.2 (by linarith)))
  have a3 := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter fun v => ¬Shared T v) => S.ch_priv (Finset.mem_filter.1 hv).2
  rw [← Finset.mul_sum, ← Int.cast_sum] at a2 a3
  have a4 : ((20000000 : ℤ) : ℝ) ≤ ((∑ v with Shared T v, ((price2 (occ T 2 v) (occ T 3 v) : ℤ) + 599770 * te a b v + 52480 * use x T v) +
      ∑ v with ¬Shared T v, (517136 + 476164 * te a b v + 52480 * use x T v) : ℤ) : ℝ) := by
    rw [Int.cast_add]; push_cast at a2 a3 ⊢; linarith
  have a5 := Int.cast_le.1 a4
  have b1 := Finset.sum_filter_add_sum_filter_not Finset.univ (Shared T) fun v => te a b v
  have b2 := Finset.sum_filter_add_sum_filter_not Finset.univ (Shared T) fun v => use x T v
  rw [S.sum_te] at b1
  have b3 := S.sum_use
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at a5
  rw [card_priv, n5] at a5
  norm_num [price2] at a5
  norm_num at n1 n2 n3 q
  have d1 : 0 ≤ d := Finset.sum_nonneg fun v _ => by unfold te; split_ifs <;> norm_num
  have d2 : 0 ≤ ∑ v with ¬Shared T v, te a b v := Finset.sum_nonneg fun v _ => by unfold te; split_ifs <;> norm_num
  have key : h T = 3 ∧ d = 0 ∧ (1:ℤ) ≤ nt T 2 0 + nt T 0 1 := by
    rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · have h11 := n11 c2
      rw [c1, c2] at a5; rw [c2] at n1 q; norm_num at q a5 n1
      have dz : d = 0 := by
        by_contra hne
        have := n20 c2 (by omega)
        have b0 : (HighMultiplicity.bases T 2 : ℤ) = 0 ∨ (HighMultiplicity.bases T 2 : ℤ) = 1 := by omega
        rcases b0 with b0 | b0 <;> rw [b0] at n2 <;> omega
      exact ⟨c2, dz, by omega⟩
    · exfalso
      rw [c1, c2] at a5; rw [c2] at n1 q; norm_num at q a5 n1
      omega
  have nosh : ∀ v, v = a ∨ v = b → mult T v = 1 := fun v ht => by
    by_contra hne
    have := S.one_le v
    have sv : Shared T v := NoFourfold.shared_iff.2 (by unfold mult at *; omega)
    have : te a b v ≤ d := Finset.single_le_sum (fun v _ => by unfold te; split_ifs <;> norm_num) (Finset.mem_filter.2 ⟨Finset.mem_univ v, sv⟩)
    rw [key.2.1, show te a b v = 1 from ite_eq_left ht] at this
    norm_num at this
  refine ⟨by omega, key.1, h2, nosh a (Or.inl rfl), nosh b (Or.inr rfl), ?_⟩
  by_contra hn
  push Not at hn
  have z : ∀ i j, i + 2 * j = 2 → nt T i j = 0 := fun i j hij => Finset.sum_eq_zero fun v hv => by
    rw [ite_eq_right]; rintro ⟨a1, a2⟩
    have hv := (Finset.mem_filter.1 hv).2
    exact hn v hv (by rw [(HighMultiplicity.zz_eq S.base hv).1, a1, a2, hij])
  have := key.2.2; rw [z 2 0 rfl, z 0 1 rfl] at this; norm_num at this

end Pair

end VirtualContact
