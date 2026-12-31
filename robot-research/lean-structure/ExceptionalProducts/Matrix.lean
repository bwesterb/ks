import ExceptionalProducts.CK31
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Analysis.InnerProductSpace.Orientation
/-!
# Section 1: the integer matrix; certificates; a common denominator

The matrix `M` and the uniform right side `c` depend only on the zeros of the coordinates, the right angles, the place `h v w` of the largest
product at each right angle, and the coordinate `ν v ≠ 0` of each ray whose logarithm is put to 0.
Each right angle gives rows for `(v, w)` and for `(w, v)`.
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

/-- `h v w` is a position with the largest of the products of `v` and `w`. -/
def IsTop (x : V → E) (h : V → V → Fin 3) : Prop :=
  ∀ v w, ⟪x v, x w⟫_ℝ = 0 → ∀ i, absProd b (x v) (x w) i ≤ absProd b (x v) (x w) (h v w)

theorem exists_top (x : V → E) : ∃ h, IsTop b x h := by
  have : ∀ v w, ∃ k, ∀ i, absProd b (x v) (x w) i ≤ absProd b (x v) (x w) k := fun v w => Finite.exists_max _
  choose h hh using this
  exact ⟨h, fun v w _ i => hh v w i⟩

/-- A row: two orthogonal rays and a position with nonzero product, not the largest. -/
abbrev Row (x : V → E) (h : V → V → Fin 3) : Type :=
  {r : V × V × Fin 3 // ⟪x r.1, x r.2.1⟫_ℝ = 0 ∧ co b (x r.1) r.2.2 * co b (x r.2.1) r.2.2 ≠ 0 ∧ r.2.2 ≠ h r.1 r.2.1}

/-- A column: a nonzero coordinate that is not the normalised one. -/
abbrev Col (x : V → E) (ν : V → Fin 3) : Type := {c : V × Fin 3 // co b (x c.1) c.2 ≠ 0 ∧ c.2 ≠ ν c.1}

noncomputable instance [Fintype V] (h : V → V → Fin 3) : Fintype (Row b x h) := by classical exact Subtype.fintype _
noncomputable instance [Fintype V] (ν : V → Fin 3) : Fintype (Col b x ν) := by classical exact Subtype.fintype _
noncomputable instance (h : V → V → Fin 3) : DecidableEq (Row b x h) := Classical.decEq _
noncomputable instance (ν : V → Fin 3) : DecidableEq (Col b x ν) := Classical.decEq _

open Classical in
/-- 1 at the column `(v, i)`; the zero vector if that is no column. -/
noncomputable def unit (ν : V → Fin 3) (v : V) (i : Fin 3) (c : Col b x ν) : ℤ := if c.1 = (v, i) then 1 else 0

/-- **The matrix of the equations (3)**. -/
noncomputable def mat (x : V → E) (h : V → V → Fin 3) (ν : V → Fin 3) : Matrix (Row b x h) (Col b x ν) ℤ := fun r c =>
  unit b ν r.1.1 r.1.2.2 c - unit b ν r.1.1 (h r.1.1 r.1.2.1) c + unit b ν r.1.2.1 r.1.2.2 c - unit b ν r.1.2.1 (h r.1.1 r.1.2.1) c

open Classical in
/-- The right side of the uniform split: `-1` if all three products are nonzero, else `0`. -/
noncomputable def uni (x : V → E) (h : V → V → Fin 3) (r : Row b x h) : ℤ := if Interior b (x r.1.1) ∧ Interior b (x r.1.2.1) then -1 else 0

/-- The ratio of a row: this product divided by the largest. -/
noncomputable def ratio (x : V → E) (h : V → V → Fin 3) (r : Row b x h) : ℝ :=
  absProd b (x r.1.1) (x r.1.2.1) r.1.2.2 / absProd b (x r.1.1) (x r.1.2.1) (h r.1.1 r.1.2.1)

section
variable [Fintype V] {h : V → V → Fin 3} {ν : V → Fin 3} {F : Type*} [Field F]

open Classical in
/-- A vector of unknowns with the zeros put in. -/
noncomputable def ext (L : Col b x ν → F) (v : V) (i : Fin 3) : F := if q : co b (x v) i ≠ 0 ∧ i ≠ ν v then L ⟨(v, i), q⟩ else 0

theorem sum_unit (L : Col b x ν → F) (v : V) (i : Fin 3) : ∑ c, ((unit b ν v i c : ℤ) : F) * L c = ext b L v i := by
  classical
  unfold ext unit
  split_ifs with q
  · rw [Finset.sum_eq_single (⟨(v, i), q⟩ : Col b x ν)]
    · simp
    · intro c _ ne
      rw [ite_eq_right]
      · simp
      · exact fun e => ne (Subtype.ext e)
    · simp
  · refine Finset.sum_eq_zero fun c _ => ?_
    rw [ite_eq_right]
    · simp
    · intro e; apply q; have := c.2; rw [e] at this; exact this

theorem mat_mulVec (L : Col b x ν → F) (r : Row b x h) : ((mat b x h ν).map (Int.cast : ℤ → F)).mulVec L r =
    ext b L r.1.1 r.1.2.2 - ext b L r.1.1 (h r.1.1 r.1.2.1) + ext b L r.1.2.1 r.1.2.2 - ext b L r.1.2.1 (h r.1.1 r.1.2.1) := by
  rw [← sum_unit b L, ← sum_unit b L, ← sum_unit b L, ← sum_unit b L, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.map_apply, mat]; push_cast; ring

omit [Fintype V] in
theorem top_nonzero (ht : IsTop b x h) {v w : V} (o : ⟪x v, x w⟫_ℝ = 0) {i : Fin 3} (hi : co b (x v) i * co b (x w) i ≠ 0) :
    co b (x v) (h v w) * co b (x w) (h v w) ≠ 0 := by
  have := ht v w o i
  rw [absProd_co, absProd_co] at this
  exact abs_pos.1 (lt_of_lt_of_le (abs_pos.2 hi) this)

omit [Fintype V] in
theorem ext_top (L : Col b x ν → F) (v : V) : ext b L v (ν v) = 0 := by
  classical
  unfold ext; rw [dite_eq_right]; exact fun q => q.2 rfl

/-- The rows say: the sums `ext v i + ext w i` are equal, except for right sides. -/
theorem row_eq {L : Col b x ν → F} {c : Row b x h → F} (hL : ((mat b x h ν).map (Int.cast : ℤ → F)).mulVec L = c)
    {v w : V} (o : ⟪x v, x w⟫_ℝ = 0) {i : Fin 3} (hi : co b (x v) i * co b (x w) i ≠ 0) (ne : i ≠ h v w) :
    ext b L v i + ext b L w i = ext b L v (h v w) + ext b L w (h v w) + c ⟨(v, w, i), o, hi, ne⟩ := by
  rw [← hL, mat_mulVec]; ring

/-- **Full column rank**, for a stiff system, in every frame; whatever position `h v w` is compared with. -/
theorem full_rank (S : Stiff x) (hν : ∀ v, co b (x v) (ν v) ≠ 0) {L : Col b x ν → ℝ}
    (hL : ((mat b x h ν).map (Int.cast : ℤ → ℝ)).mulVec L = 0) : L = 0 := by
  classical
  have hh : Homog b x (ext b L) := by
    intro v w o i j hi hj
    have key : ∀ i, co b (x v) i * co b (x w) i ≠ 0 → ext b L v i + ext b L w i = ext b L v (h v w) + ext b L w (h v w) := by
      intro i hi
      by_cases e : i = h v w
      · rw [e]
      · rw [row_eq b hL o hi e, Pi.zero_apply, add_zero]
    rw [key i hi, key j hj]
  funext c
  have := homog_zero b S hh (fun v => ⟨ν v, hν v, ext_top b L v⟩) c.1.1 c.1.2 c.2.1
  unfold ext at this; rw [dite_eq_left c.2] at this; exact this

theorem full_rank_rat (S : Stiff x) (hν : ∀ v, co b (x v) (ν v) ≠ 0) {L : Col b x ν → ℚ}
    (hL : ((mat b x h ν).map (Int.cast : ℤ → ℚ)).mulVec L = 0) : L = 0 := by
  have := full_rank b S hν (L := fun c => (L c : ℝ)) (by
    funext r
    have := congrFun hL r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at this ⊢
    exact_mod_cast this)
  funext c
  have : (L c : ℝ) = 0 := congrFun this c
  show L c = 0
  exact_mod_cast this

theorem rank_mat (S : Stiff x) (hν : ∀ v, co b (x v) (ν v) ≠ 0) :
    ((mat b x h ν).map (Int.cast : ℤ → ℚ)).rank = Fintype.card (Col b x ν) := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj, Module.finrank_fintype_fun_eq_card]
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro L hL; exact full_rank_rat b S hν hL

omit [Fintype V] in
theorem count3 (v : V) (m : Fin 3) (n : co b (x v) m ≠ 0) [DecidablePred fun i => co b (x v) i ≠ 0 ∧ i ≠ m] [Decidable (Interior b (x v))]
    [Decidable (∃ i j k, D i j k ∧ co b (x v) i = 0 ∧ co b (x v) j ≠ 0 ∧ co b (x v) k ≠ 0)] :
    (Finset.univ.filter fun i => co b (x v) i ≠ 0 ∧ i ≠ m).card =
      2 * (if Interior b (x v) then 1 else 0) + if ∃ i j k, D i j k ∧ co b (x v) i = 0 ∧ co b (x v) j ≠ 0 ∧ co b (x v) k ≠ 0 then 1 else 0 := by
  classical
  have t : ∀ g : Fin 3 → Prop, [DecidablePred g] → (Finset.univ.filter g).card = (if g 0 then 1 else 0) + (if g 1 then 1 else 0) + (if g 2 then 1 else 0) := by
    intro g _; rw [Finset.card_filter, Fin.sum_univ_three]
  rw [t]
  have t0 : Interior b (x v) ↔ co b (x v) 0 ≠ 0 ∧ co b (x v) 1 ≠ 0 ∧ co b (x v) 2 ≠ 0 :=
    ⟨fun q => ⟨q 0, q 1, q 2⟩, fun q i => by fin_cases i; exacts [q.1, q.2.1, q.2.2]⟩
  simp only [t0]
  unfold D
  by_cases a : co b (x v) 0 = 0 <;> by_cases c : co b (x v) 1 = 0 <;> by_cases d : co b (x v) 2 = 0 <;> fin_cases m <;>
    simp_all [Fin.exists_fin_succ]

/-- **Number of columns**: `d = 2m + p`, `m` interior rays, `p` rays with exactly one coordinate 0. -/
theorem card_col (hν : ∀ v, co b (x v) (ν v) ≠ 0) : Fintype.card (Col b x ν) =
    2 * Nat.card {v // Interior b (x v)} + Nat.card {v // ∃ i j k, D i j k ∧ co b (x v) i = 0 ∧ co b (x v) j ≠ 0 ∧ co b (x v) k ≠ 0} := by
  classical
  let e : Col b x ν ≃ Σ v, {i // co b (x v) i ≠ 0 ∧ i ≠ ν v} :=
    ⟨fun c => ⟨c.1.1, c.1.2, c.2⟩, fun s => ⟨(s.1, s.2.1), s.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype,
    Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.card_subtype]
  exact count3 b v _ (hν v)

end

/-! ### Certificates -/

/-- Fredholm alternative with a small certificate. -/
theorem fredholm {R C : Type} [Fintype R] [Fintype C] (M : Matrix R C ℤ) (c : R → ℤ)
    (no : ¬∃ L : C → ℚ, (M.map (Int.cast : ℤ → ℚ)).mulVec L = fun r => (c r : ℚ)) :
    ∃ w : R → ℤ, Matrix.vecMul w M = 0 ∧ ∑ r, w r * c r ≠ 0 ∧ {r | w r ≠ 0}.ncard ≤ Fintype.card C + 1 := by
  classical
  -- the rows with the right side as last entry
  let A : R → (C → ℚ) × ℚ := fun r => (fun j => (M r j : ℚ), (c r : ℚ))
  have mem : ((0, 1) : (C → ℚ) × ℚ) ∈ Submodule.span ℚ (Set.range A) := by
    by_contra n
    obtain ⟨f, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
    have h2 : ∀ r, f (A r) = 0 := fun r => by
      have : f (A r) ∈ (Submodule.span ℚ (Set.range A)).map f := ⟨_, Submodule.subset_span ⟨r, rfl⟩, rfl⟩
      rwa [h2, Submodule.mem_bot] at this
    apply no
    refine ⟨fun j => -f (Pi.single j 1, 0) / f (0, 1), ?_⟩
    funext r
    have e : A r = ∑ j, (M r j : ℚ) • ((Pi.single j 1, 0) : (C → ℚ) × ℚ) + (c r : ℚ) • (0, 1) := by
      refine Prod.ext ?_ ?_
      · funext j
        simp [A, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [A, Prod.snd_sum]
    have := h2 r
    rw [e, map_add, map_sum, map_smul] at this
    simp only [map_smul, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    have q : ∑ j, (M r j : ℚ) * (-f (Pi.single j 1, 0) / f (0, 1)) = -(∑ j, (M r j : ℚ) * f (Pi.single j 1, 0)) / f (0, 1) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [q, div_eq_iff h1]; linarith
  -- a linearly independent subfamily
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' ℚ A
  have : Fintype κ := Fintype.ofInjective a ha
  have ck : Fintype.card κ ≤ Fintype.card C + 1 := by
    have := hi.fintype_card_le_finrank
    rwa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at this
  rw [← hs] at mem
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 mem
  obtain ⟨N, z, hN, hz⟩ := clear_den u
  let w : R → ℤ := fun r => ∑ k, if a k = r then z k else 0
  have sw : ∀ g : R → ℚ, ∑ r, (w r : ℚ) * g r = N * ∑ k, u k * g (a k) := by
    intro g
    simp only [w]; push_cast
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (a k)]
    · rw [ite_eq_left rfl, hz]; ring
    · intro r _ ne; rw [ite_eq_right (Ne.symm ne)]; simp
    · simp
  refine ⟨w, ?_, ?_, ?_⟩
  · funext j
    have h1 := sw fun r => M r j
    have h2 : ∑ k, u k * (M (a k) j : ℚ) = 0 := by
      have := congrFun (congrArg Prod.fst hu) j
      simpa [A, Prod.fst_sum, Finset.sum_apply] using this
    rw [h2, mul_zero] at h1
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    exact_mod_cast h1
  · have h1 := sw fun r => c r
    have h2 : ∑ k, u k * (c (a k) : ℚ) = 1 := by
      have := congrArg Prod.snd hu
      simpa [A, Prod.snd_sum] using this
    rw [h2, mul_one] at h1
    intro e
    apply hN
    have : ((∑ r, w r * c r : ℤ) : ℚ) = N := by push_cast; exact h1
    rw [e] at this; exact_mod_cast this.symm
  · have : {r | w r ≠ 0} ⊆ Set.range a := by
      intro r hr
      by_contra n
      apply hr
      exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => n ⟨k, e⟩
    calc _ ≤ (Set.range a).ncard := Set.ncard_le_ncard this (Set.toFinite _)
      _ = Fintype.card κ := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_range, Finset.card_image_of_injective _ ha, Finset.card_univ]
      _ ≤ _ := ck

variable [Fintype V] {h : V → V → Fin 3} {ν : V → Fin 3}

/-- If the uniform system `M L = c` has a rational solution, there is an image with all ratios powers of 2; impossible with at most 31 rays and an
exceptional value. -/
theorem uniform_inconsistent (hx : IsKS x) (h31 : Fintype.card V ≤ 31) (he : (Exc b x).Nonempty) (ht : IsTop b x h) :
    ¬∃ L : Col b x ν → ℚ, ((mat b x h ν).map (Int.cast : ℤ → ℚ)).mulVec L = fun r => (uni b x h r : ℚ) := by
  classical
  rintro ⟨L, hL⟩
  have sol : LogSol b x (ext b L) (fun _ : Unit => (-1 : ℚ)) := by
    constructor
    · intro v w o i j k d pk pi
      have pj : co b (x v) j * co b (x w) j ≠ 0 := by
        intro pj; have := orth_D b d o; rw [pj, pk] at this; exact pi (by linarith)
      have ni : ¬(Interior b (x v) ∧ Interior b (x w)) := fun q => mul_ne_zero (q.1 k) (q.2 k) pk
      have key : ∀ i, co b (x v) i * co b (x w) i ≠ 0 → ext b L v i + ext b L w i = ext b L v (h v w) + ext b L w (h v w) := by
        intro i hi
        by_cases e : i = h v w
        · rw [e]
        · rw [row_eq b hL o hi e]; unfold uni; rw [ite_eq_right ni]; simp
      rw [key i pi, key j pj]
    · intro v w o hv hw i j k d e
      have hk : h v w = k := by
        have pos : ∀ i, 0 < absProd b (x v) (x w) i := fun i => abs_pos.2 (mul_ne_zero (hv i) (hw i))
        have := pos i; have := pos j
        rcases d.cov (h v w) with q | q | q
        · exfalso; have := ht v w o k; rw [q] at this; linarith
        · exfalso; have := ht v w o k; rw [q] at this; linarith
        · exact q
      refine ⟨(), ?_⟩
      subst hk
      rw [row_eq b hL o (mul_ne_zero (hv i) (hw i)) d.2.1]
      unfold uni; rw [ite_eq_left ⟨hv, hw⟩]; simp
  obtain ⟨y, y0, yo, ys, yp⟩ := sol.image b LinearMap.id (fun _ => rfl) hx.ne_zero
  exact no_uniform b hx h31 he y0 yo ys fun v i hi => ⟨_, yp v i hi⟩

/-- **The certificate** (section 2), at most 31 rays, any frame with an exceptional value (by `relation_30` every frame, for at most 30 rays): integers `w`, one for each row, with `wᵀ M = 0`, `wᵀ c ≠ 0`, nonzero on at most
`d + 1` rows.  `M` and `c` do not depend on the lengths of the products, only on their order. -/
theorem certificate (hx : IsKS x) (h31 : Fintype.card V ≤ 31) (he : (Exc b x).Nonempty) (ht : IsTop b x h) :
    ∃ w : Row b x h → ℤ, Matrix.vecMul w (mat b x h ν) = 0 ∧ ∑ r, w r * uni b x h r ≠ 0 ∧ {r | w r ≠ 0}.ncard ≤ Fintype.card (Col b x ν) + 1 :=
  fredholm _ _ (uniform_inconsistent b hx h31 he ht)

omit [Fintype V] in
theorem ratio_pos (ht : IsTop b x h) (r : Row b x h) : 0 < ratio b x h r :=
  div_pos (abs_pos.2 r.2.2.1) (abs_pos.2 (top_nonzero b ht r.2.1 r.2.2.1))

omit [Fintype V] in
theorem log_ratio (ht : IsTop b x h) (r : Row b x h) : Real.logb 2 (ratio b x h r) =
    lg b x r.1.1 r.1.2.2 + lg b x r.1.2.1 r.1.2.2 - (lg b x r.1.1 (h r.1.1 r.1.2.1) + lg b x r.1.2.1 (h r.1.1 r.1.2.1)) := by
  have p1 : co b (x r.1.1) r.1.2.2 * co b (x r.1.2.1) r.1.2.2 ≠ 0 := r.2.2.1
  have p2 := top_nonzero b ht r.2.1 p1
  rw [ratio, Real.logb_div (show absProd b _ _ _ ≠ 0 from abs_ne_zero.2 p1) (show absProd b _ _ _ ≠ 0 from abs_ne_zero.2 p2), lg_add b p1, lg_add b p2]

/-- The logarithms of a system, normalised, solve `M L = log₂ (ratios)`. -/
theorem mat_log (ht : IsTop b x h) : ((mat b x h ν).map (Int.cast : ℤ → ℝ)).mulVec (fun c : Col b x ν => lg b x c.1.1 c.1.2 - lg b x c.1.1 (ν c.1.1)) =
    fun r => Real.logb 2 (ratio b x h r) := by
  classical
  funext r
  rw [mat_mulVec, log_ratio b ht]
  have p1 : co b (x r.1.1) r.1.2.2 * co b (x r.1.2.1) r.1.2.2 ≠ 0 := r.2.2.1
  have p2 := top_nonzero b ht r.2.1 p1
  have ex : ∀ v i, co b (x v) i ≠ 0 → ext b (ν := ν) (fun c : Col b x ν => lg b x c.1.1 c.1.2 - lg b x c.1.1 (ν c.1.1)) v i = lg b x v i - lg b x v (ν v) := by
    intro v i hi
    unfold ext
    split_ifs with q
    · rfl
    · have : i = ν v := by by_contra n; exact q ⟨hi, n⟩
      rw [this, sub_self]
  rw [ex _ _ (left_ne_zero_of_mul p1), ex _ _ (right_ne_zero_of_mul p1), ex _ _ (left_ne_zero_of_mul p2), ex _ _ (right_ne_zero_of_mul p2)]; ring

/-- **What a certificate says**: `∏ ratio^w = 1` in the actual system, although the same product with every split replaced by 1/2 is
`2^(wᵀc) ≠ 1`.  Grouping equal splits gives (1). -/
theorem certificate_relation (ht : IsTop b x h) {w : Row b x h → ℤ} (hw : Matrix.vecMul w (mat b x h ν) = 0) :
    ∏ r, ratio b x h r ^ w r = 1 := by
  have e : ∑ r, (w r : ℝ) * Real.logb 2 (ratio b x h r) = 0 := by
    have := mat_log b (ν := ν) ht
    have k : ∀ r, Real.logb 2 (ratio b x h r) = _ := fun r => (congrFun this r).symm
    have : (fun r => (w r : ℝ)) ⬝ᵥ (fun r => Real.logb 2 (ratio b x h r)) = 0 := by
      rw [← this, Matrix.dotProduct_mulVec]
      have : Matrix.vecMul (fun r => (w r : ℝ)) ((mat b x h ν).map (Int.cast : ℤ → ℝ)) = 0 := by
        funext c
        have := congrFun hw c
        simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at this ⊢
        exact_mod_cast this
      rw [this, zero_dotProduct]
    exact this
  have pos : ∀ r ∈ (Finset.univ : Finset (Row b x h)), 0 < ratio b x h r ^ w r := fun r _ => zpow_pos (ratio_pos b ht r) _
  apply Real.logb_injOn_pos (b := 2) (by norm_num) (Finset.prod_pos pos) (one_pos : (0 : ℝ) < 1)
  rw [Real.logb_one, Real.logb_prod _ _ fun r hr => (pos r hr).ne', ← e]
  exact Finset.sum_congr rfl fun r _ => logb_zpow' (ratio_pos b ht r) _

/-! ### A common denominator `Δ ≤ 2^d` -/

/-- Hadamard's inequality for rows of Euclidean length at most 2. -/
theorem hadamard {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : ∀ i, ∑ j, B i j ^ 2 ≤ 4) : |B.det| ≤ 2 ^ n := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨finrank_euclideanSpace_fin⟩
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (B i)
  have h1 := e.toBasis.orientation.abs_volumeForm_apply_le v
  rw [Orientation.volumeForm_robust _ e rfl, Module.Basis.det_apply] at h1
  have h2 : e.toBasis.toMatrix v = B.transpose := by
    ext i j; simp [Module.Basis.toMatrix_apply, e, v]
  rw [h2, Matrix.det_transpose] at h1
  refine h1.trans ?_
  calc ∏ i, ‖v i‖ ≤ ∏ _i : Fin n, (2 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
        rw [EuclideanSpace.norm_eq]
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        apply Real.sqrt_le_sqrt
        simpa [v] using hB i
    _ = 2 ^ n := by simp

/-- Each row has at most four entries `±1`. -/
theorem row_norm (h0 : ∀ v, x v ≠ 0) (r : Row b x h) : ∑ c, ((mat b x h ν r c : ℤ) : ℝ) ^ 2 ≤ 4 := by
  classical
  obtain ⟨⟨v, w, i⟩, o, p, ne⟩ := r
  have vw : v ≠ w := ne_of_orth h0 o
  have sq : ∀ c : Col b x ν, ((mat b x h ν ⟨(v, w, i), o, p, ne⟩ c : ℤ) : ℝ) ^ 2 = ((unit b ν v i c : ℤ) : ℝ) * 1 + ((unit b ν v (h v w) c : ℤ) : ℝ) * 1 +
      ((unit b ν w i c : ℤ) : ℝ) * 1 + ((unit b ν w (h v w) c : ℤ) : ℝ) * 1 := by
    intro c
    simp only [mat, unit]
    have ne : i ≠ h v w := ne
    by_cases e1 : c.1 = (v, i)
    · simp [e1, ne, vw]
    by_cases e2 : c.1 = (v, h v w)
    · simp [e2, ne.symm, vw]
    by_cases e3 : c.1 = (w, i)
    · simp [e3, ne, vw.symm]
    by_cases e4 : c.1 = (w, h v w)
    · simp [e4, ne.symm, vw.symm]
    · simp [e1, e2, e3, e4]
  rw [Finset.sum_congr rfl fun c _ => sq c, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_unit, sum_unit, sum_unit, sum_unit]
  have le : ∀ v i, ext b (ν := ν) (x := x) (fun _ => (1 : ℝ)) v i ≤ 1 := by intro v i; unfold ext; split_ifs <;> norm_num
  linarith [le v i, le v (h v w), le w i, le w (h v w)]

/-- A nonsingular square part of an integer matrix with full column rank. -/
theorem exists_minor {R C : Type} [Fintype R] [Fintype C] [DecidableEq C] (M : Matrix R C ℤ)
    (hM : ∀ L : C → ℚ, (M.map (Int.cast : ℤ → ℚ)).mulVec L = 0 → L = 0) : ∃ e : C → R, (M.submatrix e id).det ≠ 0 := by
  classical
  let A : R → C → ℚ := fun r j => M r j
  have span : Submodule.span ℚ (Set.range A) = ⊤ := by
    by_contra n
    obtain ⟨u, hu⟩ : ∃ u, u ∉ Submodule.span ℚ (Set.range A) := by
      by_contra k; push Not at k; exact n (Submodule.eq_top_iff'.2 k)
    obtain ⟨f, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
    have h2 : ∀ r, f (A r) = 0 := fun r => by
      have : f (A r) ∈ (Submodule.span ℚ (Set.range A)).map f := ⟨_, Submodule.subset_span ⟨r, rfl⟩, rfl⟩
      rwa [h2, Submodule.mem_bot] at this
    have fe : ∀ u : C → ℚ, f u = ∑ j, u j * f (Pi.single j 1) := by
      intro u
      conv_lhs => rw [← Finset.univ_sum_single u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_eq_mul, ← map_smul]; congr 1
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have := hM (fun j => f (Pi.single j 1)) (by funext r; have := h2 r; rw [fe] at this; exact this)
    apply h1; rw [fe]; exact Finset.sum_eq_zero fun j _ => by rw [congrFun this j]; simp
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' ℚ A
  rw [span] at hs
  let B := Module.Basis.mk hi hs.ge
  have : Fintype κ := Fintype.ofInjective a ha
  have ck : Fintype.card κ = Fintype.card C := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let e := Fintype.equivOfCardEq ck.symm
  refine ⟨a ∘ e, fun h => ?_⟩
  have li : LinearIndependent ℚ (fun j => A (a (e j))) := hi.comp e e.injective
  have : IsUnit (Matrix.of fun j k => (M (a (e j)) k : ℚ)) := Matrix.linearIndependent_rows_iff_isUnit.1 li
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at this
  apply this
  have k : (Matrix.of fun j k => (M (a (e j)) k : ℚ)) = (M.submatrix (a ∘ e) id).map (Int.castRingHom ℚ) := rfl
  rw [k, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h]; simp

/-- **Common denominator** in (2): one number `Δ`, `1 ≤ Δ ≤ 2^d`, such that `|pᵢ/pⱼ|^Δ` is a product of *integer* powers of the ratios of
the rows, for all rays and all nonzero coordinates. -/
theorem common_denominator (S : Stiff x) (ht : IsTop b x h) (hν : ∀ v, co b (x v) (ν v) ≠ 0) :
    ∃ Δ : ℕ, 0 < Δ ∧ Δ ≤ 2 ^ Fintype.card (Col b x ν) ∧ ∀ v i j, co b (x v) i ≠ 0 → co b (x v) j ≠ 0 →
      ∃ w : Row b x h → ℤ, |co b (x v) i / co b (x v) j| ^ Δ = ∏ r, ratio b x h r ^ w r := by
  classical
  obtain ⟨e, he⟩ := exists_minor (mat b x h ν) fun L hL => full_rank_rat b S hν hL
  set B := (mat b x h ν).submatrix e id with hB
  obtain ⟨D, hD⟩ : ∃ D, B.det = D := ⟨_, rfl⟩
  let L : Col b x ν → ℝ := fun c => lg b x c.1.1 c.1.2 - lg b x c.1.1 (ν c.1.1)
  have bL : (B.map (Int.cast : ℤ → ℝ)).mulVec L = fun c => Real.logb 2 (ratio b x h (e c)) := by
    funext c; exact congrFun (mat_log b (ν := ν) ht) (e c)
  have cramer : ∀ c, (D : ℝ) * L c = ∑ c', (B.adjugate c c' : ℝ) * Real.logb 2 (ratio b x h (e c')) := by
    intro c
    have k : (B.adjugate.map (Int.cast : ℤ → ℝ)) * (B.map (Int.cast : ℤ → ℝ)) = (D : ℝ) • (1 : Matrix _ _ ℝ) := by
      have := congrArg (fun M : Matrix (Col b x ν) (Col b x ν) ℤ => (Int.castRingHom ℝ).mapMatrix M) (Matrix.adjugate_mul B)
      simp only [map_mul, hD] at this
      refine this.trans ?_
      ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    have := congrFun (congrArg (Matrix.mulVec (B.adjugate.map (Int.cast : ℤ → ℝ))) bL) c
    rw [Matrix.mulVec_mulVec, k, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    exact this
  have bound : D.natAbs ≤ 2 ^ Fintype.card (Col b x ν) := by
    let f := Fintype.equivFin (Col b x ν)
    have := hadamard ((B.map (Int.cast : ℤ → ℝ)).submatrix f.symm f.symm) fun i => by
      refine le_trans (le_of_eq ?_) (row_norm b (ν := ν) S.ne_zero (e (f.symm i)))
      exact Equiv.sum_comp f.symm fun c => ((mat b x h ν (e (f.symm i)) c : ℤ) : ℝ) ^ 2
    rw [Matrix.det_submatrix_equiv_self] at this
    have k : (B.map (Int.cast : ℤ → ℝ)).det = (D : ℝ) := by rw [← hD]; exact ((Int.castRingHom ℝ).map_det B).symm
    rw [k, ← Int.cast_abs, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  refine ⟨D.natAbs, Int.natAbs_pos.2 (hD ▸ he), bound, fun v i j hi hj => ?_⟩
  -- one logarithm
  have one : ∀ i, co b (x v) i ≠ 0 → ∃ w : Row b x h → ℤ, (D : ℝ) * (lg b x v i - lg b x v (ν v)) = ∑ r, (w r : ℝ) * Real.logb 2 (ratio b x h r) := by
    intro i hi
    by_cases q : i = ν v
    · exact ⟨0, by rw [q]; simp⟩
    · refine ⟨fun r => ∑ c', if e c' = r then B.adjugate ⟨(v, i), hi, q⟩ c' else 0, (cramer ⟨(v, i), hi, q⟩).trans ?_⟩
      push_cast
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_eq_single (e c')]
      · rw [ite_eq_left rfl]
      · intro r _ ne; rw [ite_eq_right (Ne.symm ne)]; simp
      · simp
  obtain ⟨w1, h1⟩ := one i hi; obtain ⟨w2, h2⟩ := one j hj
  have key : (D : ℝ) * Real.logb 2 |co b (x v) i / co b (x v) j| = ∑ r, ((w1 r - w2 r : ℤ) : ℝ) * Real.logb 2 (ratio b x h r) := by
    rw [abs_div, Real.logb_div (abs_ne_zero.2 hi) (abs_ne_zero.2 hj)]
    push_cast; simp only [sub_mul, Finset.sum_sub_distrib]; rw [← h1, ← h2]; unfold lg; ring
  have out : ∀ (D : ℕ) (w : Row b x h → ℤ), (D : ℝ) * Real.logb 2 |co b (x v) i / co b (x v) j| = ∑ r, (w r : ℝ) * Real.logb 2 (ratio b x h r) →
      |co b (x v) i / co b (x v) j| ^ D = ∏ r, ratio b x h r ^ w r := by
    intro D w e
    have p0 : 0 < |co b (x v) i / co b (x v) j| := abs_pos.2 (div_ne_zero hi hj)
    have pos : ∀ r ∈ (Finset.univ : Finset (Row b x h)), 0 < ratio b x h r ^ w r := fun r _ => zpow_pos (ratio_pos b ht r) _
    apply Real.logb_injOn_pos (b := 2) (by norm_num) (pow_pos p0 D) (Finset.prod_pos pos)
    rw [Real.logb_pow, e, Real.logb_prod _ _ fun r hr => (pos r hr).ne']
    exact Finset.sum_congr rfl fun r _ => (logb_zpow' (ratio_pos b ht r) _).symm
  rcases Int.natAbs_eq D with q | q
  · refine ⟨fun r => w1 r - w2 r, out _ _ ?_⟩
    have : ((D.natAbs : ℕ) : ℝ) = ((D.natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
    rw [← key, this, ← q]
  · refine ⟨fun r => -(w1 r - w2 r), out _ _ ?_⟩
    have : ((D.natAbs : ℕ) : ℝ) = -(D : ℝ) := by
      have : ((D.natAbs : ℕ) : ℝ) = ((D.natAbs : ℤ) : ℝ) := (Int.cast_natCast _).symm
      rw [this, show (D.natAbs : ℤ) = -D by omega]; push_cast; rfl
    rw [this, neg_mul, key, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by push_cast; ring

end ExceptionalProducts
