import SixResidual.Reduction
import Cutting.Statement

/-!
# Counting the bases at the three axes (math-model 056, section 1)

`IsRays x`: the vectors are nonzero and on different lines.  `mult x T p`: the listed bases with a ray on the
line of `p`.  Everything here is counting; the lower bound for the remaining bases is an argument `h6`.
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior Cutting

namespace SixResidual

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {e : Fin 3 → E}

/-- Two rays on one line are equal. -/
lemma onLine_unique (hx : IsRays x) {p : E} {v w : V} (hv : OnLine x p v) (hw : OnLine x p w) : v = w := by
  obtain ⟨r, hr⟩ := hv
  obtain ⟨s, hs⟩ := hw
  by_contra h
  have r0 : r ≠ 0 := by rintro rfl; exact hx.ne_zero v (by rw [hr, zero_smul])
  exact hx.not_parallel v w h (s / r) (by rw [hs, hr, smul_smul, div_mul_cancel₀ _ r0])

/-- A base with rays on two axes has its third ray on the third axis. -/
lemma third_axis (hT : Realizes x T) (he : Orthonormal ℝ e) {t : Finset V} (ht : t ∈ T) {i j : Fin 3} (hij : i ≠ j)
    (hi : ∃ v ∈ t, OnLine x (e i) v) (hj : ∃ v ∈ t, OnLine x (e j) v) : ∀ k, ∃ v ∈ t, OnLine x (e k) v := by
  classical
  obtain ⟨h3, h0, ho⟩ := hT t ht
  obtain ⟨v, hv, hv'⟩ := hi
  obtain ⟨w, hw, hw'⟩ := hj
  have av := ax_of_onLine he (h0 v hv) hv'
  have aw := ax_of_onLine he (h0 w hw) hw'
  have hvw : v ≠ w := by rintro rfl; exact av.1 (aw.2 i hij)
  obtain ⟨u, hu⟩ : ∃ u, u ∈ (t.erase v).erase w := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hvw.symm, hw⟩), Finset.card_erase_of_mem hv, h3]; norm_num
  simp only [Finset.mem_erase] at hu
  obtain ⟨huw, huv, hu⟩ := hu
  have o1 := av.zero (w := coords e (x u)) (by rw [← inner_eq_dot he]; exact ho v hv u hu huv.symm)
  have o2 := aw.zero (w := coords e (x u)) (by rw [← inner_eq_dot he]; exact ho w hw u hu huw.symm)
  intro k
  by_cases k1 : k = i
  · subst k1; exact ⟨v, hv, hv'⟩
  by_cases k2 : k = j
  · subst k2; exact ⟨w, hw, hw'⟩
  refine ⟨u, hu, onLine_of_ax he ⟨fun h => coords_ne he (h0 u hu) ?_, fun l hl => ?_⟩⟩
  · ext l
    have : l = i ∨ l = j ∨ l = k := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  · have : l = i ∨ l = j := by omega
    rcases this with rfl | rfl <;> assumption

/-- At most one listed base is the frame. -/
lemma frame_unique (hT : Realizes x T) (hx : IsRays x) (he : Orthonormal ℝ e) {t t' : Finset V} (ht : t ∈ T)
    (ht' : t' ∈ T) (h : ∀ i, ∃ v ∈ t, OnLine x (e i) v) (h' : ∀ i, ∃ v ∈ t', OnLine x (e i) v) : t = t' := by
  classical
  choose f hf hf' using h
  choose g hg hg' using h'
  have inj : Function.Injective f := fun i j hij => by
    by_contra hne
    have a := ax_of_onLine he (hx.ne_zero _) (hf' i)
    have b := ax_of_onLine he (hx.ne_zero _) (hf' j)
    rw [hij] at a
    exact a.1 (b.2 i hne)
  have hfg : f = g := funext fun i => onLine_unique hx (hf' i) (hg' i)
  have im : ∀ {s : Finset V} {f : Fin 3 → V}, s ∈ T → Function.Injective f → (∀ i, f i ∈ s) →
      Finset.univ.image f = s := fun {s f} hs hf hm => by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv; exact hm i
    · rw [Finset.card_image_of_injective _ hf, (hT s hs).1]; simp
  rw [← im ht inj hf, hfg, im ht' (hfg ▸ inj) hg]

open Classical in
/-- **The count behind (1)**, exact: remaining bases plus the multiplicities of the axes. -/
theorem residual_card (hT : Realizes x T) (hx : IsRays x) (he : Orthonormal ℝ e) :
    (residual x T e).card + ∑ i, mult x T (e i) = T.card + if Listed x T e then 2 else 0 := by
  let P : Finset V → Fin 3 → Prop := fun t i => ∃ v ∈ t, OnLine x (e i) v
  have h1 : ∑ i, mult x T (e i) = ∑ t ∈ T, ∑ i, if P t i then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mult, Finset.card_filter]
  have h2 : (residual x T e).card = ∑ t ∈ T, if ∀ i, ¬P t i then 1 else 0 := by
    rw [residual, Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : (∀ v ∈ t, ∀ i, ¬OnLine x (e i) v) ↔ ∀ i, ¬P t i :=
      ⟨fun h i ⟨v, hv, h'⟩ => h v hv i h', fun h v hv i h' => h i ⟨v, hv, h'⟩⟩
    simp only [this]
  have h3 : (∑ t ∈ T, if ∀ i, P t i then 2 else 0) = if Listed x T e then 2 else 0 := by
    split_ifs with h
    · obtain ⟨t, ht, h⟩ := h
      rw [Finset.sum_eq_single_of_mem t ht fun s hs hst => ite_eq_right fun h' =>
        hst (frame_unique hT hx he hs ht h' h)]
      exact ite_eq_left h
    · exact Finset.sum_eq_zero fun t ht => ite_eq_right fun h' => h ⟨t, ht, h'⟩
  rw [h1, h2, ← h3, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have two : ∀ i j, i ≠ j → P t i → P t j → ∀ k, P t k := fun i j h a b => third_axis hT he ht h a b
  have t01 := two 0 1 (by decide)
  have t02 := two 0 2 (by decide)
  have t12 := two 1 2 (by decide)
  simp only [Fin.forall_fin_succ, Fin.sum_univ_three] at *
  by_cases a : P t 0 <;> by_cases b : P t 1 <;> by_cases c : P t 2 <;> simp_all

/-! ### Any orthogonal frame -/

lemma onLine_smul {p : E} {r : ℝ} (hr : r ≠ 0) {v : V} : OnLine x (r • p) v ↔ OnLine x p v := by
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s * r, by rw [hs, smul_smul]⟩
  · rintro ⟨s, hs⟩; exact ⟨s / r, by rw [hs, smul_smul, div_mul_cancel₀ _ hr]⟩

/-- Unit vectors on the three lines. -/
noncomputable def unit (p : Fin 3 → E) (i : Fin 3) : E := (‖p i‖⁻¹ : ℝ) • p i

lemma unit_orthonormal {p : Fin 3 → E} (h0 : ∀ i, p i ≠ 0) (ho : ∀ i j, i ≠ j → ⟪p i, p j⟫_ℝ = 0) :
    Orthonormal ℝ (unit p) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [unit, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 i))]
  · simp [unit, real_inner_smul_left, real_inner_smul_right, ho i j hij]

lemma unit_onLine {p : Fin 3 → E} (h0 : ∀ i, p i ≠ 0) {i : Fin 3} {v : V} : OnLine x (unit p i) v ↔ OnLine x (p i) v :=
  onLine_smul (inv_ne_zero (norm_ne_zero_iff.2 (h0 i)))

lemma unit_mult {p : Fin 3 → E} (h0 : ∀ i, p i ≠ 0) {i : Fin 3} : mult x T (unit p i) = mult x T (p i) := by
  unfold mult; congr 1; ext t; simp only [Finset.mem_filter, unit_onLine h0]

/-- The lower bound `6` for the remaining bases of the list `T`, in every orthonormal frame. -/
def SixLeft (x : V → E) (T : Finset (Finset V)) : Prop :=
  ∀ e : Fin 3 → E, Orthonormal ℝ e → 6 ≤ (residual x T e).card

open Classical in
/-- **Inequality (1)** for three nonzero, pairwise orthogonal vectors, whether or not they belong to the system. -/
theorem inequality_one (hT : Realizes x T) (hx : IsRays x) (h6 : SixLeft x T) {p : Fin 3 → E} (h0 : ∀ i, p i ≠ 0)
    (ho : ∀ i j, i ≠ j → ⟪p i, p j⟫_ℝ = 0) :
    mult x T (p 0) + mult x T (p 1) + mult x T (p 2) + 6 ≤ T.card + if Listed x T p then 2 else 0 := by
  have h1 := residual_card hT hx (unit_orthonormal h0 ho)
  have h2 := h6 _ (unit_orthonormal h0 ho)
  have h3 : Listed x T (unit p) ↔ Listed x T p := by simp only [Listed, unit_onLine h0]
  simp only [unit_mult h0, h3, Fin.sum_univ_three] at h1
  omega

open Classical in
/-- `r(v)` for a ray of the system: the number of listed bases with `v`. -/
noncomputable def times (T : Finset (Finset V)) (v : V) : ℕ := {t ∈ T | v ∈ t}.card

lemma mult_eq (hx : IsRays x) (v : V) : mult x T (x v) = times T v := by
  have : ∀ t : Finset V, (∃ w ∈ t, OnLine x (x v) w) ↔ v ∈ t := fun t =>
    ⟨fun ⟨w, hw, h⟩ => by rwa [onLine_unique hx (p := x v) ⟨1, (one_smul _ _).symm⟩ h],
      fun h => ⟨v, h, 1, (one_smul _ _).symm⟩⟩
  unfold mult times; congr 1; ext t; simp only [Finset.mem_filter, this]

/-- (1) for a listed base: the multiplicities add up to at most `T - 4`. -/
theorem listed_sum (hT : Realizes x T) (hx : IsRays x) (h6 : SixLeft x T) {b : Finset V} (hb : b ∈ T) :
    ∑ v ∈ b, times T v + 4 ≤ T.card := by
  classical
  obtain ⟨h3, h0, ho⟩ := hT b hb
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 h3
  have o := inequality_one hT hx h6 (p := ![x u, x v, x w])
    (fun i => by fin_cases i <;> exact hx.ne_zero _)
    (fun i j hij => by
      have huv := ho u (by simp) v (by simp) uv
      have huw := ho u (by simp) w (by simp) uw
      have hvw := ho v (by simp) w (by simp) vw
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | assumption
        | rwa [real_inner_comm])
  have hl : Listed x T ![x u, x v, x w] := by
    refine ⟨_, hb, fun i => ?_⟩
    fin_cases i
    exacts [⟨u, by simp, 1, (one_smul _ _).symm⟩, ⟨v, by simp, 1, (one_smul _ _).symm⟩, ⟨w, by simp, 1, (one_smul _ _).symm⟩]
  rw [ite_eq_left hl] at o
  simp only [Matrix.cons_val, mult_eq hx] at o
  rw [Finset.sum_insert (by simp [uv, uw]), Finset.sum_insert (by simp [vw]), Finset.sum_singleton]
  omega

/-- **The sum of squares**: `∑ r(v)² ≤ T (T - 4)`, over any finite set of rays. -/
theorem sum_squares (hT : Realizes x T) (hx : IsRays x) (h6 : SixLeft x T) (S : Finset V) :
    ∑ v ∈ S, times T v ^ 2 + 4 * T.card ≤ T.card ^ 2 := by
  classical
  have h1 : ∑ v ∈ S, times T v ^ 2 ≤ ∑ t ∈ T, ∑ v ∈ t, times T v := by
    have : ∀ v, times T v ^ 2 = ∑ t ∈ T, if v ∈ t then times T v else 0 := fun v => by
      rw [← Finset.sum_filter, Finset.sum_const, sq]; simp [times]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset fun v hv => (Finset.mem_filter.1 hv).2
  have h2 : ∑ t ∈ T, (∑ v ∈ t, times T v + 4) ≤ ∑ t ∈ T, T.card := Finset.sum_le_sum fun t ht => listed_sum hT hx h6 ht
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h2
  rw [sq]; linarith

/-- (1) for two orthogonal rays of the system in no common listed base; `n` is their common normal. -/
theorem pair_sum (hT : Realizes x T) (hx : IsRays x) (h6 : SixLeft x T) {v w : V} (hvw : ⟪x v, x w⟫_ℝ = 0)
    (hn : ¬∃ t ∈ T, v ∈ t ∧ w ∈ t) {n : E} (n0 : n ≠ 0) (nv : ⟪n, x v⟫_ℝ = 0) (nw : ⟪n, x w⟫_ℝ = 0) :
    times T v + times T w + mult x T n + 6 ≤ T.card := by
  classical
  have o := inequality_one hT hx h6 (p := ![x v, x w, n])
    (fun i => by fin_cases i; exacts [hx.ne_zero _, hx.ne_zero _, n0])
    (fun i j hij => by
      have nv' : ⟪x v, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact nv
      have nw' : ⟪x w, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact nw
      have hwv : ⟪x w, x v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hvw
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | assumption)
  have hl : ¬Listed x T ![x v, x w, n] := by
    rintro ⟨t, ht, h⟩
    obtain ⟨v', h1, h1'⟩ := h 0
    obtain ⟨w', h2, h2'⟩ := h 1
    have e1 := onLine_unique hx (p := x v) ⟨1, (one_smul _ _).symm⟩ h1'
    have e2 := onLine_unique hx (p := x w) ⟨1, (one_smul _ _).symm⟩ h2'
    exact hn ⟨t, ht, e1 ▸ h1, e2 ▸ h2⟩
  rw [ite_eq_right hl] at o
  simp only [Matrix.cons_val, mult_eq hx] at o
  omega

lemma exists_normal (p q : E) : ∃ n : E, n ≠ 0 ∧ ⟪n, p⟫_ℝ = 0 ∧ ⟪n, q⟫_ℝ = 0 := by
  have : (Submodule.span ℝ {p, q})ᗮ ≠ ⊥ := by
    intro h
    rw [Submodule.orthogonal_eq_bot_iff] at h
    have h1 := finrank_span_le_card (R := ℝ) ({p, q} : Set E)
    rw [h, finrank_top] at h1
    have h2 : ({p, q} : Set E).toFinset.card ≤ 2 := by
      rw [show ({p, q} : Set E).toFinset = {p, q} by ext; simp]; exact Finset.card_le_two
    have h3 : Module.finrank ℝ E = 3 := by simp
    omega
  obtain ⟨n, h1, h2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  rw [Submodule.mem_orthogonal'] at h1
  exact ⟨n, h2, h1 p (Submodule.subset_span (by simp)), h1 q (Submodule.subset_span (by simp))⟩

/-- Two orthogonal rays in no common listed base: `r(v) + r(w) ≤ T - 6`. -/
theorem pair_le (hT : Realizes x T) (hx : IsRays x) (h6 : SixLeft x T) {v w : V} (hvw : ⟪x v, x w⟫_ℝ = 0)
    (hn : ¬∃ t ∈ T, v ∈ t ∧ w ∈ t) : times T v + times T w + 6 ≤ T.card := by
  obtain ⟨n, n0, nv, nw⟩ := exists_normal (x v) (x w)
  have := pair_sum hT hx h6 hvw hn n0 nv nw
  omega

end SixResidual
