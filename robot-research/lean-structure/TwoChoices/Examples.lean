import TwoChoices.General
import Cutting.Examples

/-!
# Controls

* `oddWalk_sharp`: for every odd `k ≥ 3` the odd walk estimate is attained.
* `even_fails`: for a closed walk of length 4 it is false.
* `ck_frame`: the hypotheses can be met: the 31 rays of Conway and Kochen.
* `ck_forced`: a ray of that system forced to 0 by a proper part of the bases.
* `colourable_fails`: two bases with a colouring, and a direction with `M = 0`: both theorems fail without
  "no colouring".
-/

open scoped InnerProductSpace
open Real TriangleRules Interval Exchange Exchange.Examples

namespace TwoChoices.Examples

/-- A vector of ℝ³ from its coordinates. -/
noncomputable def mk (a b c : ℝ) : E := !₂[a, b, c]

theorem inner_mk (a b c a' b' c' : ℝ) : ⟪mk a b c, mk a' b' c'⟫_ℝ = a * a' + b * b' + c * c' := by
  simp [mk, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem norm_mk (a b c : ℝ) : ‖mk a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mk]; ring

theorem mk_ne {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 ≠ 0) : mk a b c ≠ 0 := by
  intro h'; apply h; rw [← norm_mk, h']; simp

/-- **The odd walk estimate is sharp** for every odd `k ≥ 3`: `k` rays on a cone round the third axis. -/
theorem oddWalk_sharp {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) :
    ∃ (p : E) (v : ℕ → E), p ≠ 0 ∧ (∀ i, v i ≠ 0) ∧ v k = v 0 ∧ (∀ i, ⟪v i, v (i + 1)⟫_ℝ = 0) ∧
      ∑ i ∈ Finset.range k, (1 - csq p (v i) - csq p (v (i + 1))) = oddLoss k := by
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  set c := cos (π / k) with hc
  have hc0 : 0 < c := by
    apply cos_pos_of_mem_Ioo
    constructor
    · have : 0 < π / k := by positivity
      linarith [pi_pos]
    · rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [pi_pos]
  set φ : ℝ := π - π / k with hφ
  have hs : √c ^ 2 = c := sq_sqrt hc0.le
  let v : ℕ → E := fun i => mk (cos (i * φ)) (sin (i * φ)) (√c)
  have hn : ∀ i, ‖v i‖ ^ 2 = 1 + c := fun i => by
    simp only [v]; rw [norm_mk, hs, cos_sq_add_sin_sq]
  have hX : ∀ i, csq (mk 0 0 1) (v i) = c / (1 + c) := by
    intro i; unfold csq
    rw [hn, norm_mk]; simp only [v]; rw [inner_mk]; simp [hs]
  refine ⟨mk 0 0 1, v, mk_ne (by norm_num), fun i h => ?_, ?_, fun i => ?_, ?_⟩
  · have := hn i; rw [h] at this; simp at this; linarith
  · obtain ⟨n, rfl⟩ := hk
    have e : (((2 * n + 1 : ℕ) : ℝ)) * φ = n * (2 * π) := by
      rw [hφ, mul_sub, mul_div_cancel₀ _ (by positivity)]; push_cast; ring
    simp only [v]
    rw [e, cos_nat_mul_two_pi, show (n : ℝ) * (2 * π) = ((2 * n : ℕ) : ℝ) * π by push_cast; ring, sin_nat_mul_pi]
    simp
  · simp only [v]; rw [inner_mk]
    have e : ((i + 1 : ℕ) : ℝ) * φ - i * φ = φ := by push_cast; ring
    have h1 := cos_sub (((i + 1 : ℕ) : ℝ) * φ) (i * φ)
    rw [e, hφ, cos_pi_sub] at h1
    have h2 : √c * √c = c := mul_self_sqrt hc0.le
    rw [h2]; linarith
  · simp only [hX]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, oddLoss]
    have h7 : tan (π / (2 * k)) ^ 2 = (1 - c) / (1 + c) := by
      have e : π / k = 2 * (π / (2 * k)) := by field_simp
      have hcs : 0 < cos (π / (2 * k)) := by
        apply cos_pos_of_mem_Ioo
        constructor
        · have : 0 < π / (2 * k) := by positivity
          linarith [pi_pos]
        · rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [pi_pos]
      rw [hc, e, cos_two_mul, tan_eq_sin_div_cos, div_pow, sin_sq]
      field_simp; ring
    rw [h7]; field_simp; ring

/-- **Odd is needed**: the walk `e₁, e₂, e₁, e₂` has losses 0 at `p = e₁`. -/
theorem even_fails : ∃ (p : E) (v : ℕ → E), p ≠ 0 ∧ (∀ i, v i ≠ 0) ∧ v 4 = v 0 ∧ (∀ i, ⟪v i, v (i + 1)⟫_ℝ = 0) ∧
    ∑ i ∈ Finset.range 4, (1 - csq p (v i) - csq p (v (i + 1))) < oddLoss 4 := by
  have h4 := oddLoss_pos (k := 4) (by norm_num)
  refine ⟨mk 1 0 0, fun i => if Even i then mk 1 0 0 else mk 0 1 0, mk_ne (by norm_num), fun i => ?_,
    by simp [show Even 4 by decide], fun i => ?_, ?_⟩
  · dsimp only; split <;> exact mk_ne (by norm_num)
  · by_cases h : Even i
    · have h' : ¬Even (i + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
      simp only [h, h', ite_true, ite_false]; rw [inner_mk]; norm_num
    · have h' : Even (i + 1) := by rw [Nat.even_add_one]; exact h
      simp only [h, h', ite_true, ite_false]; rw [inner_mk]; norm_num
  · have a : csq (mk 1 0 0) (mk 1 0 0) = 1 := by unfold csq; rw [inner_mk, norm_mk]; norm_num
    have b : csq (mk 1 0 0) (mk 0 1 0) = 0 := by unfold csq; rw [inner_mk]; norm_num
    refine lt_of_eq_of_lt ?_ h4
    simp [Finset.sum_range_succ, a, b, show ¬Even 1 by decide, show Even 2 by decide, show ¬Even 3 by decide,
      show Even 4 by decide]
    norm_num

/-- **The hypotheses can be met**: the system of Conway and Kochen; the bound holds at every direction and is
positive. -/
theorem ck_frame : IsKS ck ∧ 0 < frameBound (Cutting.bases ck).card ∧
    ∀ p : E, p ≠ 0 → frameBound (Cutting.bases ck).card ≤ ∑ t ∈ Cutting.bases ck, least ck p t := by
  refine ⟨ck_isKS, frameBound_pos ?_, fun p hp => ks_frame_bound ck_isKS p hp⟩
  have h1 : IsBase ck {3, 17, 29} := Cutting.Examples.ck_base (by decide +kernel)
  have h2 : IsBase ck {3, 13, 30} := Cutting.Examples.ck_base (by decide +kernel)
  have : ({{3, 17, 29}, {3, 13, 30}} : Finset (Finset (Fin 31))) ⊆ Cutting.bases ck := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [Cutting.bases, h1, h2]
  exact le_trans (by decide) (Finset.card_le_card this)

theorem realizes_of_isBase {V : Type} {x : V → E} (h0 : ∀ v, x v ≠ 0) {F : Finset (Finset V)}
    (h : ∀ t ∈ F, IsBase x t) : Realizes x F := fun t ht =>
  ⟨(h t ht).card_eq, fun v _ => h0 v, fun _ hv _ hw hvw => ((h t ht).isClique hv hw hvw).2⟩

open Classical in
/-- **A forced 0**: the ray 24 = (1,2,0) of Conway and Kochen is forced to 0 by the bases that miss it, even
without two of them.  So the hypotheses of `forced_zero`, `turn_budget_T` can be met by a proper part. -/
theorem ck_forced : ∃ F : Finset (Finset (Fin 31)), Realizes ck F ∧ (∀ t ∈ F, (24 : Fin 31) ∉ t) ∧
    Cutting.Forces ck (F : Set (Finset (Fin 31))) 24 ∧ ({3, 17, 29} : Finset (Fin 31)) ∉ F ∧
    0 < untouched ck (ck 24) F := by
  let F : Finset (Finset (Fin 31)) := Finset.univ.filter fun t =>
    t ∈ Cutting.basesOff ck 24 \ (Cutting.Examples.two24 : Set (Finset (Fin 31)))
  have e : (F : Set (Finset (Fin 31))) = Cutting.basesOff ck 24 \ (Cutting.Examples.two24 : Set _) := by
    ext t; simp [F]
  have hR : Realizes ck F := realizes_of_isBase ck_isKS.ne_zero fun t ht => by
    have := (Finset.mem_filter.1 ht).2; exact this.1.1
  have hf : Cutting.Forces ck (F : Set (Finset (Fin 31))) 24 := by rw [e]; exact Cutting.Examples.forced24
  refine ⟨F, hR, fun t ht => (Finset.mem_filter.1 ht).2.1.2, hf, fun h => ?_,
    (turn_budget_T hR (ck_isKS.ne_zero 24) hf rfl rfl rfl).1⟩
  exact (Finset.mem_filter.1 h).2.2 (by simp [Cutting.Examples.two24])

/-- Five rays: `e₁`, two pairs orthogonal to it. -/
noncomputable def five (i : Fin 5) : E :=
  ![mk 1 0 0, mk 0 1 0, mk 0 0 1, mk 0 1 1, mk 0 1 (-1)] i

/-- **Without "no colouring" the theorems are false**: two bases with the common ray `e₁`; at `p = e₁` all least
squared cosines are 0. -/
theorem colourable_fails : ∃ (x : Fin 5 → E) (T : Finset (Finset (Fin 5))) (p : E), Realizes x T ∧ T.card = 2 ∧
    p ≠ 0 ∧ ∑ t ∈ T, least x p t < frameBound T.card ∧
    ∑ t ∈ T, turn (least x p t) + T.card * turn ((∑ t ∈ T, least x p t) / T.card) < π / 2 := by
  have hne : ∀ i, five i ≠ 0 := by
    intro i; fin_cases i <;> exact mk_ne (by norm_num)
  have hR : Realizes five {{0, 1, 2}, {0, 3, 4}} := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    refine ⟨by rcases ht with rfl | rfl <;> rfl, fun v _ => hne v, ?_⟩
    rcases ht with rfl | rfl <;>
    · intro v hv w hw hvw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
      rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hvw
        | (change ⟪mk _ _ _, mk _ _ _⟫_ℝ = 0; rw [inner_mk]; norm_num)
  have hc : ({{0, 1, 2}, {0, 3, 4}} : Finset (Finset (Fin 5))).card = 2 := by decide
  have h0 : ∑ t ∈ ({{0, 1, 2}, {0, 3, 4}} : Finset (Finset (Fin 5))), least five (five 0) t = 0 := by
    refine Finset.sum_eq_zero fun t ht => (least_eq_zero (hne 0) hR ht).2 ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · refine ⟨1, by decide, ?_⟩
      change ⟪mk _ _ _, mk _ _ _⟫_ℝ = 0; rw [inner_mk]; norm_num
    · refine ⟨3, by decide, ?_⟩
      change ⟪mk _ _ _, mk _ _ _⟫_ℝ = 0; rw [inner_mk]; norm_num
  refine ⟨five, _, five 0, hR, hc, hne 0, ?_, ?_⟩
  · rw [h0, hc]; exact frameBound_pos le_rfl
  · have h1 : ∑ t ∈ ({{0, 1, 2}, {0, 3, 4}} : Finset (Finset (Fin 5))), turn (least five (five 0) t) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => least_nonneg _ _).1 h0 t ht
      rw [this, turn_zero]
    rw [h0, h1, zero_div, turn_zero]; simp [pi_pos]

end TwoChoices.Examples
