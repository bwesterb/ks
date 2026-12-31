import EightMargin.Statement
import EightMargin.Count

/-!
# Consequences for any margin, and pairs as contexts (math-model 027d)

Everything here is stated for any `Margin m d`.
-/

open scoped InnerProductSpace LinearAlgebra.Projectivization
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart

namespace EightMargin

variable {V : Type} {x : V → E} {v : E} {F : Finset (Finset V)} {m : ℕ} {d : ℝ}

theorem cosSq_comm (a b : E) : cosSq a b = cosSq b a := by unfold cosSq; rw [real_inner_comm, mul_comm]

theorem cosSq_smul {r : ℝ} (hr : r ≠ 0) (v a : E) : cosSq v (r • a) = cosSq v a := by
  unfold cosSq
  rw [real_inner_smul_right, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, mul_left_comm]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hr)

/-- **A horizontal ray near every other ray** (027d, third consequence): `F` forces the pole `v` to 0 and `a` is a ray, not perpendicular to
`v`, that at most `m` bases of `F` miss.  Then a horizontal ray `h` of `F` has `cosSq > d` with `a`. -/
theorem horizontal_near (hm : Margin m d) (hd : 0 ≤ d) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hf : ForcesPole x v F) {a : V}
    (ha : ⟪v, x a⟫_ℝ ≠ 0) [DecidableEq V] (hc : (F.filter fun t => a ∉ t).card ≤ m) : ∃ h, Horizontal x v F h ∧ d < cosSq (x h) (x a) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, c1, c2, c3⟩ := hm V x (x a) (F.filter fun t => a ∉ t) (hx) (hx.ne_zero a) (fun t ht => hF t (Finset.mem_filter.1 ht).1) hc
  have key : ∀ b ∈ c, ⟪x a, x b⟫_ℝ ≠ 0 := fun b hb h0 => by
    have := c3 b hb
    unfold cosSq at this
    rw [h0] at this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at this
    linarith
  obtain ⟨b, hb, h0⟩ := hf ({a} ∪ {b | b ∈ c ∧ ∃ t ∈ F, b ∈ t}) (by
    rintro b (hb | hb) b' (hb' | hb') hne h0
    · exact hne ((Set.mem_singleton_iff.1 hb).trans (Set.mem_singleton_iff.1 hb').symm)
    · rw [Set.mem_singleton_iff.1 hb] at h0; exact key b' hb'.1 h0
    · rw [Set.mem_singleton_iff.1 hb', real_inner_comm] at h0; exact key b hb.1 h0
    · exact c1 b hb.1 b' hb'.1 hne h0) (fun t ht => by
    by_cases h : a ∈ t
    · exact ⟨a, h, Or.inl rfl⟩
    · obtain ⟨b, hb, hbc⟩ := c2 t (Finset.mem_filter.2 ⟨ht, h⟩)
      exact ⟨b, hb, Or.inr ⟨hbc, t, ht, hb⟩⟩)
  rcases hb with hb | hb
  · rw [Set.mem_singleton_iff.1 hb] at h0; exact ha h0
  · have := hcon b ⟨hb.2, h0⟩
    rw [cosSq_comm] at this
    linarith [c3 b hb.1]

/-- In a list of at most `m + 1` bases every ray of the bases is missed by at most `m`. -/
theorem missed_le [DecidableEq V] (hc : F.card ≤ m + 1) {a : V} {t : Finset V} (ht : t ∈ F) (ha : a ∈ t) : (F.filter fun t => a ∉ t).card ≤ m := by
  have : F.filter (fun t => a ∉ t) ⊆ F.erase t := fun s hs => by
    rw [Finset.mem_filter] at hs
    exact Finset.mem_erase.2 ⟨by rintro rfl; exact hs.2 ha, hs.1⟩
  have := Finset.card_le_card this
  rw [Finset.card_erase_of_mem ht] at this
  omega

/-- **No ray is close to the pole**: `c(a) < 1 - d`. -/
theorem below_pole (hm : Margin m d) (hd : 0 ≤ d) (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hf : ForcesPole x v F) (hc : F.card ≤ m + 1)
    {t : Finset V} (ht : t ∈ F) {a : V} (ha : a ∈ t) (h0 : ⟪v, x a⟫_ℝ ≠ 0) : cosSq v (x a) < 1 - d := by
  classical
  obtain ⟨h, ⟨-, h1⟩, h2⟩ := horizontal_near hm hd hx hF hf h0 (missed_le hc ht ha)
  have := height_two (v := x a) (hx.ne_zero a) hv (hx.ne_zero h) h1
  rw [cosSq_comm (x a) v, cosSq_comm (x a) (x h)] at this
  linarith

/-- **Two horizontal rays only**: if every horizontal ray of `F` is `h₁` or `h₂`, and `h₁` lies in a base of `F`, then the squared sine
of the angle between `h₁` and `h₂` exceeds `2 d`. -/
theorem two_horizontals (hm : Margin m d) (hd : 0 ≤ d) (hd1 : d < 1 / 2) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hf : ForcesPole x v F)
    (hc : F.card ≤ m + 1) {h₁ h₂ : V} (hh : ∀ h, Horizontal x v F h → h = h₁ ∨ h = h₂) {t : Finset V} (ht : t ∈ F) (h1t : h₁ ∈ t) :
    2 * d < 1 - cosSq (x h₁) (x h₂) := by
  classical
  obtain ⟨a, ha, a1⟩ : ∃ a ∈ t, h₁ ≠ a := by
    obtain ⟨a, ha, h, -⟩ := third_of (hF t ht) h₁ h₁; exact ⟨a, ha, h⟩
  obtain ⟨b, hb, b1, b2⟩ := third_of (hF t ht) h₁ a
  have cl := fun {a b} ha hb hab => ((hF t ht).isClique (x := a) ha (y := b) hb hab).2
  by_cases h2t : h₂ ∈ t ∧ h₁ ≠ h₂
  · have : cosSq (x h₁) (x h₂) = 0 := by unfold cosSq; rw [cl h1t h2t.1 h2t.2]; simp
    linarith
  -- a base ray other than `h₁` is not horizontal
  have near : ∀ z ∈ t, h₁ ≠ z → d < cosSq (x h₂) (x z) := by
    intro z hz hne
    have h0 : ⟪v, x z⟫_ℝ ≠ 0 := fun h0 => by
      rcases hh z ⟨⟨t, ht, hz⟩, h0⟩ with h | h
      · exact hne h.symm
      · subst h; exact h2t ⟨hz, hne⟩
    obtain ⟨h, h1, h2⟩ := horizontal_near hm hd hx hF hf h0 (missed_le hc ht hz)
    rcases hh h h1 with rfl | rfl
    · have : cosSq (x h) (x z) = 0 := by unfold cosSq; rw [cl h1t hz hne]; simp
      linarith
    · exact h2
  have := height_sum hx (hx.ne_zero h₂) (hF t ht) h1t ha hb a1 b1 b2
  rw [cosSq_comm (x h₁)]
  linarith [near a ha a1, near b hb b1]

/-- **At most `m` contexts, pairs included** (027d): a pair whose normal has height at most `d` counts as a context. -/
theorem contexts (hm : Margin m d) (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsContext x v d t) (hc : F.card ≤ m) :
    ∃ c : Set V, NoRightAngle x c ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ c) ∧ ∀ a ∈ c, d < cosSq v (x a) := by
  classical
  -- all lines of space as rays
  let y : ℙ ℝ E → E := fun q => q.rep
  let φ : V → ℙ ℝ E := fun a => Projectivization.mk ℝ (x a) (hx.ne_zero a)
  have sc : ∀ (e : E) (he : e ≠ 0), ∃ r : ℝ, r ≠ 0 ∧ y (Projectivization.mk ℝ e he) = r • e := fun e he => by
    obtain ⟨r, hr⟩ := Projectivization.exists_smul_eq_mk_rep ℝ e he
    exact ⟨r, r.ne_zero, hr.symm⟩
  have hy : IsRays y := by
    refine ⟨fun q => q.rep_nonzero, fun p q hpq r h => hpq ?_⟩
    have hr : r ≠ 0 := by rintro rfl; rw [zero_smul] at h; exact q.rep_nonzero h
    rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨r⁻¹, by change r⁻¹ • y q = y p; rw [h, smul_smul, inv_mul_cancel₀ hr, one_smul]⟩
  have φi : Function.Injective φ := fun a b h => by
    by_contra hab
    obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
    exact hx.not_parallel b a (Ne.symm hab) r hr.symm
  have orth : ∀ (e e' : E) (he : e ≠ 0) (he' : e' ≠ 0), ⟪y (Projectivization.mk ℝ e he), y (Projectivization.mk ℝ e' he')⟫_ℝ = 0 ↔ ⟪e, e'⟫_ℝ = 0 := by
    intro e e' he he'
    obtain ⟨r, r0, h1⟩ := sc e he
    obtain ⟨s, s0, h2⟩ := sc e' he'
    rw [h1, h2, real_inner_smul_left, real_inner_smul_right]; simp [r0, s0]
  have ht : ∀ (e : E) (he : e ≠ 0), cosSq v (y (Projectivization.mk ℝ e he)) = cosSq v e := by
    intro e he
    obtain ⟨r, r0, h1⟩ := sc e he
    rw [h1, cosSq_smul r0]
  have neo : ∀ {e e' : E} (he : e ≠ 0) (he' : e' ≠ 0), ⟪e, e'⟫_ℝ = 0 → Projectivization.mk ℝ e he ≠ Projectivization.mk ℝ e' he' := by
    intro e e' he he' h0 h
    obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
    rw [← hr, real_inner_smul_left] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · rw [h, zero_smul] at hr; exact he hr.symm
    · exact he' (inner_self_eq_zero.1 h)
  -- complete each pair by its normal
  have com : ∀ t, ∃ s : Finset (ℙ ℝ E), t ∈ F → IsBase y s ∧ ∀ q ∈ s, d < cosSq v (y q) → ∃ a ∈ t, φ a = q := by
    intro t
    by_cases h : t ∈ F
    swap
    · exact ⟨∅, fun h' => absurd h' h⟩
    rcases hF t h with hb | ⟨a, at', b, bt, -, hab, h0, hn⟩
    · refine ⟨t.image φ, fun _ => ⟨⟨?_, by rw [Finset.card_image_of_injective _ φi, hb.card_eq]⟩, fun q hq _ => ?_⟩⟩
      · intro p hp q hq hpq
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hq
        exact ⟨hpq, (orth _ _ _ _).2 (hb.isClique ha hb' fun e => hpq (e ▸ rfl)).2⟩
      · obtain ⟨a, ha, h⟩ := Finset.mem_image.1 hq
        exact ⟨a, ha, h⟩
    · obtain ⟨n, n0, na, nb⟩ : ∃ n : E, n ≠ 0 ∧ ⟪x a, n⟫_ℝ = 0 ∧ ⟪x b, n⟫_ℝ = 0 := by
        have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({x a, x b} : Set E))
        have h2 : Module.finrank ℝ (Submodule.span ℝ ({x a, x b} : Set E)) ≤ 2 := by
          have := finrank_span_finset_le_card (R := ℝ) ({x a, x b} : Finset E)
          rw [Finset.coe_pair] at this
          exact this.trans Finset.card_le_two
        have h3 : Module.finrank ℝ E = 3 := by simp [E]
        obtain ⟨n, hn⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (show 0 < Module.finrank ℝ (Submodule.span ℝ ({x a, x b} : Set E))ᗮ by omega)
        exact ⟨n, fun h => hn (Subtype.ext h), (Submodule.mem_orthogonal _ _).1 n.2 _ (Submodule.subset_span (by simp)),
          (Submodule.mem_orthogonal _ _).1 n.2 _ (Submodule.subset_span (by simp))⟩
      refine ⟨{φ a, φ b, Projectivization.mk ℝ n n0}, fun _ => ⟨SimpleGraph.is3Clique_triple_iff.2 ⟨?_, ?_, ?_⟩, fun q hq hh => ?_⟩⟩
      · exact ⟨fun h => hab (φi h), (orth _ _ _ _).2 h0⟩
      · exact ⟨neo _ _ na, (orth _ _ _ _).2 na⟩
      · exact ⟨neo _ _ nb, (orth _ _ _ _).2 nb⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨a, at', rfl⟩
        · exact ⟨b, bt, rfl⟩
        · rw [ht] at hh; exact absurd (hn n na nb) (not_le.2 hh)
  choose s hs using com
  obtain ⟨c, c1, c2, c3⟩ := hm (ℙ ℝ E) y v (F.image s) hy hv (fun t h => by
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 h; exact (hs t' ht').1) (Finset.card_image_le.trans hc)
  refine ⟨φ ⁻¹' c, fun a ha b hb hab h0 => c1 _ ha _ hb (fun h => hab (φi h)) ((orth _ _ _ _).2 h0), fun t h => ?_, fun a ha => ?_⟩
  · obtain ⟨q, hq, hqc⟩ := c2 _ (Finset.mem_image_of_mem s h)
    obtain ⟨a, ha, rfl⟩ := (hs t h).2 q hq (c3 q hqc)
    exact ⟨a, ha, hqc⟩
  · have := c3 _ ha
    rwa [ht] at this

/-- **From the margin to the angle**: two rays missed together by at most `m` bases of an uncolourable list, and `sin² ρ ≤ d`: both
angles between the lines exceed `2 ρ`. -/
theorem angle_gt (hm : Margin m d) (hd : d < 1 / 2) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) {ρ : ℝ}
    (r1 : 2 * ρ ≤ Real.pi) (hr : Real.sin ρ ^ 2 ≤ d) [DecidableEq V] {a b : V} (h : (F.filter fun t => a ∉ t ∧ b ∉ t).card ≤ m) :
    2 * ρ < InnerProductGeometry.angle (x a) (x b) ∧ 2 * ρ < Real.pi - InnerProductGeometry.angle (x a) (x b) := by
  have h1 := apart hm hd hx hF hU (a := a) (b := b) (by convert h)
  have e : √(cosSq (x a) (x b)) = |Real.cos (InnerProductGeometry.angle (x a) (x b))| := by
    rw [InnerProductGeometry.cos_angle, ← Real.sqrt_sq_eq_abs]; congr 1; unfold cosSq; rw [div_pow, mul_pow]
  have h2 : |Real.cos (InnerProductGeometry.angle (x a) (x b))| < Real.cos (2 * ρ) := by
    rw [← e]; refine h1.trans_le ?_
    rw [Real.cos_two_mul, Real.cos_sq']; linarith
  have h3 := abs_lt.1 h2
  have q0 := InnerProductGeometry.angle_nonneg (x a) (x b)
  have q1 := InnerProductGeometry.angle_le_pi (x a) (x b)
  constructor
  · by_contra hcon
    push Not at hcon
    exact absurd (Real.cos_le_cos_of_nonneg_of_le_pi q0 r1 hcon) (not_le.2 h3.2)
  · by_contra hcon
    push Not at hcon
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi - InnerProductGeometry.angle (x a) (x b)) (y := 2 * ρ) (by linarith) r1 hcon
    rw [Real.cos_pi_sub] at this
    linarith

/-- **Caps**: every closed cap of radius `ρ`, `sin² ρ ≤ d`, meets at most `T - (m + 1)` of the `T` bases of an uncolourable list. -/
theorem cap_meets (hm : Margin m d) (hd : d < 1 / 2) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) {ρ : ℝ}
    (hr : Real.sin ρ ^ 2 ≤ d) (hv : v ≠ 0) [DecidablePred fun t : Finset V => ∃ a ∈ t, Real.cos ρ ^ 2 ≤ cosSq v (x a)] :
    (F.filter fun t => ∃ a ∈ t, Real.cos ρ ^ 2 ≤ cosSq v (x a)).card + (m + 1) ≤ F.card := by
  classical
  have h := cap_misses hm hd hx hF hU hv
  have h2 := Finset.card_filter_add_card_filter_not (s := F) (fun t => ∃ a ∈ t, Real.cos ρ ^ 2 ≤ cosSq v (x a))
  have h3 := Finset.card_le_card (show {t ∈ F | ∀ a ∈ t, cosSq v (x a) < 1 - d} ⊆ {t ∈ F | ¬∃ a ∈ t, Real.cos ρ ^ 2 ≤ cosSq v (x a)} from fun t ht => by
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨ht.1, ?_⟩
    rintro ⟨a, ha, h⟩
    have := ht.2 a ha
    rw [Real.cos_sq'] at h
    linarith)
  omega

end EightMargin
