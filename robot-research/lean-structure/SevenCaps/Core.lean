import SevenCaps.Statement
import SevenCaps.Cells
import Cutting.Main

/-!
# From the finite check to the theorem
-/

open MeasureTheory Metric Set Real
open scoped InnerProductSpace
open TriangleRules Exchange ThreeSquares CapCircles

namespace SevenCaps

/-- The gap of the base `t` on the circle `(C, S)`. -/
def gapOf {V : Type} (x : V → E) (t : Finset V) (e : OrthonormalBasis (Fin 3) ℝ E) (C S : ℝ) : Set (AddCircle Per) :=
  {y | InGap x t (place e C S y)}

theorem volume_univ : volume.real (univ : Set (AddCircle Per)) = Per := by
  rw [measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal Per_pos.le]

theorem Law.radius_ok {Λ : Law} (h : Λ.ok = true) : (∀ r ∈ Λ.radii, r ≤ 8192) ∧
    (∀ ρ, 1 < 2 * latCos (Λ.radii.getD ρ 0) ^ 2) ∧ (∀ R ∈ Λ.rows, 4 ≤ R.l) ∧ 0 < Λ.total ∧ Λ.total * W ≤ LIM := by
  unfold Law.ok at h
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hr : ∀ r ∈ Λ.radii, r ≤ 8192 := fun r hr => Nat.le_of_ble_eq_true (h1 r hr).1
  refine ⟨hr, fun ρ => ?_, fun R hR => Nat.le_of_ble_eq_true (h2 R hR), h3, ?_⟩
  · by_cases hρ : ρ < Λ.radii.length
    · have hm : Λ.radii.getD ρ 0 ∈ Λ.radii := by
        rw [List.getD_eq_getElem _ _ hρ]; exact List.getElem_mem hρ
      set r := Λ.radii.getD ρ 0
      have h5 := (h1 r hm).2
      have h6 : (759250125 : ℝ) * ((67108864 + r * r : ℕ) : ℝ) < S * ((67108864 - r * r : ℕ) : ℝ) := by exact_mod_cast h5
      have h7 : (0 : ℝ) < ((67108864 + r * r : ℕ) : ℝ) := by positivity
      have h8 : (759250125 : ℝ) / S < latCos r := by
        rw [(lat_eq r (hr r hm)).1, div_lt_div_iff₀ S_pos h7]; linarith
      have h9 : (0 : ℝ) ≤ 759250125 / S := div_nonneg (by norm_num) S_pos.le
      have := rho_gt
      nlinarith
    · rw [List.getD_eq_default _ _ (by omega)]
      unfold latCos; norm_num
  · have : 10 ^ 39 = LIM := by unfold LIM; norm_num
    omega

/-- A base with a ray at the pole has no gap on our circles. -/
theorem pole_ok {Λ : Law} (hΛ : Λ.ok = true) (e : OrthonormalBasis (Fin 3) ℝ E) {b : E} (hb : b ≠ 0)
    (hX : 1 ≤ cosSq (e 0) b) {gap : ℝ → ℝ → Set (AddCircle Per)} (hgap : ∀ C S, ∀ y ∈ gap C S, ¬Near (place e C S y) b) :
    ∃ v, 7 * v < ((Λ.total * W : ℕ) : ℝ) ∧ BaseOK Λ gap v := by
  obtain ⟨_, h2, _, h4, _⟩ := Law.radius_ok hΛ
  have hempty : ∀ ρ, gapAt gap (Λ.radii.getD ρ 0) = ∅ := fun ρ => by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    apply hgap _ _ y hy
    unfold Near
    rw [place_norm e (lat_sq _)]
    obtain ⟨σ, φ, s0, i1, i2, i3⟩ := polar e hb
    have hc : cosSq (e 0) b = 1 := by
      refine le_antisymm ?_ hX
      by_contra hcon
      push Not at hcon
      have h5 : cosSq (e 0) b ≤ 1 := by
        have h6 := real_inner_mul_inner_self_le (e 0) b
        unfold cosSq
        rw [div_le_one (by have := norm_pos_iff.2 hb; rw [e.orthonormal.1 0]; positivity)]
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h6
        rw [sq]; exact h6
      linarith
    unfold place
    rw [onCircle_inner, i1, i2, i3, hc, sub_self, Real.sqrt_zero, Real.sqrt_one]
    have hn := norm_pos_iff.2 hb
    have e1 : ∀ c s A B : ℝ, (c * (σ * ‖b‖ * 1) + s * (σ * ‖b‖ * (0 * A) * B + σ * ‖b‖ * (0 * A) * B)) ^ 2 = c ^ 2 * ‖b‖ ^ 2 := by
      intro c s A B; linear_combination c ^ 2 * ‖b‖ ^ 2 * s0
    have := mul_lt_mul_of_pos_right (h2 ρ) (pow_pos hn 2)
    nlinarith [e1 (latCos (Λ.radii.getD ρ 0)) 0 0 0]
  refine ⟨0, ?_, fun _ => 0, fun _ => 0, fun c _ => by rw [hempty]; simp, fun n R _ _ => ?_, ?_⟩
  · rw [mul_zero]; exact_mod_cast Nat.mul_pos h4 (by unfold W; norm_num)
  · rw [hempty, hempty]; exact hasPieces_empty le_rfl
  · have h5 : ∀ L : List (ℕ × ℕ), circleSum L (fun _ => 0) = 0 := fun L => by
      induction L with
      | nil => rfl
      | cons c L ih => simp only [circleSum]; rw [ih]; ring
    have h6 : ∀ L : List Row, rowSum L (fun _ => 0) = 0 := fun L => by
      induction L with
      | nil => rfl
      | cons c L ih => simp only [rowSum]; rw [ih]; ring
    rw [h5, h6, add_zero]

/-- **Every base counts for less than a seventh**, sorted form. -/
theorem sorted_ok {Λ : Law} {L : Line} {T : Tri} (hc : FiniteCheck Λ L T) (e : OrthonormalBasis (Fin 3) ℝ E)
    {b₀ b₁ b₂ : E} (h₀ : b₀ ≠ 0) (h₁ : b₁ ≠ 0) (h₂ : b₂ ≠ 0)
    (h01 : ⟪b₀, b₁⟫_ℝ = 0) (h12 : ⟪b₁, b₂⟫_ℝ = 0) (h02 : ⟪b₀, b₂⟫_ℝ = 0)
    (hs : cosSq (e 0) b₀ + cosSq (e 0) b₁ + cosSq (e 0) b₂ = 1) (s01 : cosSq (e 0) b₁ ≤ cosSq (e 0) b₀)
    (s12 : cosSq (e 0) b₂ ≤ cosSq (e 0) b₁) {gap : ℝ → ℝ → Set (AddCircle Per)}
    (hgap : ∀ C S, ∀ y ∈ gap C S, ∀ b ∈ ({b₀, b₁, b₂} : Set E), ¬Near (place e C S y) b) :
    ∃ v, 7 * v < ((Λ.total * W : ℕ) : ℝ) ∧ BaseOK Λ gap v := by
  rcases le_or_gt 1 (cosSq (e 0) b₀) with h1 | h1
  · exact pole_ok hc.law e h₀ h1 fun C S y hy => hgap C S y hy b₀ (by simp)
  · obtain ⟨hr, _, hrow, _, hlim⟩ := Law.radius_ok hc.law
    obtain ⟨u, loc, z, H⟩ := exists_config e h₀ h₁ h₂ h01 h12 h02 (fun b hb => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl <;> linarith) hgap
    have hL := lineOK_sound hr L 1 0 (by norm_num) hc.table
    have p0 := cosSq_nonneg' (e 0) b₀; have p1 := cosSq_nonneg' (e 0) b₁; have p2 := cosSq_nonneg' (e 0) b₂
    refine tri_sound H s01 s12 hrow hlim T 1 0 0 0 true L L L (cosSq (e 0) b₀) (cosSq (e 0) b₁) (cosSq (e 0) b₂)
      ⟨by norm_num, p0, by linarith, p1, by linarith, p2, by linarith, ?_, ?_, ?_, ?_⟩ le_rfl le_rfl hL hL hL hc.cells
    · simp
    · simp
    · simp
    · simpa using hs

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {p : E}

theorem base_ok {Λ : Law} {L : Line} {T : Tri} (hc : FiniteCheck Λ L T) (hx : ∀ v, x v ≠ 0)
    (e : OrthonormalBasis (Fin 3) ℝ E) {t : Finset V} (ht : IsBase x t) :
    ∃ v, 7 * v < ((Λ.total * W : ℕ) : ℝ) ∧ BaseOK Λ (gapOf x t e) v := by
  classical
  have he : e 0 ≠ 0 := fun h => by have := e.orthonormal.1 0; rw [h, norm_zero] at this; norm_num at this
  have hsum := base_cosSq hx he ht
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  rw [Finset.sum_insert (by simp [h1.1, h2.1]), Finset.sum_insert (by simp [h3.1]), Finset.sum_singleton,
    ← add_assoc] at hsum
  have o1 : ⟪x a, x b⟫_ℝ = 0 := h1.2
  have o2 : ⟪x a, x c⟫_ℝ = 0 := h2.2
  have o3 : ⟪x b, x c⟫_ℝ = 0 := h3.2
  have o1' : ⟪x b, x a⟫_ℝ = 0 := by rw [real_inner_comm]; exact o1
  have o2' : ⟪x c, x a⟫_ℝ = 0 := by rw [real_inner_comm]; exact o2
  have o3' : ⟪x c, x b⟫_ℝ = 0 := by rw [real_inner_comm]; exact o3
  have hg : ∀ C S, ∀ y ∈ gapOf x {a, b, c} e C S, ∀ q, (q = x a ∨ q = x b ∨ q = x c) → ¬Near (place e C S y) q := by
    intro C S y hy q hq
    have hy : InGap x {a, b, c} (place e C S y) := hy
    rcases hq with rfl | rfl | rfl <;> exact hy _ (by simp)
  have hg' : ∀ b₀ b₁ b₂ : E, (∀ q ∈ ({b₀, b₁, b₂} : Set E), q = x a ∨ q = x b ∨ q = x c) →
      ∀ C S, ∀ y ∈ gapOf x {a, b, c} e C S, ∀ q ∈ ({b₀, b₁, b₂} : Set E), ¬Near (place e C S y) q :=
    fun _ _ _ h C S y hy q hq => hg C S y hy q (h q hq)
  rcases le_total (cosSq (e 0) (x a)) (cosSq (e 0) (x b)) with q1 | q1 <;>
  rcases le_total (cosSq (e 0) (x a)) (cosSq (e 0) (x c)) with q2 | q2 <;>
  rcases le_total (cosSq (e 0) (x b)) (cosSq (e 0) (x c)) with q3 | q3
  · exact sorted_ok hc e (hx c) (hx b) (hx a) o3' o1' o2' (by linarith) q3 q1 (hg' _ _ _ (by simp))
  · exact sorted_ok hc e (hx b) (hx c) (hx a) o3 o2' o1' (by linarith) q3 q2 (hg' _ _ _ (by simp))
  · exact sorted_ok hc e (hx b) (hx a) (hx c) o1' o2 o3 (by linarith) q1 q2 (hg' _ _ _ (by simp))
  · exact sorted_ok hc e (hx b) (hx a) (hx c) o1' o2 o3 (by linarith) q1 q2 (hg' _ _ _ (by simp))
  · exact sorted_ok hc e (hx c) (hx a) (hx b) o2' o1 o3' (by linarith) q2 q1 (hg' _ _ _ (by simp))
  · exact sorted_ok hc e (hx a) (hx b) (hx c) o1 o3 o2 (by linarith) q1 q3 (hg' _ _ _ (by simp))
  · exact sorted_ok hc e (hx a) (hx c) (hx b) o2 o3' o1 (by linarith) q2 q3 (hg' _ _ _ (by simp))
  · exact sorted_ok hc e (hx a) (hx b) (hx c) o1 o3 o2 (by linarith) q1 q3 (hg' _ _ _ (by simp))

/-- **Theorem, with the finite check as hypothesis.**  Gaps of bases that cover the open cap of 45 degrees around
`p` are at least eight. -/
theorem eight_of_cover_of_check {Λ : Law} {L : Line} {T : Tri} (hc : FiniteCheck Λ L T) (hx : ∀ v, x v ≠ 0)
    (hp : p ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (h : CoversCap x F p) : 8 ≤ F.card := by
  by_contra hcon
  obtain ⟨e, he⟩ := CapCircles.exists_frame hp
  obtain ⟨_, hC, hrow, hpos, _⟩ := Law.radius_ok hc.law
  have hn := norm_pos_iff.2 hp
  -- every point of every circle lies in a gap
  have cov : ∀ ρ, ∀ y : AddCircle Per, ∃ t ∈ F, y ∈ gapAt (gapOf x t e) (Λ.radii.getD ρ 0) := by
    intro ρ y
    refine h (place e _ _ y) ?_
    unfold Near
    rw [place_norm e (lat_sq _)]
    have hpe : p = ‖p‖ • e 0 := by rw [he, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have ho : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := orthonormal_iff_ite.1 e.orthonormal
    have e1 : ⟪place e (latCos (Λ.radii.getD ρ 0)) (latSin (Λ.radii.getD ρ 0)) y, p⟫_ℝ =
        ‖p‖ * latCos (Λ.radii.getD ρ 0) := by
      conv_lhs => rw [hpe]
      unfold place
      rw [inner_smul_right, onCircle_inner, ho, ho, ho]; simp
    rw [e1]
    have := mul_lt_mul_of_pos_right (hC ρ) (pow_pos hn 2)
    nlinarith
  have hne : F.Nonempty := by
    obtain ⟨t, ht, _⟩ := cov 0 0
    exact ⟨t, ht⟩
  choose! v hv T' σ hT hσ hle using fun t ht => base_ok hc hx e (hF t ht)
  -- single circles
  have c1 : ∀ L : List (ℕ × ℕ), (∀ c ∈ L, c ∈ Λ.circles) →
      ((L.map fun c => c.2).sum : ℕ) * Per ≤ ∑ t ∈ F, circleSum L (T' t) := by
    intro L
    induction L with
    | nil => intro _; simp [circleSum]
    | cons c L ih =>
      intro hL
      simp only [circleSum, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ (ih fun c' hc' => hL c' (by simp [hc']))
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hsub : (univ : Set (AddCircle Per)) ⊆ ⋃ t ∈ F, gapAt (gapOf x t e) (Λ.radii.getD c.1 0) := fun y _ => by
        obtain ⟨t, ht, hy⟩ := cov c.1 y
        simp only [Set.mem_iUnion]; exact ⟨t, ht, hy⟩
      have := (measureReal_mono (μ := (volume : Measure (AddCircle Per))) hsub (measure_ne_top _ _)).trans
        (measureReal_biUnion_finset_le _ _)
      rw [volume_univ] at this
      exact this.trans (Finset.sum_le_sum fun t ht => hT t ht c (hL c (by simp)))
  -- pairs of circles
  have c2 : ∀ (L : List Row) (τ : Finset V → ℕ → ℝ), (∀ R ∈ L, 4 ≤ R.l) →
      (∀ t ∈ F, ∀ n R, L[n]? = some R → 0 < R.w → HasPieces volume (R.d : ℝ) (R.l / 4)
        (gapAt (gapOf x t e) (Λ.radii.getD R.r 0)) (gapAt (gapOf x t e) (Λ.radii.getD R.s 0)) (τ t n)) →
      ((L.map fun r => r.w * (r.l * r.l)).sum : ℕ) * Per ≤ ∑ t ∈ F, rowSum L (τ t) := by
    intro L
    induction L with
    | nil => intro _ _ _; simp [rowSum]
    | cons R L ih =>
      intro τ h4 hp'
      simp only [rowSum, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ (ih (fun t n => τ t (n + 1)) (fun R hR => h4 R (by simp [hR]))
        fun t ht n R' hR' hw => hp' t ht (n + 1) R' (by simpa using hR') hw)
      rw [← Finset.mul_sum]
      rcases Nat.eq_zero_or_pos R.w with h0 | h0
      · rw [h0]; simp
      · have hl : (4 : ℝ) ≤ R.l := by exact_mod_cast h4 R (by simp)
        have := transport_bases (μ := (volume : Measure (AddCircle Per))) (lam := (R.l : ℝ) / 4) (by linarith) F
          (fun t ht => hp' t ht 0 R (by simp) h0) (cov R.r) (cov R.s)
        rw [volume_univ] at this
        have e1 : ((R.w * (R.l * R.l) : ℕ) : ℝ) = R.w * R.l ^ 2 := by push_cast; ring
        rw [e1]
        exact mul_le_mul_of_nonneg_left this (by positivity)
  have h1 := c1 Λ.circles fun _ h => h
  have h2 := c2 Λ.rows σ hrow hσ
  have h3 : ((Λ.total * W : ℕ) : ℝ) ≤ ∑ t ∈ F, v t := by
    have h4 := Finset.sum_le_sum hle
    rw [Finset.sum_add_distrib] at h4
    unfold Law.total
    push_cast at h1 h2 ⊢
    rw [W_cast]
    linarith
  have h5 := Finset.sum_lt_sum_of_nonempty hne hv
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h5
  have h6 : (F.card : ℝ) ≤ 7 := by exact_mod_cast (by omega : F.card ≤ 7)
  have h7 := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg (Λ.total * W))
  linarith

/-- **A forced 0 needs eight bases that miss it**, with the finite check as hypothesis. -/
theorem basePrice_eight_of_check {Λ : Law} {L : Line} {T : Tri} (hc : FiniteCheck Λ L T) : Cutting.BasePrice 8 :=
  fun _ v _ hx hF h => eight_of_cover_of_check hc hx.ne_zero (hx.ne_zero v) (fun t ht => (hF t ht).1)
    (covers_of_forces (hx.ne_zero v) h)

end SevenCaps
