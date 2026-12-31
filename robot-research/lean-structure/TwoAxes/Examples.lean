import TwoAxes.Main
import ClosedNeighbourhood.Examples
import RealEmbeddings.Examples

/-! # Controls

* `ck_met`: the 31 rays of Conway and Kochen, a base for which all hypotheses of `connected_odd` hold (kernel computation).
* `smallest_met`: a system of minimum size with a base exists, so `smallest_degree` speaks about something.
* `neighbours_needed`: `R` connected with a triangle, but `a` and `b` have no third neighbour: `K = ℚ` and `F` contains a
  transcendental number.  So `RayCritical` cannot be dropped in `connected_odd`.  (The six rays have a colouring; the example does
  not show whether a Kochen-Specker system with a superfluous ray can fail.) -/

open scoped InnerProductSpace
open TriangleRules CosineField RealEmbeddings LocalAngles BowTies OneSide OneCut
open Exchange.Examples (ck ck_isKS ck_orth dot z)

namespace TwoAxes.Examples

/-! ### Conway and Kochen -/

/-- The way to the ray 8 inside `R`. -/
def par : List (Fin 31) := [0, 0, 0, 0, 0, 0, 0, 0, 8, 20, 20, 8, 0, 30, 11, 0, 14, 26, 0, 10, 8, 14, 10, 9, 28, 0, 21, 23, 13, 22, 8]
def rk : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 2, 2, 0, 3, 5, 0, 3, 1, 3, 3, 3, 4, 0, 4, 4, 3, 4, 1]

/-- In `R`, for the base 1, 7, 15. -/
def inR (w : Fin 31) : Bool := dot (z 1) (z w) != 0 && (dot (z 7) (z w) != 0 && dot (z 15) (z w) != 0)

theorem par_ok : ∀ w : Fin 31, inR w = true → w = 8 ∨ (inR (par.getD w.1 0) = true ∧ dot (z w) (z (par.getD w.1 0)) = 0 ∧
    w ≠ par.getD w.1 0 ∧ rk.getD (par.getD w.1 0).1 0 < rk.getD w.1 0) := by decide +kernel

theorem inR_iff (w : Fin 31) : w ∈ inside ck 1 7 15 ↔ inR w = true := by
  have o : ∀ i j, Orth ck i j ↔ dot (z i) (z j) = 0 := fun i j => ck_orth
  simp only [inside, Set.mem_ofPred_eq, o, inR, Bool.and_eq_true, bne_iff_ne, ne_eq]

/-- **All hypotheses of theorem 1 are met**, `F = K` by the test with two neighbours: base 1, 7, 15; triangle 8, 11, 20 in `R`; the ray 0
with neighbours 10 and 20 in `R`. -/
theorem ck_met : RayCritical ck ∧ Base ck 1 7 15 ∧ (insideGraph ck 1 7 15).Preconnected ∧ HasOddWalk (insideGraph ck 1 7 15) ∧
    (∃ w ∈ boundary ck 1 7 15, ∃ y ∈ inside ck 1 7 15, ∃ t ∈ inside ck 1 7 15, y ≠ t ∧ Orth ck w y ∧ Orth ck w t) ∧
    innerField ck 1 7 15 = cosField ck := by
  have cr := ClosedNeighbourhood.Examples.ck_critical
  have o : ∀ i j, dot (z i) (z j) = 0 → Orth ck i j := fun i j h => ck_orth.2 h
  have b : Base ck 1 7 15 := ⟨o _ _ (by decide +kernel), o _ _ (by decide +kernel), o _ _ (by decide +kernel)⟩
  have adj : ∀ p q : inside ck 1 7 15, p.1 ≠ q.1 → dot (z p) (z q) = 0 → (insideGraph ck 1 7 15).Adj p q := fun p q h h' => ⟨h, o _ _ h'⟩
  have m : ∀ w, inR w = true → w ∈ inside ck 1 7 15 := fun w h => (inR_iff w).2 h
  have m8 := m 8 (by decide +kernel); have m11 := m 11 (by decide +kernel); have m20 := m 20 (by decide +kernel)
  have m10 := m 10 (by decide +kernel)
  have to8 : ∀ n (p : inside ck 1 7 15), rk.getD p.1.1 0 = n → (insideGraph ck 1 7 15).Reachable p ⟨8, m8⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hp
      rcases par_ok p ((inR_iff p).1 p.2) with h | ⟨h1, h2, h3, h4⟩
      · have : p = ⟨8, m8⟩ := Subtype.ext h
        rw [this]
      · exact (adj p ⟨_, m _ h1⟩ h3 h2).reachable.trans (ih _ (hp ▸ h4) ⟨_, m _ h1⟩ rfl)
  have hc : (insideGraph ck 1 7 15).Preconnected := fun p q => (to8 _ p rfl).trans (to8 _ q rfl).symm
  have a1 : (insideGraph ck 1 7 15).Adj ⟨8, m8⟩ ⟨11, m11⟩ := adj _ _ (show (8 : Fin 31) ≠ 11 by decide) (show dot (z 8) (z 11) = 0 by decide +kernel)
  have a2 : (insideGraph ck 1 7 15).Adj ⟨11, m11⟩ ⟨20, m20⟩ := adj _ _ (show (11 : Fin 31) ≠ 20 by decide) (show dot (z 11) (z 20) = 0 by decide +kernel)
  have a3 : (insideGraph ck 1 7 15).Adj ⟨20, m20⟩ ⟨8, m8⟩ := adj _ _ (show (20 : Fin 31) ≠ 8 by decide) (show dot (z 20) (z 8) = 0 by decide +kernel)
  have ho : HasOddWalk (insideGraph ck 1 7 15) := ⟨⟨8, m8⟩, .cons a1 (.cons a2 (.cons a3 .nil)), ⟨1, rfl⟩⟩
  have h0 : (0 : Fin 31) ∈ boundary ck 1 7 15 := mem_boundary.2 ⟨⟨by decide, fun h => absurd (ck_orth.1 h) (by decide +kernel)⟩,
    Or.inr (o _ _ (by decide +kernel))⟩
  have two : ∃ w ∈ boundary ck 1 7 15, ∃ y ∈ inside ck 1 7 15, ∃ t ∈ inside ck 1 7 15, y ≠ t ∧ Orth ck w y ∧ Orth ck w t :=
    ⟨0, h0, 10, m10, 20, m20, by decide, o _ _ (by decide +kernel), o _ _ (by decide +kernel)⟩
  exact ⟨cr, b, hc, ho, two, (connected_odd cr b hc ho).2.1 two⟩

/-! ### Minimum size -/

theorem smallest_met : ∃ (V : Type) (_ : Fintype V) (x : V → E) (v a b : V), IsSmallestKS x ∧ Base x v a b := by
  obtain ⟨V, i, x, h, hc, -⟩ := RealEmbeddings.Examples.smallest_exists
  have cr : Critical (orthGraph x) := ⟨hc.ks.uncol, hc.needed⟩
  obtain ⟨v, -⟩ := h.ks.uncolourable ∅ (by simp)
  obtain ⟨a, b, va, vb, ab⟩ := cr.in_triangle v
  exact ⟨V, i, x, v, a, b, h, va.2, vb.2, ab.2⟩

/-! ### Without third neighbours -/

/-- The axes and the triangle (3,4,0), (4,-3,5), (4,-3,-5) turned about the first axis; `n² = 1 + t²`. -/
def six (n t : ℝ) : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![3 * n, 4, 4 * t], ![4 * n, -3 - 5 * t, 5 - 3 * t], ![4 * n, -3 + 5 * t, -5 - 3 * t]]

set_option linter.unusedSimpArgs false in
/-- **Six rays**: `R` is a triangle, `K = ℚ`, and `F` contains the transcendental number `16/25 · 1/(1+t²)`. -/
theorem neighbours_needed : ∃ x : Fin 6 → E, IsRays x ∧ Base x 0 1 2 ∧ (insideGraph x 0 1 2).Preconnected ∧
    HasOddWalk (insideGraph x 0 1 2) ∧ innerField x 0 1 2 = ⊥ ∧ ∃ z ∈ cosField x, Transcendental ℚ z := by
  obtain ⟨t, t0, ht⟩ := RealEmbeddings.Examples.exists_t
  have p : 0 < 1 + t ^ 2 := by positivity
  -- `t` is not rational
  have irr : ∀ q : ℚ, t ≠ q := fun q e => ht (by
    rw [e]
    have : (1 / (1 + (q : ℝ) ^ 2)) = ((1 / (1 + q ^ 2) : ℚ) : ℝ) := by push_cast; ring
    rw [this]; exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) _)
  have r1 : -3 - 5 * t ≠ 0 := fun e => irr (-3 / 5) (by push_cast; linarith)
  have r2 : 5 - 3 * t ≠ 0 := fun e => irr (5 / 3) (by push_cast; linarith)
  have r3 : -3 + 5 * t ≠ 0 := fun e => irr (3 / 5) (by push_cast; linarith)
  have r4 : -5 - 3 * t ≠ 0 := fun e => irr (-5 / 3) (by push_cast; linarith)
  set n := √(1 + t ^ 2) with hn
  have n2 : n ^ 2 = 1 + t ^ 2 := Real.sq_sqrt p.le
  have n0 : n ≠ 0 := (Real.sqrt_pos.2 p).ne'
  let x : Fin 6 → E := fun v => Fields.toE (six n t v)
  have inn : ∀ v w, ⟪x v, x w⟫_ℝ = six n t v 0 * six n t w 0 + six n t v 1 * six n t w 1 + 1 * (six n t v 2 * six n t w 2) :=
    fun v w => by rw [inner3, one_mul]; rfl
  have orth : ∀ v w, Orth x v w ↔ six n t v 0 * six n t w 0 + six n t v 1 * six n t w 1 + 1 * (six n t v 2 * six n t w 2) = 0 :=
    fun v w => by unfold Orth; rw [inn]
  have cosP := cosSq_proj (x := x) (v := 0) inn (by simp [six]) (by simp [six]) (by simp [six])
  have o34 : Orth x 3 4 := by rw [orth]; simp [six]; linear_combination 12 * n2
  have o35 : Orth x 3 5 := by rw [orth]; simp [six]; linear_combination 12 * n2
  have o45 : Orth x 4 5 := by rw [orth]; simp [six]; linear_combination 16 * n2
  have ne0 : ∀ v, x v ≠ 0 := by
    intro v h
    · have h0 := congrArg (fun p : E => p 0) h
      have h1 := congrArg (fun p : E => p 1) h
      have h2 := congrArg (fun p : E => p 2) h
      fin_cases v <;> simp [x, six, Fields.toE, n0] at h0 h1 h2
  have hr : IsRays x := by
    refine ⟨ne0, fun v w hvw r h => ?_⟩
    · have h0 := congrArg (fun p : E => p 0) h
      have h1 := congrArg (fun p : E => p 1) h
      have h2 := congrArg (fun p : E => p 2) h
      have bad : Orth x v w → False := fun o => ne0 w (inner_self_eq_zero (𝕜 := ℝ).1 (by
        nth_rw 1 [h]; rw [real_inner_smul_left, show ⟪x v, x w⟫_ℝ = 0 from o, mul_zero]))
      fin_cases v <;> fin_cases w <;> first
        | exact absurd rfl hvw
        | (refine bad ((orth _ _).2 ?_); simp [six]; done)
        | exact bad o34
        | exact bad o35
        | exact bad o45
        | exact bad (orth_symm o34)
        | exact bad (orth_symm o35)
        | exact bad (orth_symm o45)
        | (simp [x, six, Fields.toE, n0, t0, r1, r2, r3, r4] at h0 h1 h2; done)
        | (simp [x, six, Fields.toE, n0, t0, r1, r2, r3, r4] at h0 h1 h2; first
            | (refine ne0 _ (h.trans ?_); rw [h0, zero_smul])
            | (refine ne0 _ (h.trans ?_); rw [h1, zero_smul]))
  have hb : Base x 0 1 2 := ⟨by rw [orth]; simp [six], by rw [orth]; simp [six], by rw [orth]; simp [six]⟩
  have hin : ∀ v, v ∈ inside x 0 1 2 ↔ v = 3 ∨ v = 4 ∨ v = 5 := fun v => by
    simp only [inside, Set.mem_ofPred_eq, orth]
    fin_cases v <;> simp [six, n0, t0, r1, r2, r3, r4]
  have m3 := (hin 3).2 (Or.inl rfl)
  have m4 := (hin 4).2 (Or.inr (Or.inl rfl))
  have m5 := (hin 5).2 (Or.inr (Or.inr rfl))
  have a34 : (insideGraph x 0 1 2).Adj ⟨3, m3⟩ ⟨4, m4⟩ := ⟨show (3 : Fin 6) ≠ 4 by decide, o34⟩
  have a45 : (insideGraph x 0 1 2).Adj ⟨4, m4⟩ ⟨5, m5⟩ := ⟨show (4 : Fin 6) ≠ 5 by decide, o45⟩
  have a53 : (insideGraph x 0 1 2).Adj ⟨5, m5⟩ ⟨3, m3⟩ := ⟨show (5 : Fin 6) ≠ 3 by decide, orth_symm o35⟩
  have to3 : ∀ p : inside x 0 1 2, (insideGraph x 0 1 2).Reachable p ⟨3, m3⟩ := by
    rintro ⟨p, hp⟩
    rcases (hin p).1 hp with rfl | rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, a34.symm.reachable, a53.reachable]
  refine ⟨x, hr, hb, fun p q => (to3 p).trans (to3 q).symm, ⟨⟨3, m3⟩, .cons a34 (.cons a45 (.cons a53 .nil)), ⟨1, rfl⟩⟩, ?_,
    cosSq (x 1) (x 3), cosSq_mem x 1 3, fun h => ht ?_⟩
  · refine le_bot_iff.1 (Subfield.closure_le.2 ?_)
    have rat : ∀ q : ℚ, (q : ℝ) ∈ (⊥ : Subfield ℝ) := fun q => SubfieldClass.ratCast_mem _ q
    have p0 := p.ne'
    -- the lengths of the planar parts are `16 (1+t²)` and `34 (1+t²)`
    have val : ∀ (c1 c2 u v w : ℝ) (q : ℚ), u = c1 * (1 + t ^ 2) → v = c2 * (1 + t ^ 2) → w ^ 2 = q * (c1 * c2) * (1 + t ^ 2) ^ 2 →
        c1 ≠ 0 → c2 ≠ 0 → w ^ 2 / (u * v) ∈ (⊥ : Subfield ℝ) := fun c1 c2 u v w q hu hv hw h1 h2 => by
      rw [hu, hv, hw, show q * (c1 * c2) * (1 + t ^ 2) ^ 2 / (c1 * (1 + t ^ 2) * (c2 * (1 + t ^ 2))) = (q : ℝ) by field_simp]
      exact rat q
    rintro _ ⟨u, hu, w, hw, rfl⟩
    rw [cosP]
    rcases (hin u).1 hu with rfl | rfl | rfl <;> rcases (hin w).1 hw with rfl | rfl | rfl
    · exact val 16 16 _ _ _ 1 (by simp [six]; ring) (by simp [six]; ring) (by simp [six]; ring) (by norm_num) (by norm_num)
    · exact val 16 34 _ _ _ (9 / 34) (by simp [six]; ring) (by simp [six]; ring) (by simp [six]; ring) (by norm_num) (by norm_num)
    · exact val 16 34 _ _ _ (9 / 34) (by simp [six]; ring) (by simp [six]; ring) (by simp [six]; ring) (by norm_num) (by norm_num)
    · exact val 34 16 _ _ _ (9 / 34) (by simp [six]; ring) (by simp [six]; ring) (by simp [six]; ring) (by norm_num) (by norm_num)
    · exact val 34 34 _ _ _ 1 (by simp [six]; ring) (by simp [six]; ring) (by simp [six]; ring) (by norm_num) (by norm_num)
    · exact val 34 34 _ _ _ (64 / 289) (by simp [six]; ring) (by simp [six]; ring) (by simp [six]; ring) (by norm_num) (by norm_num)
    · exact val 34 16 _ _ _ (9 / 34) (by simp [six]; ring) (by simp [six]; ring) (by simp [six]; ring) (by norm_num) (by norm_num)
    · exact val 34 34 _ _ _ (64 / 289) (by simp [six]; ring) (by simp [six]; ring) (by simp [six]; ring) (by norm_num) (by norm_num)
    · exact val 34 34 _ _ _ 1 (by simp [six]; ring) (by simp [six]; ring) (by simp [six]; ring) (by norm_num) (by norm_num)
  · have e : cosSq (x 1) (x 3) = 16 / 25 * (1 / (1 + t ^ 2)) := by
      have p0 := p.ne'
      rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inn, inn, inn]
      simp [six]
      rw [show 3 * n * (3 * n) + 4 * 4 + 4 * t * (4 * t) = 25 * (1 + t ^ 2) by linear_combination 9 * n2]
      field_simp; norm_num
    rw [e] at h
    have q : IsAlgebraic ℚ (25 / 16 : ℝ) := by
      have : (25 / 16 : ℝ) = ((25 / 16 : ℚ) : ℝ) := by push_cast; ring
      rw [this]; exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) _
    have := q.mul h
    rwa [← mul_assoc, show (25 / 16 : ℝ) * (16 / 25) = 1 by norm_num, one_mul] at this

end TwoAxes.Examples
