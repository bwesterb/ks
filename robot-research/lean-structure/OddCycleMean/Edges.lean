import OddCycleMean.Small

/-!
# Choosing two edges (section 1)

`of_positions`: the bound for all positions (3) gives the bound for every finite set of rays with an odd cycle of right angles.
-/

open MeasureTheory Set TriangleRules
open Polygon StarBases PatternRule OddHoles
open scoped InnerProductSpace ENNReal

namespace OddCycleMean

/-- Two labels on an odd cycle: some edge has equal labels at both ends. -/
theorem same_label {k : ℕ} (hk : Odd k) (l : ZMod k → Bool) : ∃ i, l i = l (i + 1) := by
  by_contra hn
  push Not at hn
  have step : ∀ i, l (i + 1) = !l i := fun i => by have := hn i; revert this; cases l i <;> cases l (i + 1) <;> simp
  have all : ∀ n : ℕ, l (n : ZMod k) = xor (l 0) (decide (Odd n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, step, ih]
      by_cases h : Odd n <;> simp [h, Nat.odd_add_one]
  have := all k
  simp [hk] at this

lemma expand {a b c : E} (h : Frame a b c) (v : E) : v = ⟪v, a⟫_ℝ • a + ⟪v, b⟫_ℝ • b + ⟪v, c⟫_ℝ • c := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, h.norm_sq]
  have aa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h.na]; norm_num
  have bb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h.nb]; norm_num
  have cc : ⟪c, c⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h.nc]; norm_num
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ab
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ac
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, aa, bb, cc, ba, ca, cb, h.ab, h.ac, h.bc]
  ring

lemma sign_of (t : ℝ) : ∃ s : ℝ, s ^ 2 = 1 ∧ 0 ≤ s * t := by
  rcases le_total 0 t with h | h
  · exact ⟨1, by norm_num, by linarith⟩
  · exact ⟨-1, by norm_num, by linarith⟩

/-- Four rays: two orthogonal pairs, `X` nearer than `Y` to both rays of the second pair, `Z` not nearer than `W` to `X`. -/
theorem four_rays (H : ∀ a b g c d f : ℝ, Position a b g c d f → Bound a b g c d f) {X Y Z W : E} (nX : ‖X‖ = 1) (nY : ‖Y‖ = 1) (nZ : ‖Z‖ = 1)
    (nW : ‖W‖ = 1) (xy : ⟪X, Y⟫_ℝ = 0) (zw : ⟪Z, W⟫_ℝ = 0) (h1 : ⟪Z, Y⟫_ℝ ^ 2 ≤ ⟪Z, X⟫_ℝ ^ 2) (h2 : ⟪W, Y⟫_ℝ ^ 2 ≤ ⟪W, X⟫_ℝ ^ 2)
    (h3 : ⟪Z, X⟫_ℝ ^ 2 ≤ ⟪W, X⟫_ℝ ^ 2) : ∫ p, low4 X Y Z W p ∂dir ≤ basisMean := by
  obtain ⟨K, h⟩ := exists_third nX nY xy
  have h : Frame K X Y := h
  obtain ⟨s, s2, s0⟩ := sign_of ⟪Z, X⟫_ℝ
  obtain ⟨t, t2, t0⟩ := sign_of ⟪Z, Y⟫_ℝ
  obtain ⟨r, r2, r0⟩ := sign_of ⟪Z, K⟫_ℝ
  obtain ⟨q, q2, q0⟩ := sign_of (s * ⟪W, X⟫_ℝ)
  have ns : ∀ {s : ℝ} {v : E}, s ^ 2 = 1 → ‖v‖ = 1 → ‖s • v‖ = 1 := by
    intro s v hs hv
    have : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
    rw [norm_smul, Real.norm_eq_abs, this, hv, mul_one]
  have io : ∀ {s t : ℝ} {v w : E}, ⟪v, w⟫_ℝ = 0 → ⟪s • v, t • w⟫_ℝ = 0 := by
    intro s t v w hv; rw [real_inner_smul_left, real_inner_smul_right, hv]; ring
  have fr : Frame (r • K) (s • X) (t • Y) := ⟨ns r2 h.na, ns s2 h.nb, ns t2 h.nc, io h.ab, io h.ac, io h.bc⟩
  have ez := expand fr Z
  have ew := expand fr (q • W)
  have sZ := fr.norm_sq Z
  have sW := fr.norm_sq (q • W)
  rw [nZ] at sZ; rw [ns q2 nW] at sW
  have o : ⟪Z, q • W⟫_ℝ = 0 := by rw [real_inner_smul_right, zw, mul_zero]
  have sq_s : ∀ {s x : ℝ}, s ^ 2 = 1 → (s * x) ^ 2 = x ^ 2 := fun h => by rw [mul_pow, h, one_mul]
  have e : ∀ p, low4 X Y Z W p = low4 (s • X) (t • Y) Z (q • W) p := fun p => by
    simp only [low4, real_inner_smul_right, sq_s s2, sq_s t2, sq_s q2]
  simp only [e]
  have pos : Position ⟪Z, s • X⟫_ℝ ⟪Z, t • Y⟫_ℝ ⟪Z, r • K⟫_ℝ ⟪q • W, s • X⟫_ℝ ⟪q • W, t • Y⟫_ℝ ⟪q • W, r • K⟫_ℝ := by
    have oo := o
    rw [ez] at oo
    simp only [inner_add_left, real_inner_smul_left _ _ ⟪_, _⟫_ℝ] at oo
    rw [real_inner_comm (q • W) (r • K), real_inner_comm (q • W) (s • X), real_inner_comm (q • W) (t • Y)] at oo
    have c0 : 0 ≤ ⟪q • W, s • X⟫_ℝ := by simp only [real_inner_smul_left, real_inner_smul_right]; linarith
    refine ⟨by rwa [real_inner_smul_right], ?_, ?_, ?_, by rwa [real_inner_smul_right], by linarith, by linarith, by linarith⟩
    · simp only [real_inner_smul_right]
      exact (pow_le_pow_iff_left₀ t0 s0 two_ne_zero).1 (by rwa [sq_s t2, sq_s s2])
    · refine (pow_le_pow_iff_left₀ ?_ c0 two_ne_zero).1 ?_
      · rwa [real_inner_smul_right]
      · simp only [real_inner_smul_left, real_inner_smul_right, sq_s s2, sq_s q2]; exact h3
    · refine abs_le_of_sq_le_sq ?_ c0
      simp only [real_inner_smul_left, real_inner_smul_right, sq_s s2, sq_s q2, sq_s t2]; exact h2
  have := H _ _ _ _ _ _ pos _ _ _ fr
  rw [add_rotate] at ez ew
  rwa [← ez, ← ew] at this

variable {V : Type} {x : V → E} {C : Finset V}

lemma cos_un (p : E) (v : V) (hv : x v ≠ 0) : cosSq x p v = ⟪p, un (x v)⟫_ℝ ^ 2 / ‖p‖ ^ 2 := by
  have h2 := norm_ne_zero_iff.2 hv
  rcases eq_or_ne p 0 with rfl | hp
  · simp [cosSq]
  have h1 := norm_ne_zero_iff.2 hp
  simp only [cosSq, un, real_inner_smul_right]; field_simp

/-- **From four rays to an odd cycle.** -/
theorem of_positions (H : ∀ a b g c d f : ℝ, Position a b g c d f → Bound a b g c d f) (h0 : ∀ v ∈ C, x v ≠ 0) (hC : HasOddCycle x C) :
    ∫ p, leastOn x C p ∂dir ≤ basisMean := by
  obtain ⟨k, hk, y, hy, orth⟩ := hC
  let u : V → E := fun v => un (x v)
  have io : ∀ {v w}, ⟪x v, x w⟫_ℝ = 0 → ⟪u v, u w⟫_ℝ = 0 := fun h => inner_un h
  have sym : ∀ {v w : V}, ⟪x v, x w⟫_ℝ = 0 → ⟪x w, x v⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  have nu : ∀ v ∈ C, ‖u v‖ = 1 := fun v hv => norm_un (h0 v hv)
  have key : ∀ v ∈ C, ∀ v' ∈ C, ∀ w ∈ C, ∀ w' ∈ C, ⟪x v, x v'⟫_ℝ = 0 → ⟪x w, x w'⟫_ℝ = 0 → ⟪u w, u v'⟫_ℝ ^ 2 ≤ ⟪u w, u v⟫_ℝ ^ 2 →
      ⟪u w', u v'⟫_ℝ ^ 2 ≤ ⟪u w', u v⟫_ℝ ^ 2 → ∫ p, leastOn x C p ∂dir ≤ basisMean := by
    intro v hv v' hv' w hw w' hw' o o' l l'
    have fin : ∀ w ∈ C, ∀ w' ∈ C, ⟪x w, x w'⟫_ℝ = 0 → ⟪u w, u v'⟫_ℝ ^ 2 ≤ ⟪u w, u v⟫_ℝ ^ 2 →
      ⟪u w', u v'⟫_ℝ ^ 2 ≤ ⟪u w', u v⟫_ℝ ^ 2 → ⟪u w, u v⟫_ℝ ^ 2 ≤ ⟪u w', u v⟫_ℝ ^ 2 → ∫ p, leastOn x C p ∂dir ≤ basisMean := by
      intro w hw w' hw' o' l l' m
      refine le_trans ?_ (four_rays H (nu v hv) (nu v' hv') (nu w hw) (nu w' hw') (io o) (io o') l l' m)
      refine integral_mono_of_nonneg (.of_forall fun p => leastOn_nonneg C p) (((quad_sq _).min (quad_sq _)).min ((quad_sq _).min (quad_sq _))).bound
        (.of_forall fun p => ?_)
      have s : 0 ≤ ‖p‖ ^ 2 := by positivity
      have c : ∀ w ∈ C, leastOn x C p ≤ ⟪p, u w⟫_ℝ ^ 2 / ‖p‖ ^ 2 := fun w hw => (leastOn_le hw p).trans (cos_un p w (h0 w hw)).le
      show _ ≤ min (min _ _) (min _ _) / _
      rw [← min_div_div_right s, ← min_div_div_right s, ← min_div_div_right s]
      exact le_min (le_min (c v hv) (c v' hv')) (le_min (c w hw) (c w' hw'))
    rcases le_total (⟪u w, u v⟫_ℝ ^ 2) (⟪u w', u v⟫_ℝ ^ 2) with m | m
    · exact fin w hw w' hw' o' l l' m
    · exact fin w' hw' w hw (sym o') l' l m
  obtain ⟨i, hi⟩ := same_label hk fun i => decide (⟪u (y i), u (y 1)⟫_ℝ ^ 2 ≤ ⟪u (y i), u (y 0)⟫_ℝ ^ 2)
  have o01 : ⟪x (y 0), x (y 1)⟫_ℝ = 0 := by have := orth 0; rwa [zero_add] at this
  rw [decide_eq_decide] at hi
  by_cases l : ⟪u (y i), u (y 1)⟫_ℝ ^ 2 ≤ ⟪u (y i), u (y 0)⟫_ℝ ^ 2
  · exact key _ (hy 0) _ (hy 1) _ (hy i) _ (hy (i + 1)) o01 (orth i) l (hi.1 l)
  · exact key _ (hy 1) _ (hy 0) _ (hy i) _ (hy (i + 1)) (sym o01) (orth i) (le_of_not_ge l) (le_of_not_ge fun k => l (hi.2 k))

/-- An odd hole is an odd cycle of right angles. -/
lemma hole_cycle (h : IsOddHole (orthGraph x) C) : HasOddCycle x C := by
  obtain ⟨k, hk, odd, e, he⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  refine ⟨n + 2, odd, fun i => e i, fun i => (he _).2 ⟨i, rfl⟩, fun i => ?_⟩
  have : ∀ i : Fin (n + 2), (SimpleGraph.cycleGraph (n + 2)).Adj i (i + 1) := fun i => by
    rw [SimpleGraph.cycleGraph_adj]; right; abel
  exact (e.map_rel_iff.2 (this i)).2

end OddCycleMean
