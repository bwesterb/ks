import DyadicAngles.General
import Exchange.Examples

/-!
# Controls

* `star_one`: five rays with a colouring, for which exactly one pivot is exceptional, for `q = 2` and `q = 4` and every `O`
  over 2.  So "no colouring" is needed in the two bounds.
* `axes_none`: one base: no pivot is exceptional, and the first axis alone dominates; so "no colouring" is needed in `no_dominating`.
* `ck_seventeen`: the 31 rays of Conway and Kochen meet all hypotheses, and exactly 17 pivots are exceptional, for `q = 2` and
  `q = 4` and every `O` over 2 (the table of section 5 says 17).
* `ck_half`: for these rays one half is an integer polynomial in the local squared cosines, also without any three pivots.
* `f4_not_two`: the field with four elements has an element with `t² ≠ t`, so the two tests are different.
-/

open scoped InnerProductSpace
open TriangleRules Exchange.Examples

namespace DyadicAngles.Examples

/-- Five rays: a base and a second base with the same third ray. -/
def z5 (i : Fin 5) : ℤ × ℤ × ℤ := ![(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, -1, 0)] i

/-- The three axes. -/
def z3 (i : Fin 3) : ℤ × ℤ × ℤ := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] i

/-- The squared cosine of two integer vectors. -/
def cosq (p q : ℤ × ℤ × ℤ) : ℚ := (dot p q ^ 2 : ℤ) / (dot p p * dot q q : ℤ)

theorem sqCos_vec (p q : ℤ × ℤ × ℤ) : sqCos (vec p) (vec q) = (cosq p q : ℝ) := by
  unfold sqCos cosq
  rw [inner_vec, norm_vec, norm_vec]; push_cast; rfl

/-- A finite test for exceptional pivots of integer vectors. -/
def test {n : ℕ} (z : Fin n → ℤ × ℤ × ℤ) (v : Fin n) : Bool :=
  decide (∃ a, dot (z v) (z a) = 0 ∧ v ≠ a ∧ ∃ b, dot (z v) (z b) = 0 ∧ v ≠ b ∧ a ≠ b ∧ 2 ∣ (cosq (z a) (z b)).den)

theorem test_iff {O : ValuationSubring ℝ} (hO : OverTwo O) {n : ℕ} (z : Fin n → ℤ × ℤ × ℤ) (q : ℕ) (hq : q = 2 ∨ q = 4) :
    exceptional (fun i => vec (z i)) O q = {v | test z v = true} := by
  have adj : ∀ v a : Fin n, (orthGraph fun i => vec (z i)).Adj v a ↔ v ≠ a ∧ dot (z v) (z a) = 0 := fun v a => by
    rw [orthGraph_adj, inner_vec]; exact_mod_cast Iff.rfl
  have red : ∀ r : ℚ, Reduces O q (r : ℝ) ↔ ¬2 ∣ r.den := by
    intro r
    rcases hq with rfl | rfl
    · exact reduces_rat hO
    · refine ⟨fun h => rat_den hO h.1, fun h => ?_⟩
      obtain ⟨h1, h2⟩ := (reduces_rat hO).2 h
      exact ⟨h1, by rw [show 4 = 2 * 2 from rfl, pow_mul, h2, h2]⟩
  ext v
  simp only [exceptional, Set.mem_ofPred_eq, test, decide_eq_true_eq, adj, sqCos_vec, red, not_not]
  constructor
  · rintro ⟨a, b, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩; exact ⟨a, h2, h1, b, h4, h3, h5, h6⟩
  · rintro ⟨a, h2, h1, b, h4, h3, h5, h6⟩; exact ⟨a, b, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩

theorem count {O : ValuationSubring ℝ} (hO : OverTwo O) {n : ℕ} (z : Fin n → ℤ × ℤ × ℤ) (q : ℕ) (hq : q = 2 ∨ q = 4)
    {m : ℕ} (h : (Finset.univ.filter fun v => test z v = true).card = m) :
    (exceptional (fun i => vec (z i)) O q).encard = m := by
  rw [test_iff hO z q hq, ← h, ← Set.encard_coe_eq_coe_finsetCard]
  congr 1; ext v; simp

theorem colourable_of {n : ℕ} (z : Fin n → ℤ × ℤ × ℤ) (c : Finset (Fin n))
    (h1 : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → dot (z v) (z w) ≠ 0)
    (h2 : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → dot (z u) (z v) = 0 → dot (z u) (z w) = 0 → dot (z v) (z w) = 0 →
      u ∈ c ∨ v ∈ c ∨ w ∈ c) : ¬Uncolourable (fun i => vec (z i)) := by
  intro h
  obtain ⟨u, v, w, a1, a2, a3, b1, b2, b3, k1, k2, k3⟩ := h (c : Set (Fin n)) (by
    intro v hv w hw hne
    change ⟪vec (z v), vec (z w)⟫_ℝ ≠ 0
    rw [inner_vec]; exact_mod_cast h1 v hv w hw hne)
  change ⟪vec (z u), vec (z v)⟫_ℝ = 0 at b1
  change ⟪vec (z u), vec (z w)⟫_ℝ = 0 at b2
  change ⟪vec (z v), vec (z w)⟫_ℝ = 0 at b3
  rw [inner_vec] at b1 b2 b3
  rcases h2 u v w a1 a2 a3 (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast b3) with k | k | k
  · exact k1 k
  · exact k2 k
  · exact k3 k

/-- **A colourable set with exactly one exceptional pivot**, for every `O` over 2. -/
theorem star_one {O : ValuationSubring ℝ} (hO : OverTwo O) : ¬Uncolourable (fun i => vec (z5 i)) ∧
    (exceptional (fun i => vec (z5 i)) O 2).encard = 1 ∧ (exceptional (fun i => vec (z5 i)) O 4).encard = 1 :=
  ⟨colourable_of z5 {2} (by decide +kernel) (by decide +kernel), count hO z5 2 (Or.inl rfl) (by decide +kernel),
    count hO z5 4 (Or.inr rfl) (by decide +kernel)⟩

/-- **One base**: no exceptional pivot, and the first axis alone dominates. -/
theorem axes_none {O : ValuationSubring ℝ} (hO : OverTwo O) : ¬Uncolourable (fun i => vec (z3 i)) ∧
    exceptional (fun i => vec (z3 i)) O 2 = ∅ ∧ Dominates (orthGraph fun i => vec (z3 i)) {0} := by
  refine ⟨colourable_of z3 {2} (by decide +kernel) (by decide +kernel),
    Set.encard_eq_zero.1 (count hO z3 2 (Or.inl rfl) (m := 0) (by decide +kernel)), fun v => ?_⟩
  by_cases h : v = 0
  · exact Or.inl h
  · refine Or.inr ⟨0, rfl, h, ?_⟩
    change ⟪vec (z3 v), vec (z3 0)⟫_ℝ = 0
    rw [inner_vec]; exact_mod_cast (by decide +kernel : ∀ v : Fin 3, v ≠ 0 → dot (z3 v) (z3 0) = 0) v h

/-- **Conway and Kochen**: 31 rays without a colouring, exactly 17 exceptional pivots, for every `O` over 2. -/
theorem ck_seventeen {O : ValuationSubring ℝ} (hO : OverTwo O) : IsKS ck ∧ (exceptional ck O 2).encard = 17 ∧
    (exceptional ck O 4).encard = 17 :=
  ⟨ck_isKS, count hO z 2 (Or.inl rfl) (by decide +kernel), count hO z 4 (Or.inr rfl) (by decide +kernel)⟩

/-- **Formula (3) for Conway and Kochen**, without the angles at any three pivots. -/
theorem ck_half {D : Set (Fin 31)} (hD : D.encard ≤ 3) : (1 / 2 : ℝ) ∈ localRing ck D :=
  rational_half ck_isKS (fun a b => ⟨cosq (z a) (z b), (sqCos_vec _ _).symm⟩) hD

theorem f4_not_two : (∃ t : F4, t ^ 2 ≠ t) ∧ ∀ t : F4, t ^ 4 = t := by decide

end DyadicAngles.Examples
