import SharedInteriors.Main
import AlternatingPaths.Examples

/-! Whole coordinates: from a checked list to six exact lengths (used in `Examples.lean`). -/

open scoped InnerProductSpace
open TriangleRules AlternatingPaths

namespace SharedInteriors

variable {n : ℕ}

/-- The first unit vectors, as axes of the frame. -/
noncomputable abbrev e₁ : E := unit (1, 0, 0)
/-- second axis -/
noncomputable abbrev e₂ : E := unit (0, 1, 0)
/-- third axis -/
noncomputable abbrev e₃ : E := unit (0, 0, 1)

/-- All hypotheses of `shared_interiors` hold for the rays `L` (whole coordinates, different lines), the required
bases `T` and the standard frame; `p` names the rays of the four interior bases, which are in `T`. -/
structure Family (L : List Z3) (T : List (Fin n × Fin n × Fin n)) (p : Fin 4 → Fin 4 → Fin n) : Prop where
  realizes : Realizes (rays L n) (toT T)
  uncolourable : VectorUncolourable (rays L n) (toT T)
  frame : IsFrame e₁ e₂ e₃
  not_required : ∀ t ∈ toT T, ∃ v ∈ t, ¬OnAxis e₁ e₂ e₃ (rays L n v)
  four : (interiorBases (rays L n) (toT T) e₁ e₂ e₃).ncard = 4
  distinct : ∀ v w : Fin n, v ≠ w → ∀ r : ℝ, rays L n w ≠ r • rays L n v
  quad : IsQuad (rays L n) e₁ e₂ e₃ p
  listed : ∀ i, ({p i (i + 1), p i (i + 2), p i (i + 3)} : Finset (Fin n)) ∈ toT T

theorem distinct_of {L : List Z3} (key : ∀ v w : Fin n, v ≠ w → dotZ (ray L v) (ray L w) * dotZ (ray L v) (ray L w) ≠
    dotZ (ray L v) (ray L v) * dotZ (ray L w) (ray L w)) :
    ∀ v w : Fin n, v ≠ w → ∀ r : ℝ, rays L n w ≠ r • rays L n v := by
  intro v w vw r e
  apply key v w vw
  have e1 : (dotZ (ray L v) (ray L w) : ℝ) = r * dotZ (ray L v) (ray L v) := by
    rw [← inner_toE, ← inner_toE]; change ⟪_, rays L n w⟫_ℝ = _; rw [e, real_inner_smul_right]; rfl
  have e2 : (dotZ (ray L w) (ray L w) : ℝ) = r * (r * dotZ (ray L v) (ray L v)) := by
    rw [← inner_toE, ← inner_toE]; change ⟪rays L n w, rays L n w⟫_ℝ = _
    rw [e, real_inner_smul_right, real_inner_smul_left]; rfl
  have : ((dotZ (ray L v) (ray L w) * dotZ (ray L v) (ray L w) : ℤ) : ℝ) =
      ((dotZ (ray L v) (ray L v) * dotZ (ray L w) (ray L w) : ℤ) : ℝ) := by
    push_cast; rw [e1, e2]; ring
  exact_mod_cast this

/-- The six pairs, numbered. -/
def pr : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Paths whose lengths add up to a proved lower bound for the sum are shortest paths. -/
theorem exact_lengths {L : List Z3} {p : Fin 4 → Fin 4 → Fin n} {W : Fin 6 → List (Fin n)}
    (hW : ∀ m, isWalk (adjZ L (1, 0, 0) (0, 1, 0) (0, 0, 1) (pr m).1 (pr m).2) (p (pr m).1 (pr m).2) (p (pr m).2 (pr m).1)
      (W m) = true)
    (low : (((W 0).length + (W 1).length + (W 2).length + (W 3).length + (W 4).length + (W 5).length : ℕ) : ℕ∞) ≤
      ∑ e ∈ pairs, len (rays L n) e₁ e₂ e₃ p e.1 e.2) :
    ∀ m, len (rays L n) e₁ e₂ e₃ p (pr m).1 (pr m).2 = (W m).length := by
  have up : ∀ m, ∃ k : ℕ, len (rays L n) e₁ e₂ e₃ p (pr m).1 (pr m).2 = k ∧ k ≤ (W m).length := by
    intro m
    obtain ⟨r, d⟩ := reachable_of_walk std_frame (hW m)
    exact ⟨_, r.coe_dist_eq_edist.symm, d⟩
  choose k hk hl using up
  rw [sum_pairs] at low
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3; have h4 := hk 4; have h5 := hk 5
  simp only [pr, Matrix.cons_val, Fin.isValue] at h0 h1 h2 h3 h4 h5
  rw [h0, h1, h2, h3, h4, h5] at low
  have low' : (W 0).length + (W 1).length + (W 2).length + (W 3).length + (W 4).length + (W 5).length ≤
      k 0 + (k 1 + (k 2 + (k 3 + (k 4 + k 5)))) := by exact_mod_cast low
  have a0 := hl 0; have a1 := hl 1; have a2 := hl 2; have a3 := hl 3; have a4 := hl 4; have a5 := hl 5
  intro m
  rw [hk m]
  congr 1
  fin_cases m <;> simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] <;> omega

/-- One ray in two bases. -/
theorem shareAt_of_eq {V : Type*} {x : V → E} {p : Fin 4 → Fin 4 → V} {i j k : Fin 4}
    (h : k ≠ i ∧ k ≠ j ∧ p i k = p j k) : ShareAt x p i j k :=
  ⟨h.1, h.2.1, by rw [h.2.2]; exact SameLine.refl _⟩

end SharedInteriors
