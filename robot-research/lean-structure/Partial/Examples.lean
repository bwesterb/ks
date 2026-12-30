import Partial.Sharper
import Mathlib.Analysis.Convex.Combination

/-! Controls for the cut: 014's example (pairs of rings are not enough) and how small the coefficient can be. -/

open scoped InnerProductSpace

namespace Partial

open TriangleRules Pentagon

/-- Diagonals of two rings that agree in the diagonal `0` of the first and `i` of the second. -/
def matched (i : Fin 5) : Set ((Fin 5 → ℝ) × (Fin 5 → ℝ)) :=
  {p | ∃ a b, IsRing a ∧ IsRing b ∧ diag a = p.1 ∧ diag b = p.2 ∧ p.1 0 = p.2 i}

/-- **014, the exact example.**  Numbers `x` for the outer rings and `y` for the middle one that belong to the
convex hull of matched pairs for both pairs of rings, but break the cut, whatever the coefficient `K` is. -/
def PairsNotEnough : Prop := ∃ x y : Fin 5 → ℝ,
  (x, y) ∈ convexHull ℝ (matched 0) ∧ (x, y) ∈ convexHull ℝ (matched 1) ∧
  x 0 = y 0 ∧ x 0 = y 1 ∧ ∀ K : ℝ, 2 * wt y 3 + K * (T x + T x) < 5 * defect y

/-- The coefficient cannot be below `0.92` (the exact limit is about `0.931`), even for rings of
five different rays. -/
def CoefficientBound : Prop := ∃ a b, IsRing a ∧ Distinct a ∧ IsRing b ∧ Distinct b ∧
  diag a 0 = diag b 0 ∧ diag a 0 = diag b 1 ∧
  2 * wt (diag b) 3 + 92 / 100 * (T (diag a) + T (diag a)) < 5 * defect (diag b)

/-- the folded ring at vertex 0 -/
theorem fold0 : ∃ r, IsRing r ∧ diag r = ![0, 0, 1, 1, 0] := by
  refine ⟨![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[0, 1, 0], !₂[0, 0, 1] ], ⟨?_, ?_⟩, ?_⟩
  · intro i h
    have h0 := congrArg (fun v : E => v 0) h
    have h1 := congrArg (fun v : E => v 1) h
    have h2 := congrArg (fun v : E => v 2) h
    fin_cases i <;> simp at h0 h1 h2
  · intro i; rw [inner_eq]; fin_cases i <;> simp
  · funext i; unfold diag; rw [csq_coord]; fin_cases i <;> simp

theorem turn {r : Fin 5 → E} (h : IsRing r) (k : Fin 5) :
    IsRing (fun i => r (k + i)) ∧ diag (fun i => r (k + i)) = rot k (diag r) :=
  ⟨⟨fun _ => h.ne_zero _, fun i => by have := h.orth (k + i); rwa [add_assoc] at this⟩, by
    funext i; simp only [diag, rot, add_assoc]⟩

/-- `fold k`: the folded ring at vertex `k`, `w k = 1`. -/
theorem fold (k : Fin 5) : ∃ r, IsRing r ∧ diag r = fun i => if i = k + 2 ∨ i = k + 3 then 1 else 0 := by
  obtain ⟨r, h, e⟩ := fold0
  refine ⟨_, (turn h (-k)).1, ?_⟩
  rw [(turn h (-k)).2, e]
  funext i
  fin_cases k <;> fin_cases i <;> simp [rot] <;> rfl

theorem pairsNotEnough : PairsNotEnough := by
  obtain ⟨p, hp, -, ep⟩ := exists_ring (p := 1) (q := 2) (by norm_num) (by norm_num)
  obtain ⟨q, hq, -, eq⟩ := exists_ring (p := 2) (q := 1) (by norm_num) (by norm_num)
  obtain ⟨f0, h0, e0⟩ := fold 0
  obtain ⟨f1, h1, e1⟩ := fold 1
  obtain ⟨f2, h2, e2⟩ := fold 2
  obtain ⟨f4, h4, e4⟩ := fold 4
  have mix : ∀ (S : Set ((Fin 5 → ℝ) × (Fin 5 → ℝ))) (a b c), a ∈ S → b ∈ S → c ∈ S →
      (12 / 15 : ℝ) • a + (1 / 15 : ℝ) • b + (2 / 15 : ℝ) • c ∈ convexHull ℝ S := by
    intro S a b c ha hb hc
    have H := convex_convexHull ℝ S
    have := H (subset_convexHull ℝ S ha) (H (subset_convexHull ℝ S hb) (subset_convexHull ℝ S hc)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 12 / 15) (by norm_num : (0 : ℝ) ≤ 3 / 15) (by norm_num)
    convert this using 1
    module
  refine ⟨![6 / 15, 4 / 15, 3 / 15, 7 / 15, 9 / 15], ![6 / 15, 6 / 15, 6 / 15, 5 / 15, 6 / 15], ?_, ?_,
    rfl, rfl, fun K => ?_⟩
  · convert mix (matched 0) (diag p, diag p) (diag f1, diag f0) (diag f1, diag f4)
      ⟨p, p, hp, hp, rfl, rfl, rfl⟩ ⟨f1, f0, h1, h0, rfl, rfl, by simp [e0, e1]⟩
      ⟨f1, f4, h1, h4, rfl, rfl, by simp [e4, e1]⟩ using 1
    rw [ep, e0, e1, e4]
    ext i <;> fin_cases i <;> simp [pt, surf] <;> norm_num [Fin.ext_iff]
  · convert mix (matched 1) (diag p, diag q) (diag f1, diag f1) (diag f1, diag f2)
      ⟨p, q, hp, hq, rfl, rfl, by rw [ep, eq]; norm_num [pt, surf]⟩
      ⟨f1, f1, h1, h1, rfl, rfl, by simp [e1]⟩
      ⟨f1, f2, h1, h2, rfl, rfl, by simp [e2, e1]⟩ using 1
    rw [ep, eq, e1, e2]
    ext i <;> fin_cases i <;> simp [pt, surf] <;> norm_num [Fin.ext_iff]
  · simp only [T, wt0, wt2, wt3, defect_eq]
    simp only [Matrix.cons_val]
    ring_nf; norm_num

theorem coefficientBound : CoefficientBound := by
  obtain ⟨a, ha, da, ea⟩ := exists_ring (p := 9 / 7) (q := 15 / 7) (by norm_num) (by norm_num)
  obtain ⟨b, hb, db, eb⟩ := exists_ring (p := 9 / 7) (q := 9 / 7) (by norm_num) (by norm_num)
  refine ⟨a, b, ha, da, hb, db, by rw [ea, eb]; rfl, by rw [ea, eb]; rfl, ?_⟩
  rw [ea, eb]
  simp only [T, wt0, wt2, wt3, defect_eq, pt, surf]
  simp only [Matrix.cons_val]
  norm_num

end Partial
