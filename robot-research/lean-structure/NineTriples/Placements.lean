import NineTriples.Critical

/-! # Two exact placements of the graph (056ao, sections 3 and 4; 056ao2)

`v` is the root of one of the two quintics, `T` a polynomial in `v`; the coordinates are `(α, β √v, γ √T)` with `α, β, γ` in the field of `v`. -/

open scoped InnerProductSpace
open TriangleRules

namespace NineTriples

set_option maxRecDepth 100000

/-- One case: `v⁵ = r(v)`, `T = τ(v) / d`. -/
structure Case where
  r : Quint
  τ : Quint
  d : ℕ
  l : ℕ
  rows : List (List Quint)

def caseR : Case := ⟨⟨79, 39, -62, -62, -9⟩, ⟨3501, 11772, 5466, 980, 97⟩, 13168, lowR, rowsR⟩
def caseS : Case := ⟨⟨23, 3, -10, -26, -5⟩, ⟨331, 632, 942, 176, 39⟩, 1072, lowS, rowsS⟩

namespace Case

def entry (C : Case) (i : Fin 26) (j : ℕ) : Quint := (C.rows.getD i []).getD j ⟨0, 0, 0, 0, 0⟩

/-- `d` times the inner product. -/
def ip (C : Case) (i j : Fin 26) : Quint :=
  Quint.add (Quint.scale C.d (Quint.add (Quint.mul C.r (C.entry i 0) (C.entry j 0)) (Quint.shift C.r (Quint.mul C.r (C.entry i 1) (C.entry j 1)))))
    (Quint.mul C.r C.τ (Quint.mul C.r (C.entry i 2) (C.entry j 2)))

/-- The kernel computation: `T > 0`, and the inner product is 0 exactly for joined rays (`i = j` included). -/
def Good (C : Case) : Prop := 0 < C.d ∧ Quint.isPos C.l C.τ = true ∧
  ((List.finRange 26).all fun i => (List.finRange 26).all fun j =>
    if (nb i).testBit j then decide (C.ip i j = ⟨0, 0, 0, 0, 0⟩) else Quint.isNonzero C.l (C.ip i j)) = true

noncomputable def T (C : Case) (v : ℝ) : ℝ := C.τ.val v / C.d

/-- The 26 vectors. -/
noncomputable def ray (C : Case) (v : ℝ) (i : Fin 26) : E :=
  !₂[(C.entry i 0).val v, (C.entry i 1).val v * √v, (C.entry i 2).val v * √(C.T v)]

/-- `v` is the root in the interval. -/
structure IsRoot (C : Case) (v : ℝ) : Prop where
  root : v ^ 5 = C.r.val v
  lower : (C.l : ℝ) < Quint.N * v
  upper : Quint.N * v < C.l + 1

end Case

lemma ip_coord (u v : E) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real]; ring

variable {C : Case} {v : ℝ}

lemma Case.IsRoot.pos (h : C.IsRoot v) : 0 < v := by
  have n0 : (0 : ℝ) < (Quint.N : ℤ) := by exact_mod_cast (by decide : 0 < Quint.N)
  exact pos_of_mul_pos_right ((Nat.cast_nonneg C.l).trans_lt h.lower) n0.le

lemma Case.T_pos (hC : C.Good) (h : C.IsRoot v) : 0 < C.T v :=
  div_pos (Quint.val_pos h.lower h.upper hC.2.1) (by exact_mod_cast hC.1)

lemma Case.ip_spec (hC : C.Good) (h : C.IsRoot v) (i j : Fin 26) : (C.ip i j).val v = C.d * ⟪C.ray v i, C.ray v j⟫_ℝ := by
  have d0 : (C.d : ℝ) ≠ 0 := by exact_mod_cast hC.1.ne'
  have s1 := Real.mul_self_sqrt h.pos.le
  have s2 := Real.mul_self_sqrt (Case.T_pos hC h).le
  have e : C.τ.val v = C.d * C.T v := by rw [Case.T]; field_simp
  rw [ip_coord]
  simp only [Case.ip, Quint.val_add, Quint.val_scale, Quint.val_mul h.root, Quint.val_shift h.root, e, Case.ray, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_natCast]
  linear_combination -(C.d : ℝ) * (C.entry i 1).val v * (C.entry j 1).val v * s1 - (C.d : ℝ) * (C.entry i 2).val v * (C.entry j 2).val v * s2

/-- **The vectors are an exact placement of the graph.** -/
theorem Case.exact (hC : C.Good) (h : C.IsRoot v) : IsExact G26 (C.ray v) := by
  have d0 : (C.d : ℝ) ≠ 0 := by exact_mod_cast hC.1.ne'
  have orth : ∀ i j, ⟪C.ray v i, C.ray v j⟫_ℝ = 0 ↔ G26.Adj i j := by
    intro i j
    have t := List.all_eq_true.1 (List.all_eq_true.1 hC.2.2 i (List.mem_finRange i)) j (List.mem_finRange j)
    have s := Case.ip_spec hC h i j
    constructor
    · intro e
      by_contra hn
      have hn' : ¬(nb i).testBit j = true := hn
      rw [if_neg hn'] at t
      exact Quint.val_ne h.lower h.upper t (by rw [s, e, mul_zero])
    · intro a
      have a' : (nb i).testBit j = true := a
      rw [if_pos a'] at t
      rw [of_decide_eq_true t] at s
      have z : Quint.val v ⟨0, 0, 0, 0, 0⟩ = 0 := by simp [Quint.val]
      rw [z] at s
      exact (mul_eq_zero.1 s.symm).resolve_left d0
  refine ⟨fun i e => G26.loopless.irrefl i ((orth i i).1 (by rw [e, inner_zero_left])), fun i j hij r e => ?_, orth⟩
  have k : ∀ i j : Fin 26, i ≠ j → ∃ k, G26.Adj i k ∧ ¬G26.Adj j k := by decide +kernel
  obtain ⟨k, h1, h2⟩ := k i j hij
  exact h2 ((orth j k).1 (by rw [e, inner_smul_left, (orth i k).2 h1, mul_zero]))

theorem goodR : caseR.Good := ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem goodS : caseS.Good := ⟨by decide, by decide +kernel, by decide +kernel⟩

/-- A root in the interval, by the signs at its ends. -/
lemma exists_root (C : Case) (h : let l : ℤ := C.l; let N := Quint.N
    l ^ 5 < C.r.a * N ^ 5 + C.r.b * l * N ^ 4 + C.r.c * l ^ 2 * N ^ 3 + C.r.d * l ^ 3 * N ^ 2 + C.r.e * l ^ 4 * N ∧
    C.r.a * N ^ 5 + C.r.b * (l + 1) * N ^ 4 + C.r.c * (l + 1) ^ 2 * N ^ 3 + C.r.d * (l + 1) ^ 3 * N ^ 2 + C.r.e * (l + 1) ^ 4 * N < (l + 1) ^ 5) :
    ∃ v, C.IsRoot v := by
  have n0 : (0 : ℝ) < (Quint.N : ℤ) := by exact_mod_cast (by decide : 0 < Quint.N)
  obtain ⟨h1, h2⟩ := h
  have h1' : (C.l : ℝ) ^ 5 < C.r.a * Quint.N ^ 5 + C.r.b * C.l * Quint.N ^ 4 + C.r.c * C.l ^ 2 * Quint.N ^ 3 + C.r.d * C.l ^ 3 * Quint.N ^ 2 +
      C.r.e * C.l ^ 4 * Quint.N := by exact_mod_cast h1
  have h2' : C.r.a * Quint.N ^ 5 + C.r.b * (C.l + 1) * Quint.N ^ 4 + C.r.c * (C.l + 1) ^ 2 * Quint.N ^ 3 + C.r.d * (C.l + 1) ^ 3 * Quint.N ^ 2 +
      C.r.e * (C.l + 1) ^ 4 * Quint.N < ((C.l : ℝ) + 1) ^ 5 := by exact_mod_cast h2
  set N : ℝ := ((Quint.N : ℤ) : ℝ)
  let f : ℝ → ℝ := fun w => w ^ 5 - (C.r.a * N ^ 5 + C.r.b * w * N ^ 4 + C.r.c * w ^ 2 * N ^ 3 + C.r.d * w ^ 3 * N ^ 2 + C.r.e * w ^ 4 * N)
  have c : ContinuousOn f (Set.Icc (C.l : ℝ) (C.l + 1)) := by fun_prop
  obtain ⟨w, hw, e⟩ := intermediate_value_Ioo (by linarith) c (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨sub_neg.2 h1', sub_pos.2 h2'⟩)
  have e' : N * (w / N) = w := by field_simp
  refine ⟨w / N, ?_, by rw [e']; exact hw.1, by rw [e']; exact hw.2⟩
  have e : w ^ 5 - (C.r.a * N ^ 5 + C.r.b * w * N ^ 4 + C.r.c * w ^ 2 * N ^ 3 + C.r.d * w ^ 3 * N ^ 2 + C.r.e * w ^ 4 * N) = 0 := e
  simp only [Quint.val]
  field_simp
  linarith

theorem rootR : ∃ v, caseR.IsRoot v := exists_root _ (by decide +kernel)
theorem rootS : ∃ v, caseS.IsRoot v := exists_root _ (by decide +kernel)

end NineTriples
