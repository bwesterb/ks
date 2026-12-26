import Sines.Sound

/-! A second, simpler kind of certificate, used only for the four graphs of order 26 that have
no certificate of products of sines.  Fix a ray `w`.  In every base the squared cosines with
`w` add up to 1.  If `P` and `N` are lists of bases, `N` longer than `P`, and every ray not
joined to `w` occurs in `P` at least as often as in `N`, then
`|N| = ∑_N cos² ≤ ∑_P cos² = |P|`, a contradiction. -/

open scoped InnerProductSpace
open InnerProductGeometry

namespace Sines

structure BaseCert where
  w : ℕ
  P : List (ℕ × ℕ × ℕ)
  N : List (ℕ × ℕ × ℕ)

def flat : List (ℕ × ℕ × ℕ) → List ℕ
  | [] => []
  | (a, b, c) :: l => a :: b :: c :: flat l

def basesOK (A : ℕ) (l : List (ℕ × ℕ × ℕ)) : Bool :=
  l.all fun (a, b, c) => adj A a b && (adj A a c && adj A b c)

def checkBases (n : ℕ) (edges : List (ℕ × ℕ)) (C : BaseCert) : Bool :=
  Nat.ble n 32 &&
  (edges.all (fun e => Nat.blt e.1 n && Nat.blt e.2 n) &&
  (Nat.blt C.w n &&
  (basesOK (mask edges) C.P &&
  (basesOK (mask edges) C.N &&
  (Nat.blt C.P.length C.N.length &&
  ((flat C.N).filter fun x => !adj (mask edges) C.w x).all fun x =>
    Nat.ble (((flat C.N).filter fun x => !adj (mask edges) C.w x).count x)
      ((flat C.P).count x))))))

/-- In a base the squared cosines with any ray add up to 1. -/
theorem sum_cosSq_base {w a b c : E} (hw : w ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h1 : ⟪a, b⟫_ℝ = 0) (h2 : ⟪a, c⟫_ℝ = 0) (h3 : ⟪b, c⟫_ℝ = 0) :
    Real.cos (angle w a) ^ 2 + Real.cos (angle w b) ^ 2 + Real.cos (angle w c) ^ 2 = 1 := by
  have hon : Orthonormal ℝ ![‖a‖⁻¹ • a, ‖b‖⁻¹ • b, ‖c‖⁻¹ • c] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [norm_smul, ha, hb, hc]
    · have h1' := real_inner_comm a b ▸ h1
      have h2' := real_inner_comm a c ▸ h2
      have h3' := real_inner_comm b c ▸ h3
      fin_cases i <;> fin_cases j <;>
        simp_all [real_inner_smul_left, real_inner_smul_right]
  let B := (basisOfOrthonormalOfCardEqFinrank hon (by simp)).toOrthonormalBasis (by simpa using hon)
  have hs := B.sum_sq_inner_left w
  have hB : ∀ i, B i = ![‖a‖⁻¹ • a, ‖b‖⁻¹ • b, ‖c‖⁻¹ • c] i := by intro i; simp [B]
  have nz := norm_ne_zero_iff.2 hw
  simp only [Fin.sum_univ_three, hB] at hs
  simp [real_inner_smul_right] at hs
  simp only [cos_angle, div_pow, mul_pow]
  field_simp
  field_simp at hs
  linarith

theorem flat_sum (y : ℕ → ℝ) {A : ℕ} (l : List (ℕ × ℕ × ℕ)) (h : basesOK A l = true)
    (hy : ∀ a b c, adj A a b = true → adj A a c = true → adj A b c = true → y a + y b + y c = 1) :
    ((flat l).map y).sum = l.length := by
  induction l with
  | nil => simp [flat]
  | cons e l ih =>
    obtain ⟨a, b, c⟩ := e
    simp only [basesOK, List.all_cons, Bool.and_eq_true] at h
    have := hy a b c h.1.1 h.1.2.1 h.1.2.2
    have := ih h.2
    simp only [flat, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem sum_filter (y : ℕ → ℝ) (p : ℕ → Bool) (l : List ℕ) (h : ∀ x, p x = false → y x = 0) :
    ((l.filter p).map y).sum = (l.map y).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ha : p a
    · simp [ha, ih, h a ha]
    · simp [ha, ih]

theorem not_embeddable_of_checkBases (G : Graph) (C : BaseCert)
    (h : checkBases G.n G.edges C = true) : ¬ Embeddable G := by
  rintro ⟨x, hx⟩
  simp only [checkBases, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨hn, he, hw, hP, hN, hlen, hcount⟩ := h
  have c := ctx_of_embedding hn he hx
  set A := mask G.edges
  let y : ℕ → ℝ := fun i => Real.cos (angle (x C.w) (x i)) ^ 2
  have hy : ∀ a b d, adj A a b = true → adj A a d = true → adj A b d = true →
      y a + y b + y d = 1 := by
    intro a b d h1 h2 h3
    obtain ⟨ha, hb, o1⟩ := c.adj _ _ h1
    obtain ⟨-, hd, o2⟩ := c.adj _ _ h2
    obtain ⟨-, -, o3⟩ := c.adj _ _ h3
    exact sum_cosSq_base (c.ne _ hw) (c.ne _ ha) (c.ne _ hb) (c.ne _ hd) o1 o2 o3
  have eP := flat_sum y C.P hP hy
  have eN := flat_sum y C.N hN hy
  rw [← sum_filter y (fun x => !adj A C.w x)] at eN
  swap
  · intro i hi
    have := (c.adj C.w i (by simpa using hi)).2.2
    simp [y, (inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 this]
  have hsub : List.Subperm ((flat C.N).filter fun x => !adj A C.w x) (flat C.P) := by
    rw [List.subperm_ext_iff]
    intro i hi
    exact Nat.le_of_ble_eq_true (List.all_eq_true.1 hcount i hi)
  obtain ⟨l, hl, hl'⟩ := hsub
  have h1 := (hl.map y).sum_eq
  have h2 : (l.map y).sum ≤ ((flat C.P).map y).sum :=
    (hl'.map y).sum_le_sum (by
      intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact sq_nonneg _)
  have h3 : (C.P.length : ℝ) < C.N.length := by exact_mod_cast hlen
  linarith

end Sines
