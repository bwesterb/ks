import Fields.Statement

/-! # Whole-number rays modulo 4

The class of a ray is coded by a number below 64.  Each number `m` below is a set of classes
(bit `c` of `m`): no two orthogonal classes, and it meets every base except those of one type. -/

namespace Fields

open TriangleRules
open scoped InnerProductSpace

def orth4 (a b : ℕ) : Bool :=
  (a % 4 * (b % 4) + a / 4 % 4 * (b / 4 % 4) + a / 16 * (b / 16)) % 4 == 0

def wt (a : ℕ) : ℕ := a % 2 + a / 4 % 2 + a / 16 % 2

def pairs (P : ℕ → ℕ → Bool) : Bool := (List.range 64).all fun a => (List.range 64).all fun b =>
  wt a == 0 || wt b == 0 || !orth4 a b || P a b

def bases (P : ℕ → ℕ → ℕ → Bool) : Bool := pairs fun a b => (List.range 64).all fun c =>
  wt c == 0 || !orth4 a c || !orth4 b c || P a b c

/-- `m` colours everything except the bases with `s` odd coordinates in all. -/
def good (m s : ℕ) : Bool := pairs (fun a b => !(m.testBit a && m.testBit b)) &&
  bases fun a b c => m.testBit a || m.testBit b || m.testBit c || wt a + wt b + wt c == s

theorem good3 : good 6343460950117613600 3 = true := by decide +kernel
theorem good5 : good 11863607321162942986 5 = true := by decide +kernel
theorem good7 : good 578864465144089130 7 = true := by decide +kernel

theorem types : bases (fun a b c =>
    (wt a == 1 && wt b == 1 && wt c == 1) || (wt a == 1 && wt b == 2 && wt c == 2) ||
    (wt a == 2 && wt b == 1 && wt c == 2) || (wt a == 2 && wt b == 2 && wt c == 1) ||
    (wt a == 2 && wt b == 2 && wt c == 3) || (wt a == 2 && wt b == 3 && wt c == 2) ||
    (wt a == 3 && wt b == 2 && wt c == 2)) = true := by decide +kernel

/-- The class of `z`. -/
def cls (z : Fin 3 → ℤ) : ℕ := (z 0 % 4).toNat + 4 * (z 1 % 4).toNat + 16 * (z 2 % 4).toNat

theorem digits (z : Fin 3 → ℤ) : cls z % 4 = (z 0 % 4).toNat ∧ cls z / 4 % 4 = (z 1 % 4).toNat ∧
    cls z / 16 = (z 2 % 4).toNat ∧ cls z < 64 := by
  unfold cls; omega

theorem wt_cls (z : Fin 3 → ℤ) : wt (cls z) = oddCount z := by
  unfold wt cls oddCount; omega

theorem oddCount_ne {z : Fin 3 → ℤ} (h : ∃ i, Odd (z i)) : oddCount z ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  rw [Int.odd_iff] at hi
  unfold oddCount
  fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hi <;> omega

theorem orth_cls {u v : Fin 3 → ℤ} (h : ∑ i, u i * v i = 0) : orth4 (cls u) (cls v) = true := by
  obtain ⟨a0, a1, a2, -⟩ := digits u
  obtain ⟨b0, b1, b2, -⟩ := digits v
  unfold orth4
  rw [a0, a1, a2, b0, b1, b2, beq_iff_eq]
  rw [Fin.sum_univ_three] at h
  zify
  have e : ∀ x : ℤ, ((x % 4).toNat : ℤ) = x % 4 := fun x => by omega
  simp only [e]
  rw [Int.emod_emod_of_dvd _ (dvd_refl 4) |>.symm]
  have : (u 0 % 4 * (v 0 % 4) + u 1 % 4 * (v 1 % 4) + u 2 % 4 * (v 2 % 4)) ≡
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 [ZMOD 4] :=
    ((Int.mod_modEq _ _).mul (Int.mod_modEq _ _)).add ((Int.mod_modEq _ _).mul (Int.mod_modEq _ _))
      |>.add ((Int.mod_modEq _ _).mul (Int.mod_modEq _ _))
  rw [h] at this
  simpa using Int.modEq_zero_iff_dvd.1 this

theorem pairs_spec {P : ℕ → ℕ → Bool} (h : pairs P = true) {a b : ℕ} (ha : a < 64) (hb : b < 64)
    (ha' : wt a ≠ 0) (hb' : wt b ≠ 0) (ho : orth4 a b = true) : P a b = true := by
  have := List.all_eq_true.1 (List.all_eq_true.1 h a (List.mem_range.2 ha)) b (List.mem_range.2 hb)
  simpa [ha', hb', ho] using this

theorem bases_spec {P : ℕ → ℕ → ℕ → Bool} (h : bases P = true) {a b c : ℕ} (ha : a < 64)
    (hb : b < 64) (hc : c < 64) (ha' : wt a ≠ 0) (hb' : wt b ≠ 0) (hc' : wt c ≠ 0)
    (h1 : orth4 a b = true) (h2 : orth4 a c = true) (h3 : orth4 b c = true) : P a b c = true := by
  have := List.all_eq_true.1 (pairs_spec h ha hb ha' hb' h1) c (List.mem_range.2 hc)
  simpa [hc', h2, h3] using this

variable {V : Type}

/-- A system whose right angles are those of whole-number rays has bases of all three types. -/
theorem three_types {x : V → E} (hx : IsKS x) (z : V → Fin 3 → ℤ) (hz : ∀ v, ∃ i, Odd (z v i))
    (ho : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → ∑ i, z u i * z v i = 0) (m s : ℕ) (hm : good m s = true) :
    ∃ u v w, ⟪x u, x v⟫_ℝ = 0 ∧ ⟪x u, x w⟫_ℝ = 0 ∧ ⟪x v, x w⟫_ℝ = 0 ∧
      oddCount (z u) + oddCount (z v) + oddCount (z w) = s := by
  obtain ⟨hp, hb⟩ := Bool.and_eq_true_iff.1 hm
  have hw : ∀ v, wt (cls (z v)) ≠ 0 := fun v => by rw [wt_cls]; exact oddCount_ne (hz v)
  have hl : ∀ v, cls (z v) < 64 := fun v => (digits (z v)).2.2.2
  obtain ⟨u, v, w, -, -, -, h1, h2, h3, hu, hv, hw'⟩ :=
    hx.uncolourable {v | m.testBit (cls (z v)) = true} (by
      intro u hu v hv _ h
      have := pairs_spec hp (hl u) (hl v) (hw u) (hw v) (orth_cls (ho u v h))
      simp only [Set.mem_ofPred_eq] at hu hv
      rw [hu, hv] at this; simp at this)
  refine ⟨u, v, w, h1, h2, h3, ?_⟩
  have := bases_spec hb (hl u) (hl v) (hl w) (hw u) (hw v) (hw w) (orth_cls (ho u v h1))
    (orth_cls (ho u w h2)) (orth_cls (ho v w h3))
  simp only [Set.mem_ofPred_eq, Bool.not_eq_true] at hu hv hw'
  rw [hu, hv, hw'] at this
  simpa [wt_cls] using this

/-- The three types, with the weights in order. -/
theorem weights {x : V → E} (hx : IsKS x) (z : V → Fin 3 → ℤ) (hz : ∀ v, ∃ i, Odd (z v i))
    (ho : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → ∑ i, z u i * z v i = 0) :
    ∀ t ∈ [(1, 1, 1), (1, 2, 2), (3, 2, 2)], ∃ u v w,
      ⟪x u, x v⟫_ℝ = 0 ∧ ⟪x u, x w⟫_ℝ = 0 ∧ ⟪x v, x w⟫_ℝ = 0 ∧
      oddCount (z u) = t.1 ∧ oddCount (z v) = t.2.1 ∧ oddCount (z w) = t.2.2 := by
  have hw : ∀ v, wt (cls (z v)) ≠ 0 := fun v => by rw [wt_cls]; exact oddCount_ne (hz v)
  have hl : ∀ v, cls (z v) < 64 := fun v => (digits (z v)).2.2.2
  have key : ∀ m a b, good m (a + 2 * b) = true → (a, b) ∈ [(1, 1), (1, 2), (3, 2)] → ∃ u v w,
      ⟪x u, x v⟫_ℝ = 0 ∧ ⟪x u, x w⟫_ℝ = 0 ∧ ⟪x v, x w⟫_ℝ = 0 ∧
      oddCount (z u) = a ∧ oddCount (z v) = b ∧ oddCount (z w) = b := by
    intro m a b hm hab
    obtain ⟨u, v, w, h1, h2, h3, h4⟩ := three_types hx z hz ho m _ hm
    have h5 := bases_spec types (hl u) (hl v) (hl w) (hw u) (hw v) (hw w) (orth_cls (ho u v h1))
      (orth_cls (ho u w h2)) (orth_cls (ho v w h3))
    simp only [wt_cls, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h5
    have h1' : ⟪x v, x u⟫_ℝ = 0 := by rwa [real_inner_comm]
    have h2' : ⟪x w, x u⟫_ℝ = 0 := by rwa [real_inner_comm]
    have h3' : ⟪x w, x v⟫_ℝ = 0 := by rwa [real_inner_comm]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hab
    have : (oddCount (z u) = a ∧ oddCount (z v) = b ∧ oddCount (z w) = b) ∨
        (oddCount (z v) = a ∧ oddCount (z u) = b ∧ oddCount (z w) = b) ∨
        (oddCount (z w) = a ∧ oddCount (z u) = b ∧ oddCount (z v) = b) := by omega
    rcases this with h | h | h
    · exact ⟨u, v, w, h1, h2, h3, h⟩
    · exact ⟨v, u, w, h1', h3, h2, h⟩
    · exact ⟨w, u, v, h2', h3', h1, h⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact key _ 1 1 good3 (by simp)
  · exact key _ 1 2 good5 (by simp)
  · exact key _ 3 2 good7 (by simp)

end Fields
