import StarsAndBases.Main
import ThreeBases.Sharp

/-! # The eleven bases of 091n, sections 1 and 2, as a table -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles StarsAndBases ThreeBases

namespace FiveFurther

/-- `(p, q)` stands for the number `p + q τ`, `τ = -4 + √19`. -/
abbrev Num := ℤ × ℤ
/-- Three coordinates. -/
abbrev Vec := Num × Num × Num

/-- The product of two numbers, by `τ² = 3 - 8τ`. -/
def mul (a b : Num) : Num := (a.1 * b.1 + 3 * (a.2 * b.2), a.1 * b.2 + a.2 * b.1 - 8 * (a.2 * b.2))

/-- The inner product. -/
def ip (v w : Vec) : Num := mul v.1 w.1 + mul v.2.1 w.2.1 + mul v.2.2 w.2.2

/-- An integer vector. -/
def z (a b c : ℤ) : Vec := ((a, 0), (b, 0), (c, 0))

noncomputable def τ : ℝ := -4 + √19
noncomputable def val (a : Num) : ℝ := a.1 + a.2 * τ
noncomputable def toE (v : Vec) : E := !₂[val v.1, val v.2.1, val v.2.2]
/-- The ray of a vector of the table. -/
noncomputable def ray (v : Vec) : E := nz (toE v)

theorem τ_sq : τ ^ 2 + 8 * τ = 3 := by
  have := Real.sq_sqrt (show (0:ℝ) ≤ 19 by norm_num)
  unfold τ; linear_combination this

theorem val_mul (a b : Num) : val (mul a b) = val a * val b := by
  unfold val mul; push_cast; linear_combination -(a.2 * b.2 : ℝ) * τ_sq

theorem val_add (a b : Num) : val (a + b) = val a + val b := by
  unfold val; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem val_zero {a : Num} : val a = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h]; simp [val]⟩
  have irr : Irrational (√(19 : ℕ)) := Nat.Prime.irrational_sqrt (by norm_num)
  have q0 : a.2 = 0 := by
    by_contra q
    have q' : (a.2 : ℝ) ≠ 0 := by exact_mod_cast q
    refine irr ⟨4 - a.1 / a.2, ?_⟩
    push_cast
    unfold val τ at h
    field_simp
    linear_combination -h
  have : (a.1 : ℝ) = 0 := by unfold val at h; rw [q0] at h; simpa using h
  exact Prod.ext (by exact_mod_cast this) q0

theorem toE_inner (v w : Vec) : ⟪toE v, toE w⟫_ℝ = val (ip v w) := by
  unfold toE ip; rw [in3, val_add, val_add, val_mul, val_mul, val_mul]

theorem toE_ne {v : Vec} (h : v ≠ 0) : toE v ≠ 0 := fun e => by
  have c := fun i : Fin 3 => congrArg (fun u : E => u i) e
  have c0 := c 0; have c1 := c 1; have c2 := c 2
  simp only [toE, PiLp.zero_apply] at c0 c1 c2
  exact h (Prod.ext (val_zero.1 c0) (Prod.ext (val_zero.1 c1) (val_zero.1 c2)))

/-- **Right angles are read off the table.** -/
theorem ray_zero {v w : Vec} (hv : v ≠ 0) (hw : w ≠ 0) : ⟪ray v, ray w⟫_ℝ = 0 ↔ ip v w = 0 := by
  rw [← val_zero, ← toE_inner]
  have a := norm_ne_zero_iff.2 (toE_ne hv); have b := norm_ne_zero_iff.2 (toE_ne hw)
  unfold ray nz
  rw [real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero]
  simp [a, b]

theorem ray_norm {v : Vec} (hv : v ≠ 0) : ‖ray v‖ = 1 := norm_nz (toE_ne hv)

/-- The eleven bases that miss `X`: three at `A`, three at `B` (the centre is slot 0), the four bases `F(s,t) = P, Q, R` and the fifth base of section 2. -/
def T : Fin 11 → Fin 3 → Vec := ![
  ![z 0 1 0, z 1 0 1, z (-1) 0 1], ![z 0 1 0, z 2 0 1, z (-1) 0 2], ![z 0 1 0, z (-2) 0 1, z 1 0 2],
  ![z 1 0 0, z 0 1 1, z 0 (-1) 1], ![z 1 0 0, z 0 2 1, z 0 (-1) 2], ![z 1 0 0, z 0 (-2) 1, z 0 1 2],
  ![z (-2) 1 2, z 1 (-2) 2, z 2 2 1], ![z (-2) (-1) 2, z 1 2 2, z 2 (-2) 1], ![z 2 1 2, z (-1) (-2) 2, z (-2) 2 1], ![z 2 (-1) 2, z (-1) 2 2, z (-2) (-2) 1],
  ![((1, 0), (0, 1), (-2, 0)), ((0, 1), (3, 0), (0, 2)), ((4, 1), (-1, 0), (2, 0))]]

theorem T_ne : ∀ k i, T k i ≠ 0 := by decide

/-- The bases of section 1. -/
noncomputable def old (k : Fin 10) (i : Fin 3) : E := ray (T k.castSucc i)
/-- The bases of section 2. -/
noncomputable def all (k : Fin 11) (i : Fin 3) : E := ray (T k i)
/-- The ray `X`. -/
noncomputable def X : E := ray (z 0 0 1)

theorem X_norm : ‖X‖ = 1 := ray_norm (by decide)

theorem all_on (k : Fin 11) : Orthonormal ℝ (all k) :=
  ⟨fun i => ray_norm (T_ne k i), fun i j h => (ray_zero (T_ne k i) (T_ne k j)).2 ((by decide : ∀ k i j, i ≠ j → ip (T k i) (T k j) = 0) k i j h)⟩

/-- A choice that works, on the table. -/
def Good (D : Finset (Fin 11)) (c : Fin 11 → Fin 3) : Prop := (∀ k ∈ D, ip (z 0 0 1) (T k (c k)) ≠ 0) ∧ ∀ k ∈ D, ∀ l ∈ D, ip (T k (c k)) (T l (c l)) ≠ 0

instance (D c) : Decidable (Good D c) := by unfold Good; infer_instance

theorem Good.selectable {D : Finset (Fin 11)} {c : Fin 11 → Fin 3} (h : Good D c) : Selectable X (fun k : D => all k) :=
  ⟨fun k => c k, fun k => (ray_zero (by decide) (T_ne _ _)).not.2 (h.1 k k.2), fun k l => (ray_zero (T_ne _ _) (T_ne _ _)).not.2 (h.2 k k.2 l l.2)⟩

/-- Slot `v` of base `k` is the only one not excluded by `X` and the slots `a`, `a'` of the bases `j`, `j'`. -/
def Det (k : Fin 11) (v : Fin 3) (j : Fin 11) (a : Fin 3) (j' : Fin 11) (a' : Fin 3) : Prop :=
  ∀ f, ip (z 0 0 1) (T k f) ≠ 0 → ip (T j a) (T k f) ≠ 0 → ip (T j' a') (T k f) ≠ 0 → f = v

instance (k v j a j' a') : Decidable (Det k v j a j' a') := by unfold Det; infer_instance

/-- **Section 1 on the table**: the four full bases have to take `R`, and the slopes `±2` are selected on both axes. -/
theorem forced {c : Fin 11 → Fin 3} (h : Good (Finset.univ.erase 10) c) : (c 1 = 1 ∧ c 2 = 1 ∧ c 4 = 1 ∧ c 5 = 1) ∧ c 6 = 2 ∧ c 7 = 2 ∧ c 8 = 2 ∧ c 9 = 2 := by
  have use : ∀ {k v j a j' a'}, Det k v j a j' a' → k ≠ 10 → j ≠ 10 → j' ≠ 10 → c j = a → c j' = a' → c k = v := by
    rintro k v j _ j' _ d hk hj hj' rfl rfl
    have m : ∀ {k : Fin 11}, k ≠ 10 → k ∈ Finset.univ.erase (10 : Fin 11) := fun h => Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩
    exact d _ (h.1 k (m hk)) (h.2 j (m hj) k (m hk)) (h.2 j' (m hj') k (m hk))
  have lv : ∀ {k : Fin 11}, k ≠ 10 → (ip (z 0 0 1) (T k 0) = 0) → c k = 1 ∨ c k = 2 := by
    intro k hk e
    have := h.1 k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩)
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) (c k) with h | h | h
    · rw [h] at this; exact absurd e this
    · exact Or.inl h
    · exact Or.inr h
  have n : ∀ {k : Fin 11}, k ≠ 10 → k ≠ 10 := id
  rcases lv (k := 0) (by decide) (by decide) with a | a <;> rcases lv (k := 3) (by decide) (by decide) with b | b
  · have f1 := use (k := 6) (v := 2) (by decide) (by decide) (by decide) (by decide) a b
    have u1 := use (k := 1) (v := 1) (by decide) (by decide) (by decide) (by decide) f1 f1
    have v1 := use (k := 4) (v := 1) (by decide) (by decide) (by decide) (by decide) f1 f1
    have f2 := use (k := 9) (v := 2) (by decide) (by decide) (by decide) (by decide) u1 v1
    have u2 := use (k := 2) (v := 1) (by decide) (by decide) (by decide) (by decide) f2 f2
    have v2 := use (k := 5) (v := 1) (by decide) (by decide) (by decide) (by decide) f2 f2
    exact ⟨⟨u1, u2, v1, v2⟩, f1, use (by decide) (by decide) (by decide) (by decide) u2 v1, use (by decide) (by decide) (by decide) (by decide) u1 v2, f2⟩
  · have f1 := use (k := 7) (v := 2) (by decide) (by decide) (by decide) (by decide) a b
    have u1 := use (k := 1) (v := 1) (by decide) (by decide) (by decide) (by decide) f1 f1
    have v1 := use (k := 5) (v := 1) (by decide) (by decide) (by decide) (by decide) f1 f1
    have f2 := use (k := 8) (v := 2) (by decide) (by decide) (by decide) (by decide) u1 v1
    have u2 := use (k := 2) (v := 1) (by decide) (by decide) (by decide) (by decide) f2 f2
    have v2 := use (k := 4) (v := 1) (by decide) (by decide) (by decide) (by decide) f2 f2
    exact ⟨⟨u1, u2, v2, v1⟩, use (by decide) (by decide) (by decide) (by decide) u2 v1, f1, f2, use (by decide) (by decide) (by decide) (by decide) u1 v2⟩
  · have f1 := use (k := 8) (v := 2) (by decide) (by decide) (by decide) (by decide) a b
    have u1 := use (k := 2) (v := 1) (by decide) (by decide) (by decide) (by decide) f1 f1
    have v1 := use (k := 4) (v := 1) (by decide) (by decide) (by decide) (by decide) f1 f1
    have f2 := use (k := 7) (v := 2) (by decide) (by decide) (by decide) (by decide) u1 v1
    have u2 := use (k := 1) (v := 1) (by decide) (by decide) (by decide) (by decide) f2 f2
    have v2 := use (k := 5) (v := 1) (by decide) (by decide) (by decide) (by decide) f2 f2
    exact ⟨⟨u2, u1, v1, v2⟩, use (by decide) (by decide) (by decide) (by decide) u1 v2, f2, f1, use (by decide) (by decide) (by decide) (by decide) u2 v1⟩
  · have f1 := use (k := 9) (v := 2) (by decide) (by decide) (by decide) (by decide) a b
    have u1 := use (k := 2) (v := 1) (by decide) (by decide) (by decide) (by decide) f1 f1
    have v1 := use (k := 5) (v := 1) (by decide) (by decide) (by decide) (by decide) f1 f1
    have f2 := use (k := 6) (v := 2) (by decide) (by decide) (by decide) (by decide) u1 v1
    have u2 := use (k := 1) (v := 1) (by decide) (by decide) (by decide) (by decide) f2 f2
    have v2 := use (k := 4) (v := 1) (by decide) (by decide) (by decide) (by decide) f2 f2
    exact ⟨⟨u2, u1, v2, v1⟩, f2, use (by decide) (by decide) (by decide) (by decide) u1 v2, use (by decide) (by decide) (by decide) (by decide) u2 v1, f1⟩

/-- The selections with the free signs. -/
def sel (a b : Fin 3) (k : Fin 11) : Fin 3 := ![a, 1, 1, b, 1, 1, 2, 2, 2, 2, 0] k

theorem sel_good : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → Good (Finset.univ.erase 10) (sel a b) := by decide +kernel

end FiveFurther
