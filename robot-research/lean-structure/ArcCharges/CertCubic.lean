import ArcCharges.CertPeres
import ArcCharges.CubicTable
import CubicSystem.Model

/-! # The certificate of the cubic system, 39 rays (math-model 060k, sections 4 and 5), checked by the kernel -/

open scoped InnerProductSpace
open TriangleRules FrameRings MeasureTheory Real

namespace ArcCharges

/-! ### The cubic system, 39 rays: right angles and signs -/

/-- Ray number `3 k + i` of the certificate is the ray `(k, i)` of CubicSystem. -/
def name (i : Fin 39) : CubicSystem.Ray := (⟨i / 3, by omega⟩, ⟨i % 3, by omega⟩)

/-- The 39 rays over `ℤ[∛2]`. -/
noncomputable def cubic (i : Fin 39) : E := CubicSystem.ray (name i)

def cubicR (i j : Fin 39) : Bool := (cubicPerp.getD i 0).testBit j
def cubicBook : Book (Fin 39) := book cubicRows

theorem cubicR_iff (i j : Fin 39) : cubicR i j = true ↔ ⟪cubic i, cubic j⟫_ℝ = 0 := by
  have h : ∀ i j, cubicR i j = decide (CubicSystem.cdot (name i) (name j) = 0) := by decide +kernel
  rw [h, decide_eq_true_eq, cubic, cubic, CubicSystem.inner_ray, CubicSystem.model_dot CubicSystem.t_cube, CubicSystem.val_eq_zero CubicSystem.t_cube]

/-- A sufficient test for `a + b t + c t² > 0`, with `1.259921 < t < 1.259922`. -/
def pos3 (z : CubicSystem.Cub) : Bool :=
  decide (0 < z.1 * 1000000 ^ 2 + z.2.1 * (if 0 ≤ z.2.1 then 1259921 else 1259922) * 1000000 +
    z.2.2 * (if 0 ≤ z.2.2 then 1259921 else 1259922) ^ 2)

theorem t_bounds : 1259921 / 1000000 < CubicSystem.t ∧ CubicSystem.t < 1259922 / 1000000 := by
  have h := CubicSystem.t_cube
  have p := CubicSystem.t_pos
  constructor
  · by_contra n
    have := pow_le_pow_left₀ p.le (not_lt.1 n) 3
    rw [h] at this; norm_num at this
  · by_contra n
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 n) 3
    rw [h] at this; norm_num at this

theorem pos3_sound {z : CubicSystem.Cub} (h : pos3 z = true) : 0 < CubicSystem.val CubicSystem.t z := by
  obtain ⟨l, u⟩ := t_bounds
  have p := CubicSystem.t_pos
  have l2 := pow_le_pow_left₀ (by norm_num) l.le 2
  have u2 := pow_le_pow_left₀ p.le u.le 2
  have h := of_decide_eq_true h
  have h : (0 : ℝ) < ((z.1 * 1000000 ^ 2 + z.2.1 * (if 0 ≤ z.2.1 then 1259921 else 1259922) * 1000000 +
    z.2.2 * (if 0 ≤ z.2.2 then 1259921 else 1259922) ^ 2 : ℤ) : ℝ) := by exact_mod_cast h
  unfold CubicSystem.val
  have b : (z.2.1 : ℝ) * ((if 0 ≤ z.2.1 then 1259921 else 1259922 : ℤ) : ℝ) / 1000000 ≤ z.2.1 * CubicSystem.t := by
    split_ifs with k
    · have : (0 : ℝ) ≤ z.2.1 := by exact_mod_cast k
      push_cast; nlinarith
    · have : (z.2.1 : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 k).le
      push_cast; nlinarith
  have c : (z.2.2 : ℝ) * ((if 0 ≤ z.2.2 then 1259921 else 1259922 : ℤ) : ℝ) ^ 2 / 1000000 ^ 2 ≤ z.2.2 * CubicSystem.t ^ 2 := by
    split_ifs with k
    · have : (0 : ℝ) ≤ z.2.2 := by exact_mod_cast k
      push_cast; nlinarith
    · have : (z.2.2 : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 k).le
      push_cast; nlinarith
  have e : ((z.1 * 1000000 ^ 2 + z.2.1 * (if 0 ≤ z.2.1 then 1259921 else 1259922) * 1000000 +
      z.2.2 * (if 0 ≤ z.2.2 then 1259921 else 1259922) ^ 2 : ℤ) : ℝ) = 1000000 ^ 2 * (z.1 +
      (z.2.1 : ℝ) * ((if 0 ≤ z.2.1 then 1259921 else 1259922 : ℤ) : ℝ) / 1000000 +
      (z.2.2 : ℝ) * ((if 0 ≤ z.2.2 then 1259921 else 1259922 : ℤ) : ℝ) ^ 2 / 1000000 ^ 2) := by
    rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow]
    rw [show ((1000000 : ℤ) : ℝ) = 1000000 by norm_num]
    field_simp
  rw [e] at h
  have := pos_of_mul_pos_right h (by norm_num)
  linarith

def sign3 (z : CubicSystem.Cub) : SignType := if z = 0 then 0 else if pos3 z then 1 else -1

theorem sign3_eq {z : CubicSystem.Cub} (h : z = 0 ∨ pos3 z = true ∨ pos3 (0 - z) = true) :
    SignType.sign (CubicSystem.val CubicSystem.t z) = sign3 z := by
  unfold sign3
  split_ifs with h1 h2
  · rw [h1, CubicSystem.val_zero, _root_.sign_zero]
  · exact sign_pos (pos3_sound h2)
  · have := pos3_sound ((h.resolve_left h1).resolve_left h2)
    rw [CubicSystem.val_sub, CubicSystem.val_zero] at this
    exact sign_neg (by linarith)

/-- `det (v, a, b) (a · b)` in `ℤ[∛2]`. -/
def side3 (v a b : Fin 39) : CubicSystem.Cub :=
  let m := CubicSystem.cdet (name a) (name b)
  let c := CubicSystem.coef (name v)
  ((c 0).mul (m 1 2) - (c 1).mul (m 0 2) + (c 2).mul (m 0 1)).mul (CubicSystem.cdot (name a) (name b))

/-- The signs, from the tables. -/
def cubicS (v a b : Fin 39) : SignType :=
  if (cubicPos.getD v 0).testBit (39 * a + b) then 1 else if (cubicZero.getD v 0).testBit (39 * a + b) then 0 else -1

theorem side3_eq (v a b : Fin 39) : side (cubic v) (cubic a) (cubic b) = CubicSystem.val CubicSystem.t (side3 v a b) := by
  have c : ∀ i j, (cubic i) j = CubicSystem.val CubicSystem.t (CubicSystem.coef (name i) j) := fun i j => rfl
  unfold side side3
  rw [CubicSystem.val_mul CubicSystem.t_cube, ← CubicSystem.model_dot CubicSystem.t_cube, ← CubicSystem.inner_ray]
  congr 1
  simp only [det3, c, CubicSystem.cdet, CubicSystem.val_add, CubicSystem.val_sub, CubicSystem.val_mul CubicSystem.t_cube]

theorem side3_table : ∀ v a, cubicR v a = true → ∀ b, cubicR v b = true → 
    (side3 v a b = 0 ∨ pos3 (side3 v a b) = true ∨ pos3 (0 - side3 v a b) = true) ∧ sign3 (side3 v a b) = cubicS v a b := by
  decide +kernel

theorem cubic_check : signCheck cubicR cubicS cubicBook (List.finRange 39) 2397 = true := by decide +kernel

theorem cubic_total : total cubicBook = 3609222 := by decide +kernel

/-- **The cubic system: in every system with these right angles and signs, no gap is used more than 2397 times.** -/
theorem cubic_load {x : Fin 39 → E} (hx : Rays x) (h : SameSigns cubic x) : (∀ p ∈ cubicBook, p.2.Valid x) ∧ (∀ p ∈ cubicBook, 0 < p.1) ∧
    PivotsIn cubicBook Finset.univ ∧ ∀ v ∈ Finset.univ, ∀ f g, Generic x cubicBook v f g → load cubicBook v (fun a => bit f g (x a)) ≤ 2397 := by
  have := signCheck_load cubic_check hx (fun a b r => h.orth a b ((cubicR_iff a b).1 r))
    (signs_of cubicR_iff (fun v a b ha hb => by rw [side3_eq, sign3_eq (side3_table v a ha b hb).1]; exact (side3_table v a ha b hb).2) h)
  rwa [List.toFinset_finRange] at this

theorem cubic_ne (h : ∀ p ∈ cubicBook, 0 < p.1) : ∃ p ∈ cubicBook, 0 < p.1 := exists_pos (by decide +kernel) h

/-- **The cubic system: the certificate** `601537/15980 = 37.64311...`. -/
theorem cubic_bound {L : Type*} [Fintype L] {X : L → E} {i : Fin 39 → L} (hx : Rays (X ∘ i)) (h : SameSigns cubic (X ∘ i)) :
    (601537 : ℝ) / 15980 < Fintype.card L := by
  obtain ⟨h1, h2, h3, h4⟩ := cubic_load hx h
  have c := counting_text h1 (cubic_ne h2) h3 h4
  rw [cubic_total, Finset.card_univ] at c
  exact bound_of_count hx (by norm_num) c (by norm_num)

end ArcCharges
