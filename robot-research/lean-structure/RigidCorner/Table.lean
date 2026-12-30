import RigidCorner.Normal

/-! # The table of dot products between `Y` and `Z`, and the solutions -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace RigidCorner

variable {V : Type} {x : V → E} {X Y Z : Fin 5 → V}

/-- The table of dot products of the text (rows `y U U' V V'`, columns `z P P' Q Q'`). -/
def tab (h g t s : ℝ) : Fin 5 → Fin 5 → ℝ :=
  ![![h + t * s, h * t - s, g * (h + t * s), t * g, g ^ 2 + s ^ 2 - h * (t * s)],
    ![h * s - t, h * (h + t * s), g * s * (h + t * s), g * (h + t * s), -(h * s * (h + t * s))],
    ![-(g * (h + t * s)), -(g * t * (h + t * s)),
      h * (h ^ 2 + t ^ 2 + s ^ 2 + (t * s) ^ 2) - g ^ 2 * (t * s), h * s * (1 + t ^ 2) - g ^ 2 * t,
      g * (h ^ 2 + t ^ 2 + (t * s) ^ 2 + h * (t * s))],
    ![-(g * s), -(g * (h + t * s)), h * t * (1 + s ^ 2) - g ^ 2 * s, h * (t * s) - g ^ 2,
      g * (t * (1 + s ^ 2) + h * s)],
    ![g ^ 2 + t ^ 2 - h * (t * s), -(h * t * (h + t * s)),
      -(g * (h ^ 2 + s ^ 2 + (t * s) ^ 2 + h * (t * s))), -(g * (s * (1 + t ^ 2) + h * t)),
      h * ((t * s) ^ 2 + h * (t * s) - g ^ 2)]]

theorem table {h g t s : ℝ} (one : h ^ 2 + g ^ 2 = 1) (i j) :
    ⟪ray h g t s 1 i, ray h g t s 2 j⟫_ℝ = tab h g t s i j := by
  have G : g ^ 2 = 1 - h ^ 2 := by linarith
  rw [inner_coord]
  fin_cases i <;> fin_cases j <;> simp [ray, tab] <;> ring_nf <;>
    (try simp only [show g ^ 3 = g * (1 - h ^ 2) by rw [← G]; ring, G]) <;> ring

/-- What a zero of the table says: about `w = h t s` and `L = g ^ 2`; no other zeros. -/
theorem zero {h g t s : ℝ} (P : Params h g t s) {i j : Fin 5} (e : tab h g t s i j = 0) :
    (i = 0 ∧ j = 4 ∧ h * (t * s) = g ^ 2 + s ^ 2) ∨ (i = 4 ∧ j = 0 ∧ h * (t * s) = g ^ 2 + t ^ 2) ∨
    (i = 2 ∧ j = 2 ∧ 0 < h * (t * s) ∧ h * (t * s) < g ^ 2) ∨
    (i = 2 ∧ j = 3 ∧ 0 < h * (t * s) ∧ h * (t * s) < g ^ 2) ∨
    (i = 3 ∧ j = 2 ∧ 0 < h * (t * s) ∧ h * (t * s) < g ^ 2) ∨
    (i = 3 ∧ j = 3 ∧ h * (t * s) = g ^ 2) ∨
    (i = 3 ∧ j = 4 ∧ h * (t * s) < 0) ∨ (i = 4 ∧ j = 3 ∧ h * (t * s) < 0) ∨
    (i = 4 ∧ j = 4 ∧ (t * s) ^ 2 + h * (t * s) = g ^ 2) := by
  obtain ⟨h0, g0, one, t0, s0, R, yP, zU⟩ := P
  have hs2 : 0 < s ^ 2 := by positivity
  have ht2 : 0 < t ^ 2 := by positivity
  have hg2 : 0 < g ^ 2 := by positivity
  have pos : 0 < h ^ 2 + (t * s) ^ 2 + h * (t * s) := by nlinarith [sq_nonneg (h + 2 * (t * s)), sq_nonneg (t * s)]
  fin_cases i <;> fin_cases j <;> simp [tab, h0.ne', g0.ne', t0.ne', s0, R, yP, zU] at e ⊢
  -- arrow y → Q'
  · linarith
  -- A
  · have e' : g ^ 2 * (t * s) = h * (h ^ 2 + t ^ 2 + s ^ 2 + (t * s) ^ 2) := by linarith
    have r0 : 0 < t * s := by
      have : 0 < g ^ 2 * (t * s) := by rw [e']; positivity
      exact pos_of_mul_pos_right this hg2.le
    refine ⟨mul_pos h0 r0, ?_⟩
    have : 0 < (t * s) * (g ^ 2 - h * (t * s)) := by
      have : (t * s) * (g ^ 2 - h * (t * s)) = h * (h ^ 2 + t ^ 2 + s ^ 2) := by linear_combination e'
      rw [this]; positivity
    have := pos_of_mul_pos_right this r0.le
    linarith
  -- B
  · have e' : h * (t * s) * (1 + t ^ 2) = g ^ 2 * t ^ 2 := by linear_combination t * e
    have w0 : 0 < h * (t * s) := by
      have : 0 < h * (t * s) * (1 + t ^ 2) := by rw [e']; positivity
      exact pos_of_mul_pos_left this (by positivity)
    refine ⟨w0, ?_⟩
    have : (g ^ 2 - h * (t * s)) * t ^ 2 = h * (t * s) := by linear_combination -e'
    have : 0 < g ^ 2 - h * (t * s) := pos_of_mul_pos_left (by rw [this]; exact w0) ht2.le
    linarith
  -- U' Q'
  · have : 0 < h ^ 2 + t ^ 2 + (t * s) ^ 2 + h * (t * s) := by linarith
    exact this.ne' e
  -- C
  · have e' : h * (t * s) * (1 + s ^ 2) = g ^ 2 * s ^ 2 := by linear_combination s * e
    have w0 : 0 < h * (t * s) := by
      have : 0 < h * (t * s) * (1 + s ^ 2) := by rw [e']; positivity
      exact pos_of_mul_pos_left this (by positivity)
    refine ⟨w0, ?_⟩
    have : (g ^ 2 - h * (t * s)) * s ^ 2 = h * (t * s) := by linear_combination -e'
    have : 0 < g ^ 2 - h * (t * s) := pos_of_mul_pos_left (by rw [this]; exact w0) hs2.le
    linarith
  -- D
  · linarith
  -- E
  · have e' : h * (t * s) = -(t ^ 2 * (1 + s ^ 2)) := by linear_combination t * e
    rw [e']; exact neg_neg_of_pos (by positivity)
  -- V' z
  · linarith
  -- V' P'
  · have : 0 < h ^ 2 + s ^ 2 + (t * s) ^ 2 + h * (t * s) := by linarith
    exact this.ne' e
  -- F
  · have e' : h * (t * s) = -(s ^ 2 * (1 + t ^ 2)) := by linear_combination s * e
    rw [e']; exact neg_neg_of_pos (by positivity)
  -- G
  · linarith

/-- The possible two pairs. -/
def ok (p q : Fin 5 × Fin 5) : Prop :=
  (p, q) ∈ ([((2, 2), (4, 4)), ((4, 4), (2, 2)), ((2, 3), (3, 2)), ((3, 2), (2, 3)), ((2, 3), (4, 4)),
    ((4, 4), (2, 3)), ((3, 2), (4, 4)), ((4, 4), (3, 2))] : List _)

instance (p q) : Decidable (ok p q) := by unfold ok; infer_instance

theorem Labelled.compat (L : Labelled x X Y Z) {h g t s : ℝ} (P : Params h g t s)
    (S : Shows x X Y Z h g t s) {p q : Fin 5 × Fin 5} (hp : Orth x (Y p.1) (Z p.2))
    (hq : Orth x (Y q.1) (Z q.2)) (hpq : p ≠ q) : ok p q := by
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  have rowc : i = i' → False := by
    rintro rfl
    exact hpq (Prod.ext rfl (row_unique L.rays L.bZ L.aYZ hp hq))
  have colc : j = j' → False := by
    rintro rfl
    exact hpq (Prod.ext (row_unique L.rays L.bY (apart_symm L.aYZ) (sym0 hp) (sym0 hq)) rfl)
  have halfc : ∀ k l, InHalf k i → InHalf k i' → InHalf l j → InHalf l j' → False := by
    intro k l a b c d
    obtain ⟨e1, e2⟩ := half_half_unique L.rays L.bY L.bZ L.aYZ a b c d hp hq
    exact hpq (Prod.ext e1 e2)
  have e := zero P (i := i) (j := j) (by rw [← table P.one]; exact (S.orth 1 2 i j).1 hp)
  have e' := zero P (i := i') (j := j') (by rw [← table P.one]; exact (S.orth 1 2 i' j').1 hq)
  have hs2 : 0 < s ^ 2 := by have := P.s0; positivity
  have ht2 : 0 < t ^ 2 := by have := P.t0; positivity
  have hr2 : 0 < (t * s) ^ 2 := by have := P.s0; have := P.t0; positivity
  have hg2 : 0 < g ^ 2 := by have := P.g0; positivity
  rcases e with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e, f⟩ | ⟨rfl, rfl, e, f⟩ | ⟨rfl, rfl, e, f⟩ |
    ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
  rcases e' with ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e', f'⟩ | ⟨rfl, rfl, e', f'⟩ |
    ⟨rfl, rfl, e', f'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ <;>
  first
  | decide
  | exact (rowc rfl).elim
  | exact (colc rfl).elim
  | (exfalso; linarith)
  | exact (halfc 1 1 (by decide) (by decide) (by decide) (by decide)).elim

/-- An arrow excludes the right angles between wings: labelled form. -/
theorem Labelled.arrow (L : Labelled x X Y Z) (H : Arrow x Y Z ∨ Arrow x Z Y) (i j : Fin 5)
    (hi : i ≠ 0) (hj : j ≠ 0) : ¬Orth x (Y i) (Z j) := by
  obtain ⟨h, g, t, s, P, S⟩ := L.normal
  intro e
  have no0 : ∀ q : Fin 5 × Fin 5, ∀ p : Fin 5 × Fin 5, (p.1 = 0 ∨ p.2 = 0) → ¬ok p q := by decide +kernel
  rcases H with ⟨k, k0, hk⟩ | ⟨k, k0, hk⟩
  · exact no0 _ _ (.inl rfl) (L.compat P S (p := (0, k)) (q := (i, j)) hk.1 e (fun a => hi (congrArg Prod.fst a).symm))
  · exact no0 _ _ (.inr rfl) (L.compat P S (p := (k, 0)) (q := (i, j)) (sym0 hk.1) e (fun a => hj (congrArg Prod.snd a).symm))

lemma sets (S : Finset (Fin 5 × Fin 5)) (h2 : 2 ≤ S.card) (H : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ok p q) :
    S = {(2, 3), (3, 2)} ∨ S = {(2, 3), (4, 4)} ∨ S = {(3, 2), (4, 4)} ∨ S = {(2, 2), (4, 4)} ∨
    S = {(2, 3), (3, 2), (4, 4)} := by
  have sub : S ∈ ({(2, 2), (2, 3), (3, 2), (4, 4)} : Finset (Fin 5 × Fin 5)).powerset := by
    rw [Finset.mem_powerset]
    intro p hp
    obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) p
    have := H p hp q hq hqp.symm
    clear * - this
    revert this; revert p q; decide +kernel
  have all : ∀ S ∈ ({(2, 2), (2, 3), (3, 2), (4, 4)} : Finset (Fin 5 × Fin 5)).powerset, 2 ≤ S.card →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ok p q) →
      S = {(2, 3), (3, 2)} ∨ S = {(2, 3), (4, 4)} ∨ S = {(3, 2), (4, 4)} ∨ S = {(2, 2), (4, 4)} ∨
      S = {(2, 3), (3, 2), (4, 4)} := by
    refine @of_decide_eq_true _ Finset.decidableDforallFinset ?_
    decide +kernel
  exact all S sub h2 H

/-! ### Solving the equations -/

section solve
variable {h g t s : ℝ} (P : Params h g t s)
include P

lemma s_pos (H : 0 < h * (t * s)) : 0 < s :=
  pos_of_mul_pos_right (pos_of_mul_pos_right H P.h0.le) P.t0.le

lemma pos_of {i j : Fin 5} (e : tab h g t s i j = 0) (hij : (i, j) = (2, 2) ∨ (i, j) = (2, 3) ∨ (i, j) = (3, 2)) :
    0 < s := by
  have := zero P e
  rcases hij with hij | hij | hij <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij <;>
    simp only [Fin.isValue, Fin.reduceEq, false_and, true_and, false_or, or_false, and_false] at this <;>
    exact s_pos P this.1

/-- `B` and `C`: `t = s` and `h (1 + t²) = g²`. -/
lemma solveBC (B : tab h g t s 2 3 = 0) (C : tab h g t s 3 2 = 0) : t = s ∧ h * (1 + t ^ 2) = g ^ 2 := by
  have s0 := pos_of P B (by simp)
  obtain ⟨h0, g0, one, t0, -, R, yP, zU⟩ := P
  simp only [tab, Matrix.cons_val] at B C
  have d : h * ((t - s) * (t + s)) = 0 := by linear_combination t * C - s * B
  have e : t = s := by
    rcases mul_eq_zero.1 d with d | d
    · exact absurd d h0.ne'
    · rcases mul_eq_zero.1 d with d | d
      · linarith
      · linarith
  subst e
  refine ⟨rfl, ?_⟩
  have : t * (h * (1 + t ^ 2) - g ^ 2) = 0 := by linear_combination B
  have := (mul_eq_zero.1 this).resolve_left t0.ne'
  linarith

lemma solveG (G : tab h g t s 4 4 = 0) : (t * s) ^ 2 + h * (t * s) = g ^ 2 := by
  simp only [tab, Matrix.cons_val] at G
  have := (mul_eq_zero.1 G).resolve_left P.h0.ne'
  linarith

lemma solveBG (B : tab h g t s 2 3 = 0) (G : tab h g t s 4 4 = 0) :
    t ^ 2 = h / (t * s) ∧ s ^ 2 = (t * s) ^ 3 / h := by
  have s0 := pos_of P B (by simp)
  have G := solveG P G
  obtain ⟨h0, g0, one, t0, -, R, yP, zU⟩ := P
  simp only [tab, Matrix.cons_val] at B
  have r0 : 0 < t * s := by positivity
  have k : (t * s) * (h - t ^ 2 * (t * s)) = 0 := by linear_combination t * B + t ^ 2 * -G
  have k := (mul_eq_zero.1 k).resolve_left r0.ne'
  constructor
  · rw [eq_div_iff r0.ne']; linarith
  · rw [eq_div_iff h0.ne']; linear_combination s ^ 2 * k

lemma solveCG (C : tab h g t s 3 2 = 0) (G : tab h g t s 4 4 = 0) :
    s ^ 2 = h / (t * s) ∧ t ^ 2 = (t * s) ^ 3 / h := by
  have s0 := pos_of P C (by simp)
  have G := solveG P G
  obtain ⟨h0, g0, one, t0, -, R, yP, zU⟩ := P
  simp only [tab, Matrix.cons_val] at C
  have r0 : 0 < t * s := by positivity
  have k : (t * s) * (h - s ^ 2 * (t * s)) = 0 := by linear_combination s * C + s ^ 2 * -G
  have k := (mul_eq_zero.1 k).resolve_left r0.ne'
  constructor
  · rw [eq_div_iff r0.ne']; linarith
  · rw [eq_div_iff h0.ne']; linear_combination t ^ 2 * k

lemma solveAG (A : tab h g t s 2 2 = 0) (G : tab h g t s 4 4 = 0) :
    t ^ 2 + s ^ 2 = (t * s) ^ 3 / h - h ^ 2 := by
  have G := solveG P G
  simp only [tab, Matrix.cons_val] at A
  have h0 := P.h0
  rw [eq_sub_iff_add_eq, eq_div_iff h0.ne']
  linear_combination A + -(t * s) * G

lemma solveBCG (B : tab h g t s 2 3 = 0) (C : tab h g t s 3 2 = 0) (G : tab h g t s 4 4 = 0) :
    t = s ∧ h = (t * s) ^ 2 ∧ (t * s) ^ 3 + t * s = 1 := by
  have G := solveG P G
  obtain ⟨rfl, e⟩ := solveBC P B C
  obtain ⟨h0, g0, one, t0, -, R, yP, zU⟩ := P
  have k : h = (t * t) ^ 2 := by linear_combination e - G
  refine ⟨rfl, k, ?_⟩
  have : (t * t + 1) * ((t * t) ^ 3 + t * t - 1) = 0 := by
    have G' : (t * t) ^ 2 + (t * t) ^ 2 * (t * t) = 1 - ((t * t) ^ 2) ^ 2 := by
      rw [← k]; linear_combination G + one + k
    linear_combination G'
  have := (mul_eq_zero.1 this).resolve_left (by positivity)
  linarith

end solve

/-- The forms, from the equations of the pairs that occur. -/
theorem Labelled.form (L : Labelled x X Y Z) {h g t s : ℝ} (P : Params h g t s)
    (S : Shows x X Y Z h g t s) (h2 : 2 ≤ (extraPairs x Y Z).card) :
    0 < s ∧ IsForm h g t s (extraPairs x Y Z) := by
  have z : ∀ {i j}, (i, j) ∈ extraPairs x Y Z → tab h g t s i j = 0 := fun {i j} hm => by
    rw [← table P.one]; exact (S.orth 1 2 i j).1 (mem_extra.1 hm).1
  have := sets _ h2 fun p hp q hq hpq => L.compat P S (mem_extra.1 hp).1 (mem_extra.1 hq).1 hpq
  rcases this with e | e | e | e | e <;> rw [e] at z <;> rw [e]
  · have B := z (i := 2) (j := 3) (by simp)
    have C := z (i := 3) (j := 2) (by simp)
    exact ⟨pos_of P B (by simp), .inl ⟨rfl, solveBC P B C⟩⟩
  · have B := z (i := 2) (j := 3) (by simp)
    have G := z (i := 4) (j := 4) (by simp)
    exact ⟨pos_of P B (by simp), .inr (.inl ⟨rfl, solveG P G, solveBG P B G⟩)⟩
  · have C := z (i := 3) (j := 2) (by simp)
    have G := z (i := 4) (j := 4) (by simp)
    exact ⟨pos_of P C (by simp), .inr (.inr (.inl ⟨rfl, solveG P G, solveCG P C G⟩))⟩
  · have A := z (i := 2) (j := 2) (by simp)
    have G := z (i := 4) (j := 4) (by simp)
    exact ⟨pos_of P A (by simp), .inr (.inr (.inr (.inl ⟨rfl, solveG P G, solveAG P A G⟩)))⟩
  · have B := z (i := 2) (j := 3) (by simp)
    have C := z (i := 3) (j := 2) (by simp)
    have G := z (i := 4) (j := 4) (by simp)
    exact ⟨pos_of P B (by simp), .inr (.inr (.inr (.inr ⟨rfl, solveBCG P B C G⟩)))⟩

end RigidCorner
