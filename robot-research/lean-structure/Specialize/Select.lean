import Specialize.Reduction
import RealEmbeddings.Embed

/-!
# One side of every component of the rays with a maximal pole

`selection` replaces sections 3 and 4 of `070`: a set of rays with maximal poles, no two of them orthogonal, that meets every base
which contains a ray with a maximal pole.  `base_below`: so some base has no maximal pole at all.
-/

open scoped InnerProductSpace WithZero
open TriangleRules CosineField RealEmbeddings WithZero DyadicAngles

namespace Specialize

variable {V : Type} {x : V → E}

/-- What is used of the reduction (see `exists_reduction`). -/
structure Red (x : V → E) (v : Valuation (cosField x) ℤᵐ⁰) (R : Subring ℝ) (φ : R →+* ZMod 2) : Prop where
  root : ∀ t : ℝ, t ^ 2 ∈ R → t ∈ R
  mem : ∀ (s : ℝ) (t : cosField x), s ^ 2 = t → (s ∈ R ↔ v t ≤ 1)
  bit : ∀ (s : ℝ) (t : cosField x), s ^ 2 = t → s ∈ R → (ext φ s = 1 ↔ v t = 1)

theorem U_cos (a b : V) : (U x a ⬝ᵥ U x b) ^ 2 = (cosF x a b : ℝ) := U_sq a b

variable {v : Valuation (cosField x) ℤᵐ⁰} {R : Subring ℝ} {φ : R →+* ZMod 2} (h0 : ∀ a, x a ≠ 0) (hR : Red x v R φ) {D : ℤ}
  (hD : 1 ≤ D) (hle : ∀ a b, v (cosF x a b) ≤ exp D)
include h0 hR hD hle

/-- **A ray with a maximal pole is not exceptional** (070, section 4). -/
theorem not_exc {a y : V} (hy : v (cosF x a y) = exp D) : a ∉ exc x R := by
  rintro ⟨p, q, hp, hq, -, hn⟩
  apply hn
  have ua := U_unit h0 a
  have uy := U_unit h0 y
  have big : 1 < exp D := by rw [one_lt_exp_iff]; omega
  have vn : v (1 - cosF x a y) = exp D := by
    rw [Valuation.map_sub_eq_of_lt_right v (by rw [map_one, hy]; exact big), hy]
  set N : ℝ := 1 - (U x a ⬝ᵥ U x y) ^ 2 with hN
  have eN : N = ((1 - cosF x a y : cosField x) : ℝ) := by rw [hN, U_cos]; push_cast; rfl
  have N0 : N ≠ 0 := by
    rw [eN]; intro h
    have : (1 - cosF x a y : cosField x) = 0 := by exact_mod_cast h
    rw [this, map_zero] at vn; exact exp_ne_zero vn.symm
  have Np : 0 < N := by
    refine lt_of_le_of_ne ?_ (Ne.symm N0)
    have e1 : cr (U x a) (U x y) ⬝ᵥ cr (U x a) (U x y) = N := by
      rw [hN]
      have : cr (U x a) (U x y) ⬝ᵥ cr (U x a) (U x y) = (U x a ⬝ᵥ U x a) * (U x y ⬝ᵥ U x y) - (U x a ⬝ᵥ U x y) ^ 2 := by
        simp only [dot3, cr, Matrix.cons_val]; ring
      rw [this, ua, uy, one_mul]
    rw [← e1, dot3]; nlinarith [sq_nonneg (cr (U x a) (U x y) 0), sq_nonneg (cr (U x a) (U x y) 1), sq_nonneg (cr (U x a) (U x y) 2)]
  have sN := Real.mul_self_sqrt Np.le
  have sN0 : √N ≠ 0 := (Real.sqrt_pos.2 Np).ne'
  have one : ∀ p, (orthGraph x).Adj a p → (U x p ⬝ᵥ U x y) / √N ∈ R ∧ (U x p ⬝ᵥ cr (U x a) (U x y)) / √N ∈ R := by
    intro p hp
    have m1 : (U x p ⬝ᵥ U x y) / √N ∈ R := by
      refine (hR.mem _ (cosF x p y / (1 - cosF x a y)) ?_).2 ?_
      · rw [div_pow, U_cos, pow_two √N, sN, eN]; push_cast; rfl
      · rw [map_div₀, vn]; exact div_le_one_of_le₀ (hle _ _) zero_le
    refine ⟨m1, hR.root _ ?_⟩
    have := lagrange (U x a) (U x y) (U x p) (U x p)
    rw [ua, uy, U_unit h0, dotProduct_comm (U x p) (U x a), U_orth hp.2] at this
    have e : ((U x p ⬝ᵥ cr (U x a) (U x y)) / √N) ^ 2 = 1 - ((U x p ⬝ᵥ U x y) / √N) ^ 2 := by
      rw [div_pow, div_pow, pow_two √N, sN]; field_simp; rw [hN]; linarith
    rw [e]; exact R.sub_mem R.one_mem (R.pow_mem m1 2)
  obtain ⟨p1, p2⟩ := one p hp
  obtain ⟨q1, q2⟩ := one q hq
  have := lagrange (U x a) (U x y) (U x p) (U x q)
  rw [ua, uy, dotProduct_comm (U x p) (U x a), U_orth hp.2, dotProduct_comm (U x q) (U x a), U_orth hq.2] at this
  have e : U x p ⬝ᵥ U x q = (U x p ⬝ᵥ U x y) / √N * ((U x q ⬝ᵥ U x y) / √N) +
      (U x p ⬝ᵥ cr (U x a) (U x y)) / √N * ((U x q ⬝ᵥ cr (U x a) (U x y)) / √N) := by
    rw [div_mul_div_comm, div_mul_div_comm, sN, ← add_div, eq_div_iff N0, hN]; linarith
  rw [← U_sq, e]
  exact R.pow_mem (R.add_mem (R.mul_mem p1 q1) (R.mul_mem p2 q2)) 2

/-- **The selection.** -/
theorem selection : ∃ sel : Set V, (∀ a ∈ sel, ∃ y, v (cosF x a y) = exp D) ∧
    (∀ a ∈ sel, ∀ b ∈ sel, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧
    ∀ p q r, p ≠ q → p ≠ r → q ≠ r → ⟪x p, x q⟫_ℝ = 0 → ⟪x p, x r⟫_ℝ = 0 → ⟪x q, x r⟫_ℝ = 0 →
      (∃ y, v (cosF x p y) = exp D) → p ∈ sel ∨ q ∈ sel ∨ r ∈ sel := by
  classical
  by_cases hM : ∃ a b, v (cosF x a b) = exp D
  swap
  · push Not at hM
    exact ⟨∅, by simp, by simp, fun p q r _ _ _ _ _ _ ⟨y, hy⟩ => absurd hy (hM p y)⟩
  obtain ⟨a₀, b₀, h₀⟩ := hM
  set γ : ℝ := U x a₀ ⬝ᵥ U x b₀
  have γ2 : γ ^ 2 = (cosF x a₀ b₀ : ℝ) := U_cos _ _
  have c0 : cosF x a₀ b₀ ≠ 0 := fun h => by rw [h, map_zero] at h₀; exact exp_ne_zero h₀.symm
  have γ0 : γ ≠ 0 := fun h => c0 (by
    rw [h] at γ2; have : (cosF x a₀ b₀ : ℝ) = 0 := by rw [← γ2]; norm_num
    exact_mod_cast this)
  -- the scaled vectors `y / γ`
  let Y : V → R3 := fun y => γ⁻¹ • U x y
  have Ydot : ∀ (p : R3) y, p ⬝ᵥ Y y = γ⁻¹ * (p ⬝ᵥ U x y) := fun p y => by simp only [Y, dotProduct_smul, smul_eq_mul]
  have Ysq : ∀ a y, (U x a ⬝ᵥ Y y) ^ 2 = ((cosF x a y / cosF x a₀ b₀ : cosField x) : ℝ) := fun a y => by
    rw [Ydot, mul_pow, U_cos, inv_pow, γ2]; push_cast; rw [div_eq_inv_mul]
  have Ymem : ∀ a y, U x a ⬝ᵥ Y y ∈ R := fun a y => (hR.mem _ _ (Ysq a y)).2 (by
    rw [map_div₀, h₀]; exact div_le_one_of_le₀ (hle _ _) zero_le)
  have Ybit : ∀ a y, ext φ (U x a ⬝ᵥ Y y) = 1 ↔ v (cosF x a y) = exp D := fun a y => by
    rw [hR.bit _ _ (Ysq a y) (Ymem a y), map_div₀, h₀, div_eq_one_iff_eq exp_ne_zero]
  have γi : γ⁻¹ ∈ R := (hR.mem _ (cosF x a₀ b₀)⁻¹ (by rw [inv_pow, γ2]; push_cast; rfl)).2 (by
    rw [map_inv₀, h₀, inv_exp, exp_le_one_iff]; omega)
  have Ydf : ∀ (e : (orthGraph x).Dart) y i, co (df e) (Y y) i ∈ R := by
    intro e y i
    have m0 := Ymem e.fst y
    have m1 := Ymem e.snd y
    have s := (df_frame h0 e).dot (Y y) (Y y)
    rw [dot3] at s
    have uu : Y y ⬝ᵥ Y y = γ⁻¹ * γ⁻¹ := by
      rw [Ydot, dotProduct_comm, Ydot, U_unit h0]; ring
    rw [uu] at s
    fin_cases i
    · exact m0
    · exact m1
    · refine hR.root _ ?_
      have e2 : co (df e) (Y y) 2 ^ 2 = γ⁻¹ * γ⁻¹ - co (df e) (Y y) 0 * co (df e) (Y y) 0 - co (df e) (Y y) 1 * co (df e) (Y y) 1 := by
        linarith
      change co (df e) (Y y) 2 ^ 2 ∈ R
      rw [e2]; exact R.sub_mem (R.sub_mem (R.mul_mem γi γi) (R.mul_mem m0 m0)) (R.mul_mem m1 m1)
  have Yref : ∀ (C : Quotient (cls h0 R)) y i, co (ref h0 R C) (Y y) i ∈ R := fun C y => Ydf C.out y
  let η : Quotient (cls h0 R) → V → Fin 3 → ZMod 2 := fun C y => red φ (ref h0 R C) (Y y)
  have ηdot : ∀ (e : (orthGraph x).Dart) y, red φ (ref h0 R (mk h0 R e)) (U x e.fst) ⬝ᵥ η (mk h0 R e) y =
      ext φ (U x e.fst ⬝ᵥ Y y) := fun e y => red_dot φ (ref_frame h0 R _) (int_ref h0 R e) (Yref _ y)
  -- one index for every class
  have idx : ∀ C, ∃ i, (∃ y, η C y ≠ 0) → ∃ y, η C y i = 1 := by
    intro C
    by_cases h : ∃ y, η C y ≠ 0
    · obtain ⟨y, hy⟩ := h
      obtain ⟨i, hi⟩ := (by decide : ∀ r : Fin 3 → ZMod 2, r ≠ 0 → ∃ i, r i = 1) _ hy
      exact ⟨i, fun _ => ⟨y, hi⟩⟩
    · exact ⟨0, fun k => absurd k h⟩
  choose i hi using idx
  have un : ∀ e : (orthGraph x).Dart, red φ (ref h0 R (mk h0 R e)) (U x e.fst) ⬝ᵥ
      red φ (ref h0 R (mk h0 R e)) (U x e.fst) = 1 := fun e => by
    rw [red_dot φ (ref_frame h0 R _) (int_ref h0 R e) (int_ref h0 R e), U_unit h0, ext_one]
  have or : ∀ e f : (orthGraph x).Dart, mk h0 R e = mk h0 R f → ⟪x e.fst, x f.fst⟫_ℝ = 0 →
      red φ (ref h0 R (mk h0 R e)) (U x e.fst) ⬝ᵥ red φ (ref h0 R (mk h0 R e)) (U x f.fst) = 0 := fun e f h ho => by
    rw [red_dot φ (ref_frame h0 R _) (int_ref h0 R e) (h ▸ int_ref h0 R f), U_orth ho, ext_zero]
  have axd : ∀ (j : Fin 3) (r : Fin 3 → ZMod 2), F2.ax j ⬝ᵥ r = r j := by decide
  let sel : Set V := {a | ∃ e : (orthGraph x).Dart, e.fst = a ∧ (∃ y, η (mk h0 R e) y ≠ 0) ∧
    red φ (ref h0 R (mk h0 R e)) (U x e.fst) = F2.ax (i (mk h0 R e))}
  have hsel : ∀ a ∈ sel, ∃ y, v (cosF x a y) = exp D := by
    rintro _ ⟨e, rfl, hy, he⟩
    obtain ⟨y, hy⟩ := hi _ hy
    refine ⟨y, (Ybit _ _).1 ?_⟩
    rw [← ηdot, he, axd, hy]
  refine ⟨sel, hsel, ?_, ?_⟩
  · intro a ha b hb hab ho
    obtain ⟨ya, hya⟩ := hsel a ha
    obtain ⟨yb, hyb⟩ := hsel b hb
    obtain ⟨e, rfl, -, he⟩ := ha
    obtain ⟨f, rfl, -, hf⟩ := hb
    let g : (orthGraph x).Dart := ⟨(e.fst, f.fst), hab, ho⟩
    have k1 : mk h0 R e = mk h0 R g := mk_pivot h0 hR.root (f := g) rfl (not_exc h0 hR hD hle hya)
    have k2 : mk h0 R f = mk h0 R g.symm := mk_pivot h0 hR.root (f := g.symm) rfl (not_exc h0 hR hD hle hyb)
    have k : mk h0 R e = mk h0 R f := k1.trans ((mk_swap h0 R g).trans k2.symm)
    have := or e f k ho
    rw [← k] at hf
    rw [he, hf] at this
    exact (by decide : ∀ j : Fin 3, F2.ax j ⬝ᵥ F2.ax j ≠ 0) _ this
  · intro p q r hpq hpr hqr opq opr oqr ⟨y, hy⟩
    let e : (orthGraph x).Dart := ⟨(p, q), hpq, opq⟩
    let f : (orthGraph x).Dart := ⟨(p, r), hpr, opr⟩
    have k1 := mk_swap h0 R e
    have k2 : mk h0 R e = mk h0 R f.symm := (mk_tri h0 hR.root ⟨hpq, opq⟩ ⟨hpr, opr⟩ ⟨hqr, oqr⟩).trans (mk_swap h0 R f)
    have hη : ∃ y, η (mk h0 R e) y ≠ 0 := ⟨y, fun h => by
      have := ηdot e y
      rw [h, dotProduct_zero] at this
      have h1 := (Ybit p y).2 hy
      change 0 = ext φ (U x p ⬝ᵥ Y y) at this
      rw [h1] at this; exact zero_ne_one this⟩
    have uq := un e.symm
    have ur := un f.symm
    have oqr' := or e.symm f.symm (k1.symm.trans k2) oqr
    have mq : red φ (ref h0 R (mk h0 R e.symm)) (U x e.symm.fst) = F2.ax (i (mk h0 R e.symm)) → q ∈ sel :=
      fun h => ⟨e.symm, rfl, by rw [← k1]; exact hη, h⟩
    have mr : red φ (ref h0 R (mk h0 R f.symm)) (U x f.symm.fst) = F2.ax (i (mk h0 R f.symm)) → r ∈ sel :=
      fun h => ⟨f.symm, rfl, by rw [← k2]; exact hη, h⟩
    rw [← k1] at uq oqr' mq
    rw [← k2] at ur mr
    rcases (F2.colouring (i (mk h0 R e))).base _ _ _ (un e) uq ur (or e e.symm k1 opq) (or e f.symm k2 opr) oqr' with h | h | h
    · exact Or.inl ⟨e, rfl, hη, h⟩
    · exact Or.inr (Or.inl (mq h))
    · exact Or.inr (Or.inr (mr h))

/-- A selection in the form of a colouring rule: a base that it misses has no ray with a maximal pole. -/
theorem selection' : ∃ sel : Set V, (∀ a ∈ sel, ∃ y, v (cosF x a y) = exp D) ∧
    (∀ a ∈ sel, ∀ b ∈ sel, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧
    ∀ p q r, p ≠ q → p ≠ r → q ≠ r → ⟪x p, x q⟫_ℝ = 0 → ⟪x p, x r⟫_ℝ = 0 → ⟪x q, x r⟫_ℝ = 0 →
      p ∉ sel → q ∉ sel → r ∉ sel → ∀ a, a = p ∨ a = q ∨ a = r → ∀ y, v (cosF x a y) ≤ exp (D - 1) := by
  obtain ⟨sel, h1, h2, h3⟩ := selection h0 hR hD hle
  refine ⟨sel, h1, h2, fun p q r hpq hpr hqr opq opr oqr np nq nr a ha y => ?_⟩
  have lt : v (cosF x a y) ≠ exp D := by
    intro h
    have sw : ∀ {a b}, ⟪x a, x b⟫_ℝ = 0 → ⟪x b, x a⟫_ℝ = 0 := fun h => by rwa [real_inner_comm]
    rcases ha with rfl | rfl | rfl
    · rcases h3 _ q r hpq hpr hqr opq opr oqr ⟨y, h⟩ with h | h | h <;> contradiction
    · rcases h3 _ p r hpq.symm hqr hpr (sw opq) oqr opr ⟨y, h⟩ with h | h | h <;> contradiction
    · rcases h3 _ p q hpr.symm hqr.symm hpq (sw opr) (sw oqr) opq ⟨y, h⟩ with h | h | h <;> contradiction
  have := lt_of_le_of_ne (hle a y) lt
  by_cases z : v (cosF x a y) = 0
  · rw [z]; exact zero_le
  · rw [← exp_log z, exp_lt_exp] at this
    rw [← exp_log z, exp_le_exp]; omega

end Specialize
