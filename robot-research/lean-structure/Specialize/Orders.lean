import Specialize.Heights

/-!
# Orders of poles in a base, over a field with a binary place (sections 1 and 2 of 070b)

Everything here is about a table `c = g² / (g g)` over a field `F` with a binary place `v`; no real numbers.
-/

open scoped WithZero
open WithZero

namespace Specialize

variable {V : Type} {F : Type*} [Field F] {v : Valuation F ℤᵐ⁰} (hv : BinaryPlace v)

section Units
include hv

theorem unit_sub {t : F} (h : v t = 1) : v (t - 1) ≤ exp (-1 : ℤ) := by
  have := hv.residue t h
  rwa [← exp_zero, lt_exp] at this

theorem two_le : v 2 ≤ exp (-1 : ℤ) := by
  have := hv.two
  rwa [← exp_zero, lt_exp] at this

theorem unit_add {t : F} (h : v t = 1) : v (t + 1) ≤ exp (-1 : ℤ) := by
  rw [show t + 1 = (t - 1) + 2 by ring]
  exact v.map_add_le (unit_sub hv h) (two_le hv)

/-- **The square of a unit is 1 modulo `π²`.** -/
theorem unit_sq {t : F} (h : v (t ^ 2) = 1) : v (t ^ 2 - 1) ≤ exp (-2 : ℤ) := by
  have h' : v t = 1 := by rw [map_pow] at h; exact (pow_eq_one_iff.1 h).resolve_right two_ne_zero
  rw [show t ^ 2 - 1 = (t - 1) * (t + 1) by ring]
  exact mul_le (unit_sub hv h') (unit_add hv h')

end Units

/-- The label of type `i`: 0 at `i`, 1 at the two other places. -/
def lam (i : Fin 3) : Fin 3 → ZMod 2 := fun j => if j = i then 0 else 1

theorem exists_type : ∀ r : Fin 3 → ZMod 2, r ≠ 0 → r ⬝ᵥ r ≠ 1 → ∃ i, r = lam i := by decide +kernel
theorem lam_dot : ∀ i j : Fin 3, lam i ⬝ᵥ lam j = 1 ↔ i ≠ j := by decide

theorem two_others : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ k ≠ i ∧ k ≠ j := by decide
theorem other : ∀ i i' : Fin 3, ∃ j : Fin 3, j ≠ i ∧ j ≠ i' := by decide

theorem sum3 (f : Fin 3 → F) {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) : f i + f j + f k = f 0 + f 1 + f 2 := by
  have h3 : (Finset.univ : Finset (Fin 3)) = {i, j, k} :=
    (by decide : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j → (Finset.univ : Finset (Fin 3)) = {i, j, k}) i j k hij hki hkj
  rw [← Fin.sum_univ_three, h3, Finset.sum_insert (by simp [hij, Ne.symm hki]), Finset.sum_insert (by simp [Ne.symm hkj]),
    Finset.sum_singleton]; ring

variable {c g : V → V → F} {b : Fin 3 → V} (hg : Gram c g b) {h : V → ℤ} {r : V → Fin 3 → ZMod 2} (hL : Labels v c b h r)

section
include hg

theorem Gram.coord (p : V) (i : Fin 3) : c p (b i) = g p (b i) ^ 2 / (g p p * g (b i) (b i)) := hg.cos p (b i)

theorem Gram.sum (p : V) : c p (b 0) + c p (b 1) + c p (b 2) = 1 := by
  have := hg.rep p p
  rw [Fin.sum_univ_three] at this
  have n := hg.ne p; have n0 := hg.ne (b 0); have n1 := hg.ne (b 1); have n2 := hg.ne (b 2)
  rw [hg.coord, hg.coord, hg.coord]
  field_simp at this ⊢; linear_combination -this

theorem Gram.self (p : V) : c p p = 1 := by
  rw [hg.cos, pow_two]; exact div_self (mul_ne_zero (hg.ne p) (hg.ne p))

theorem Gram.sum' (p : V) {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) : c p (b i) + c p (b j) + c p (b k) = 1 := by
  exact (sum3 (fun l => c p (b l)) hij hki hkj).trans (hg.sum p)
end

/-- The ratio `p_i q_i / (p_j q_j)`, which lies in `F`. -/
def rho (g : V → V → F) (b : Fin 3 → V) (p q : V) (i j : Fin 3) : F :=
  g p (b i) * g q (b i) * g (b j) (b j) / (g p (b j) * g q (b j) * g (b i) (b i))

section
include hg

theorem Gram.ne_of {p : V} {i : Fin 3} (h : c p (b i) ≠ 0) : g p (b i) ≠ 0 := fun e => h (by rw [hg.coord, e]; simp)

theorem Gram.rho_sq (p q : V) (i j : Fin 3) : rho g b p q i j ^ 2 = c p (b i) * c q (b i) / (c p (b j) * c q (b j)) := by
  have n := hg.ne p; have n' := hg.ne q; have n0 := hg.ne (b i); have n1 := hg.ne (b j)
  rw [hg.coord, hg.coord, hg.coord, hg.coord, rho]
  by_cases h1 : g p (b j) = 0
  · simp [h1]
  by_cases h2 : g q (b j) = 0
  · simp [h2]
  field_simp

theorem Gram.expand (p q : V) {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (h1 : g p (b j) ≠ 0) (h2 : g q (b j) ≠ 0) :
    c p q = (1 + rho g b p q k j + rho g b p q i j) ^ 2 * (c p (b j) * c q (b j)) := by
  have s : g p q = g p (b i) * g q (b i) / g (b i) (b i) + g p (b j) * g q (b j) / g (b j) (b j) + g p (b k) * g q (b k) / g (b k) (b k) := by
    rw [hg.rep p q, Fin.sum_univ_three]; exact (sum3 (fun l => g p (b l) * g q (b l) / g (b l) (b l)) hij hki hkj).symm
  have n := hg.ne p; have n' := hg.ne q; have n0 := hg.ne (b i); have n1 := hg.ne (b j); have n2 := hg.ne (b k)
  rw [hg.cos p q, hg.coord, hg.coord, s, rho, rho]
  field_simp; ring
end

theorem bit0 : ∀ a : ZMod 2, a ≠ 1 ↔ a = 0 := by decide

section
include hL

theorem Labels.small {p : V} {i : Fin 3} (h0 : r p i = 0) : v (c p (b i)) ≤ exp (h p - 1) := by
  refine lt_exp.1 (lt_of_le_of_ne (hL.cole p i) fun e => ?_)
  rw [hL.coeq, h0] at e; exact zero_ne_one e

theorem Labels.cne {p : V} {i : Fin 3} (h1 : r p i = 1) : c p (b i) ≠ 0 := fun e => by
  have := (hL.coeq p i).2 h1
  rw [e, map_zero] at this; exact exp_ne_zero this.symm
end

section
include hg hL

theorem Labels.zero_iff (p : V) : h p = 0 ↔ r p ⬝ᵥ r p = 1 := by
  rw [← hL.eq, hg.self, map_one, eq_comm (a := (1 : ℤᵐ⁰)), exp_eq_one]; omega

/-- A ray of positive height has a type. -/
theorem Labels.type {p : V} (hp : h p ≠ 0) : ∃ i, r p = lam i :=
  exists_type _ (hL.ne p) fun e => hp ((hL.zero_iff hg p).2 e)

include hv

/-- **Equal types** (section 1): the pole order is at most the sum of the heights minus two. -/
theorem Labels.equal_types {p q : V} {i : Fin 3} (hp : r p = lam i) (hq : r q = lam i) : v (c p q) ≤ exp (h p + h q - 2) := by
  obtain ⟨j, k, hij, hki, hkj⟩ := two_others i
  have pj : r p j = 1 := by rw [hp]; simp [lam, Ne.symm hij]
  have pk : r p k = 1 := by rw [hp]; simp [lam, hki]
  have qj : r q j = 1 := by rw [hq]; simp [lam, Ne.symm hij]
  have qk : r q k = 1 := by rw [hq]; simp [lam, hki]
  have pi : r p i = 0 := by rw [hp]; simp [lam]
  have qi : r q i = 0 := by rw [hq]; simp [lam]
  have ej : v (c p (b j) * c q (b j)) = exp (h p + h q) := by rw [map_mul, (hL.coeq _ _).2 pj, (hL.coeq _ _).2 qj, exp_add]
  have ek : v (c p (b k) * c q (b k)) = exp (h p + h q) := by rw [map_mul, (hL.coeq _ _).2 pk, (hL.coeq _ _).2 qk, exp_add]
  have r1 : v (rho g b p q k j) = 1 := by
    have : v (rho g b p q k j ^ 2) = 1 := by rw [hg.rho_sq, div_eq ek ej, sub_self, exp_zero]
    rw [map_pow] at this; exact (pow_eq_one_iff.1 this).resolve_right two_ne_zero
  have r2 : v (rho g b p q i j) ≤ exp (-1 : ℤ) := by
    apply sq_le
    rw [hg.rho_sq]
    refine (div_le (mul_le (hL.small pi) (hL.small qi)) ej).trans ?_
    rw [exp_le_exp]; omega
  rw [hg.expand p q hij hki hkj (hg.ne_of (hL.cne pj)) (hg.ne_of (hL.cne qj))]
  have s : v (1 + rho g b p q k j + rho g b p q i j) ≤ exp (-1 : ℤ) := by
    rw [add_comm 1]; exact v.map_add_le (unit_add hv r1) r2
  refine (mul_le (le_sq s) ej.le).trans ?_
  rw [exp_le_exp]; omega

omit hv in
/-- **Parity**: if another type occurs, the third squared coordinate is smaller by at least two orders. -/
theorem Labels.parity {p q : V} {i i' : Fin 3} (hp : r p = lam i) (hq : r q = lam i') (hne : i ≠ i') :
    v (c p (b i)) ≤ exp (h p - 2) := by
  obtain ⟨j, hij, hj⟩ := other i i'
  have pj : r p j = 1 := by rw [hp]; simp [lam, hij]
  have qj : r q j = 1 := by rw [hq]; simp [lam, hj]
  have qi : r q i = 1 := by rw [hq]; simp [lam, hne]
  have pi : r p i = 0 := by rw [hp]; simp [lam]
  have ej : v (c p (b j) * c q (b j)) = exp (h p + h q) := by rw [map_mul, (hL.coeq _ _).2 pj, (hL.coeq _ _).2 qj, exp_add]
  have r2 : v (rho g b p q i j) ≤ exp (-1 : ℤ) := by
    apply sq_le
    rw [hg.rho_sq]
    refine (div_le (mul_le (hL.small pi) (hL.cole q i)) ej).trans ?_
    rw [exp_le_exp]; omega
  have e : c p (b i) = rho g b p q i j ^ 2 * (c p (b j) * c q (b j)) / c q (b i) := by
    rw [hg.rho_sq]
    have := hL.cne pj; have := hL.cne qj; have := hL.cne qi; field_simp
  rw [e]
  refine (div_le (mul_le (le_sq r2) ej.le) ((hL.coeq _ _).2 qi)).trans ?_
  rw [exp_le_exp]; omega

omit hv in
/-- Formula (1): for a ray of type `i` the ratio of the two large squared coordinates is `-1 + 1/c`, up to order two. -/
theorem Labels.ratio {p : V} {i j k : Fin 3} (hp : r p = lam i) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hs : v (c p (b i)) ≤ exp (h p - 2)) :
    v (c p (b j) / c p (b k)) = 1 ∧ (h p = 1 → v (c p (b j) / c p (b k) + 1) = exp (-1 : ℤ)) ∧
      (2 ≤ h p → v (c p (b j) / c p (b k) + 1) ≤ exp (-2 : ℤ)) := by
  have pj : r p j = 1 := by rw [hp]; simp [lam, Ne.symm hij]
  have pk : r p k = 1 := by rw [hp]; simp [lam, hki]
  have ej := (hL.coeq _ _).2 pj
  have ek := (hL.coeq _ _).2 pk
  have k0 := hL.cne pk
  have e : c p (b j) / c p (b k) + 1 = 1 / c p (b k) - c p (b i) / c p (b k) := by
    have := hg.sum' p hij hki hkj
    field_simp; linear_combination this
  have v1 : v (1 / c p (b k)) = exp (-h p) := by rw [div_eq (m := 0) (by rw [map_one, exp_zero]) ek, zero_sub]
  have v2 : v (c p (b i) / c p (b k)) ≤ exp (-2 : ℤ) := by
    refine (div_le hs ek).trans ?_; rw [exp_le_exp]; omega
  refine ⟨by rw [div_eq ej ek, sub_self, exp_zero], fun h1 => ?_, fun h2 => ?_⟩
  · rw [e, Valuation.map_sub_eq_of_lt_left v, v1, h1]
    rw [v1, h1]; exact lt_of_le_of_lt v2 (by rw [exp_lt_exp]; omega)
  · rw [e]; refine v.map_sub_le ?_ v2
    rw [v1, exp_le_exp]; omega

/-- **Heights one and larger heights never occur in the same type**, if another type occurs. -/
theorem Labels.same_height {p q u : V} {i i' : Fin 3} (hp : r p = lam i) (hq : r q = lam i) (hu : r u = lam i') (hne : i ≠ i')
    (h1 : h p = 1) : ¬2 ≤ h q := by
  intro h2
  obtain ⟨j, k, hij, hki, hkj⟩ := two_others i
  obtain ⟨p1, p2, -⟩ := hL.ratio hg hp hij hki hkj (hL.parity hg hp hu hne)
  obtain ⟨q1, -, q2⟩ := hL.ratio hg hq hij hki hkj (hL.parity hg hq hu hne)
  have one : ∀ {a l}, r a = lam i → l ≠ i → r a l = 1 := fun {a l} e hl => by rw [e]; simp [lam, hl]
  have pj := hL.cne (one hp (Ne.symm hij)); have pk := hL.cne (one hp hki)
  have qj := hL.cne (one hq (Ne.symm hij)); have qk := hL.cne (one hq hki)
  let ρ : F := g p (b j) * g q (b k) / (g p (b k) * g q (b j))
  have e : ρ ^ 2 = c p (b j) / c p (b k) / (c q (b j) / c q (b k)) := by
    have := hg.ne_of pj; have := hg.ne_of pk; have := hg.ne_of qj; have := hg.ne_of qk
    have := hg.ne p; have := hg.ne q; have := hg.ne (b j); have := hg.ne (b k)
    simp only [ρ]; rw [hg.coord, hg.coord, hg.coord, hg.coord]; field_simp
  have s := unit_sq hv (t := ρ) (by rw [e, map_div₀, p1, q1, div_one])
  have d : c p (b j) / c p (b k) + 1 = (c q (b j) / c q (b k)) * (ρ ^ 2 - 1) + (c q (b j) / c q (b k) + 1) := by
    rw [e]; field_simp; ring
  have : v (c p (b j) / c p (b k) + 1) ≤ exp (-2 : ℤ) := by
    rw [d]; refine v.map_add_le ?_ (q2 h2)
    rw [map_mul, q1, one_mul]; exact s
  rw [p2 h1, exp_le_exp] at this; omega

/-- **All three types** (section 3): the three ratios multiply to a square of `F`, so `t₀ + t₁ + t₂ = 2` modulo `π²`, where
`t = ratio + 1`. -/
theorem Labels.three_types {w : Fin 3 → V} (hw : ∀ i, r (w i) = lam i) : ∃ t : Fin 3 → F,
    (∀ i, h (w i) = 1 → v (t i) = exp (-1 : ℤ)) ∧ (∀ i, 2 ≤ h (w i) → v (t i) ≤ exp (-2 : ℤ)) ∧
    ((∀ i, 1 ≤ h (w i)) → v (t 0 + t 1 + t 2 - 2) ≤ exp (-2 : ℤ)) := by
  have par : ∀ i, v (c (w i) (b i)) ≤ exp (h (w i) - 2) := fun i =>
    hL.parity hg (hw i) (hw (i + 1)) (by revert i; decide)
  have ra := fun i => hL.ratio hg (hw i) (j := i + 1) (k := i + 2) (by revert i; decide) (by revert i; decide) (by revert i; decide) (par i)
  refine ⟨fun i => c (w i) (b (i + 1)) / c (w i) (b (i + 2)) + 1, fun i => (ra i).2.1, fun i => (ra i).2.2, fun pos => ?_⟩
  have one : ∀ i l, l ≠ i → c (w i) (b l) ≠ 0 := fun i l hl => hL.cne (by rw [hw]; simp [lam, hl])
  have t1 : ∀ i, v (c (w i) (b (i + 1)) / c (w i) (b (i + 2)) + 1) ≤ exp (-1 : ℤ) := fun i => by
    rcases (pos i).eq_or_lt with h | h
    · exact ((ra i).2.1 h.symm).le
    · refine ((ra i).2.2 h).trans ?_; rw [exp_le_exp]; omega
  have a0 := t1 0; have a1 := t1 1; have a2 := t1 2
  have u0 := (ra 0).1; have u1 := (ra 1).1; have u2 := (ra 2).1
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at a0 a1 a2 u0 u1 u2 ⊢
  let q : F := g (w 0) (b 1) * g (w 1) (b 2) * g (w 2) (b 0) / (g (w 0) (b 2) * g (w 1) (b 0) * g (w 2) (b 1))
  have e : q ^ 2 = c (w 0) (b 1) / c (w 0) (b 2) * (c (w 1) (b 2) / c (w 1) (b 0)) * (c (w 2) (b 0) / c (w 2) (b 1)) := by
    have := hg.ne_of (one 0 1 (by decide)); have := hg.ne_of (one 0 2 (by decide)); have := hg.ne_of (one 1 2 (by decide))
    have := hg.ne_of (one 1 0 (by decide)); have := hg.ne_of (one 2 0 (by decide)); have := hg.ne_of (one 2 1 (by decide))
    have := hg.ne (w 0); have := hg.ne (w 1); have := hg.ne (w 2); have := hg.ne (b 0); have := hg.ne (b 1); have := hg.ne (b 2)
    simp only [q]; rw [hg.coord, hg.coord, hg.coord, hg.coord, hg.coord, hg.coord]; field_simp
  have s := unit_sq hv (t := q) (by rw [e, map_mul, map_mul, u0, u1, u2, one_mul, one_mul])
  rw [e] at s
  generalize c (w 0) (b 1) / c (w 0) (b 2) = x0 at *
  generalize c (w 1) (b 2) / c (w 1) (b 0) = x1 at *
  generalize c (w 2) (b 0) / c (w 2) (b 1) = x2 at *
  rw [show x0 + 1 + (x1 + 1) + (x2 + 1) - 2 = (x0 * x1 * x2 - 1) + ((x0 + 1) * (x1 + 1) + (x0 + 1) * (x2 + 1) +
    ((x1 + 1) * (x2 + 1) - (x0 + 1) * (x1 + 1) * (x2 + 1))) by ring]
  have m : ∀ {a b : F}, v a ≤ exp (-1 : ℤ) → v b ≤ exp (-1 : ℤ) → v (a * b) ≤ exp (-2 : ℤ) := fun h k => mul_le h k
  refine v.map_add_le s (v.map_add_le (v.map_add_le (m a0 a1) (m a0 a2)) (v.map_sub_le (m a1 a2) ?_))
  refine (mul_le (m a0 a1) a2).trans ?_; rw [exp_le_exp]; omega
end

/-! ### The order of 2 -/

section
include hv

theorem two_of_ones {t : Fin 3 → F} (ht : ∀ i, v (t i) = exp (-1 : ℤ)) (hs : v (t 0 + t 1 + t 2 - 2) ≤ exp (-2 : ℤ)) :
    v 2 = exp (-1 : ℤ) := by
  obtain ⟨π, hπ⟩ := hv.uniformizer
  have π0 : π ≠ 0 := fun h => by rw [h, map_zero] at hπ; exact exp_ne_zero hπ.symm
  have u : ∀ i, v (t i / π - 1) ≤ exp (-1 : ℤ) := fun i => unit_sub hv (by rw [div_eq (ht i) hπ, sub_self, exp_zero])
  have e : v (t 0 + t 1 + t 2) = exp (-1 : ℤ) := by
    have : t 0 + t 1 + t 2 = π * (1 + (2 + (t 0 / π - 1) + ((t 1 / π - 1) + (t 2 / π - 1)))) := by field_simp; ring
    rw [this, map_mul, hπ, Valuation.map_add_eq_of_lt_left, map_one, mul_one]
    rw [map_one]
    refine lt_of_le_of_lt (v.map_add_le (v.map_add_le (two_le hv) (u 0)) (v.map_add_le (u 1) (u 2))) ?_
    rw [exp_lt_one_iff]; omega
  rw [show (2 : F) = (t 0 + t 1 + t 2) - (t 0 + t 1 + t 2 - 2) by ring, Valuation.map_sub_eq_of_lt_left v, e]
  rw [e]; exact lt_of_le_of_lt hs (by rw [exp_lt_exp]; omega)

theorem two_of_two {t : Fin 3 → F} {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hi : v (t i) = exp (-1 : ℤ))
    (hj : v (t j) = exp (-1 : ℤ)) (hk : v (t k) ≤ exp (-2 : ℤ)) (hs : v (t 0 + t 1 + t 2 - 2) ≤ exp (-2 : ℤ)) :
    v 2 ≤ exp (-2 : ℤ) := by
  obtain ⟨π, hπ⟩ := hv.uniformizer
  have π0 : π ≠ 0 := fun h => by rw [h, map_zero] at hπ; exact exp_ne_zero hπ.symm
  have u : ∀ {s}, v s = exp (-1 : ℤ) → v (s / π - 1) ≤ exp (-1 : ℤ) := fun h => unit_sub hv (by rw [div_eq h hπ, sub_self, exp_zero])
  have e : v (t i + t j) ≤ exp (-2 : ℤ) := by
    have : t i + t j = π * (2 + ((t i / π - 1) + (t j / π - 1))) := by field_simp; ring
    rw [this]; exact mul_le hπ.le (v.map_add_le (two_le hv) (v.map_add_le (u hi) (u hj)))
  have s : t 0 + t 1 + t 2 = t i + t j + t k := (sum3 t hij hki hkj).symm
  rw [show (2 : F) = (t i + t j + t k) - (t 0 + t 1 + t 2 - 2) by rw [s]; ring]
  exact v.map_sub_le (v.map_add_le e hk) hs
end

end Specialize
