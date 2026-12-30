import OneGenerator.Statement

/-! # `t^a + t^b = 1` with `a`, `b` of the same parity: no colouring (049, section 3)

Pure algebra in any field `K`, with triples of coordinates and the dot product. -/

namespace OneGenerator

section Algebra
variable {K : Type*} [Field K]

/-- 0 or a signed power of `t`. -/
def Pw (t x : K) : Prop := x = 0 ∨ ∃ n : ℤ, x = t ^ n ∨ x = -t ^ n

/-- What is asked of a colouring `P`: only vectors with coordinates 0 and `± tⁿ`, and only bases in
which the third vector has a coordinate 0. -/
structure Col (t : K) (P : K → K → K → Prop) : Prop where
  orth : ∀ x y z u v w, Pw t x → Pw t y → Pw t z → Pw t u → Pw t v → Pw t w →
    (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
    x * u + y * v + z * w = 0 → P x y z → P u v w → False
  base : ∀ x y z u v w k l m, Pw t x → Pw t y → Pw t z → Pw t u → Pw t v → Pw t w →
    Pw t k → Pw t l → Pw t m →
    (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) → (k ≠ 0 ∨ l ≠ 0 ∨ m ≠ 0) →
    (k = 0 ∨ l = 0 ∨ m = 0) →
    x * u + y * v + z * w = 0 → x * k + y * l + z * m = 0 → u * k + v * l + w * m = 0 →
    P x y z ∨ P u v w ∨ P k l m

variable {t : K} {P : K → K → K → Prop}

theorem Pw.zero : Pw t 0 := Or.inl rfl
theorem Pw.one : Pw t 1 := Or.inr ⟨0, Or.inl (by simp)⟩
theorem Pw.pow {e : K} (he : e = 1 ∨ e = -1) (n : ℤ) : Pw t (e * t ^ n) := by
  rcases he with rfl | rfl
  · exact Or.inr ⟨n, Or.inl (by simp)⟩
  · exact Or.inr ⟨n, Or.inr (by simp)⟩
theorem Pw.sg {e : K} (he : e = 1 ∨ e = -1) : Pw t e := by simpa using Pw.pow (t := t) he 0
theorem neg_sg {e : K} (he : e = 1 ∨ e = -1) : -e = 1 ∨ -e = -1 := by
  rcases he with rfl | rfl <;> simp

theorem Col.swap (h : Col t P) : Col t (fun x y z => P x z y) where
  orth x y z u v w a b c d e f n1 n2 o := h.orth x z y u w v a c b d f e (by tauto) (by tauto)
    (by linear_combination o)
  base x y z u v w k l m a b c d e f g i j n1 n2 n3 hz o1 o2 o3 :=
    h.base x z y u w v k m l a c b d f e g j i (by tauto) (by tauto) (by tauto) (by tauto)
      (by linear_combination o1) (by linear_combination o2) (by linear_combination o3)

theorem Col.swap' (h : Col t P) : Col t (fun x y z => P y x z) where
  orth x y z u v w a b c d e f n1 n2 o := h.orth y x z v u w b a c e d f (by tauto) (by tauto)
    (by linear_combination o)
  base x y z u v w k l m a b c d e f g i j n1 n2 n3 hz o1 o2 o3 :=
    h.base y x z v u w l k m b a c e d f i g j (by tauto) (by tauto) (by tauto) (by tauto)
      (by linear_combination o1) (by linear_combination o2) (by linear_combination o3)

/-- The first axis has the value 1. -/
structure Col1 (t : K) (P : K → K → K → Prop) : Prop extends Col t P where
  axis : P 1 0 0
  ne : t ≠ 0

variable {e f : K}

theorem Col1.swap (h : Col1 t P) : Col1 t (fun x y z => P x z y) := ⟨h.toCol.swap, h.axis, h.ne⟩

theorem sg_sq (he : e = 1 ∨ e = -1) : e * e = 1 := by rcases he with rfl | rfl <;> simp
theorem sg_ne (he : e = 1 ∨ e = -1) : e ≠ 0 := by rcases he with rfl | rfl <;> simp

/-- A ray orthogonal to the first axis has the value 0. -/
theorem Col1.zero (h : Col1 t P) {y z : K} (hy : Pw t y) (hz : Pw t z) (n : y ≠ 0 ∨ z ≠ 0) :
    ¬P 0 y z := fun hp =>
  h.orth 1 0 0 0 y z Pw.one Pw.zero Pw.zero Pw.zero hy hz (by simp) (by tauto) (by ring) h.axis hp

/-- `F(-s,-e) = 1 - F(s,e)`. -/
theorem Col1.mate (h : Col1 t P) (he : e = 1 ∨ e = -1) (s : ℤ) :
    P 1 (-e * t ^ (-s)) 0 ↔ ¬P 1 (e * t ^ s) 0 := by
  have hn := zpow_ne_zero s h.ne
  have d : (1 : K) * 1 + e * t ^ s * (-e * t ^ (-s)) + 0 * 0 = 0 := by
    rw [zpow_neg]; field_simp; linear_combination -sg_sq he
  constructor
  · intro a b
    exact h.orth 1 (e * t ^ s) 0 1 (-e * t ^ (-s)) 0 Pw.one (Pw.pow he s) Pw.zero Pw.one
      (Pw.pow (neg_sg he) _) Pw.zero (by simp) (by simp) d b a
  · intro a
    rcases h.base 1 (e * t ^ s) 0 1 (-e * t ^ (-s)) 0 0 0 1 Pw.one (Pw.pow he s) Pw.zero Pw.one
      (Pw.pow (neg_sg he) _) Pw.zero Pw.zero Pw.zero Pw.one (by simp) (by simp) (by simp) (by simp)
      d (by ring) (by ring) with b | b | b
    · exact absurd b a
    · exact b
    · exact absurd b (h.zero Pw.zero Pw.one (by simp))

/-- The value 1 on an interior ray gives the value 1 on its two projections. -/
theorem Col1.proj (h : Col1 t P) (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) {s u : ℤ}
    (hp : P 1 (e * t ^ s) (f * t ^ u)) : P 1 (e * t ^ s) 0 := by
  by_contra a
  have hn := zpow_ne_zero s h.ne
  exact h.orth 1 (e * t ^ s) (f * t ^ u) 1 (-e * t ^ (-s)) 0 Pw.one (Pw.pow he s) (Pw.pow hf u)
    Pw.one (Pw.pow (neg_sg he) _) Pw.zero (by simp) (by simp)
    (by rw [zpow_neg]; field_simp; linear_combination -sg_sq he) hp ((h.mate he s).2 a)

theorem Col1.proj' (h : Col1 t P) (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) {s u : ℤ}
    (hp : P 1 (e * t ^ s) (f * t ^ u)) : P 1 0 (f * t ^ u) :=
  h.swap.proj hf he hp

/-- One of the two rays of an increasing step has the value 1. -/
theorem Col1.inc (h : Col1 t P) {a k : ℤ} (H : t ^ a + t ^ (a + 2 * k) = 1)
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) (s : ℤ) :
    P 1 (e * t ^ s) (f * t ^ (s + k)) ∨ P 1 (-e * t ^ (-(s - a))) (-f * t ^ (-(s - a - k))) := by
  have ht := h.ne
  have h1 := zpow_ne_zero s ht
  have h2 := zpow_ne_zero a ht
  have h3 := zpow_ne_zero k ht
  have e1 := sg_sq he
  have f1 := sg_sq hf
  have H' : t ^ a + t ^ a * (t ^ k * t ^ k) = 1 := by
    rw [← zpow_add₀ ht, ← zpow_add₀ ht, ← two_mul]; exact H
  have r1 : t ^ (s + k) = t ^ s * t ^ k := zpow_add₀ ht _ _
  have r2 : t ^ (-(s - a)) = t ^ a / t ^ s := by rw [neg_sub, zpow_sub₀ ht]
  have r3 : t ^ (-(s - a - k)) = t ^ a * t ^ k / t ^ s := by
    rw [show -(s - a - k) = a + k - s by ring, zpow_sub₀ ht, zpow_add₀ ht]
  have d1 : (1 : K) * 1 + e * t ^ s * (-e * t ^ (-(s - a))) +
      f * t ^ (s + k) * (-f * t ^ (-(s - a - k))) = 0 := by
    rw [r1, r2, r3]; field_simp
    linear_combination -(t ^ a) * e1 - t ^ a * t ^ k * t ^ k * f1 - H'
  have d2 : (1 : K) * 0 + e * t ^ s * (f * t ^ k) + f * t ^ (s + k) * (-e) = 0 := by rw [r1]; ring
  have d3 : (1 : K) * 0 + -e * t ^ (-(s - a)) * (f * t ^ k) +
      -f * t ^ (-(s - a - k)) * (-e) = 0 := by rw [r2, r3]; ring
  rcases h.base _ _ _ _ _ _ _ _ _ Pw.one (Pw.pow he s) (Pw.pow hf (s + k)) Pw.one
    (Pw.pow (neg_sg he) (-(s - a))) (Pw.pow (neg_sg hf) (-(s - a - k))) Pw.zero (Pw.pow hf k)
    (Pw.sg (neg_sg he)) (by simp) (by simp) (Or.inr (Or.inr (neg_ne_zero.2 (sg_ne he)))) (by simp)
    d1 d2 d3 with b | b | b
  · exact Or.inl b
  · exact Or.inr b
  · exact absurd b (h.zero (Pw.pow hf k) (Pw.sg (neg_sg he)) (Or.inr (neg_ne_zero.2 (sg_ne he))))

/-- (2), first half: `F(s-a,e) ≤ min (F(s,e), G(s+k,f))`. -/
theorem Col1.two (h : Col1 t P) {a k : ℤ} (H : t ^ a + t ^ (a + 2 * k) = 1)
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) (s : ℤ) (hs : P 1 (e * t ^ (s - a)) 0) :
    P 1 (e * t ^ s) 0 ∧ P 1 0 (f * t ^ (s + k)) := by
  rcases h.inc H he hf s with b | b
  · exact ⟨h.proj he hf b, h.proj' he hf b⟩
  · exact absurd hs ((h.mate he _).1 (h.proj (neg_sg he) (neg_sg hf) b))

/-- (2), second half: `G(s-a-k,f) ≤ min (F(s,e), G(s+k,f))`. -/
theorem Col1.two' (h : Col1 t P) {a k : ℤ} (H : t ^ a + t ^ (a + 2 * k) = 1)
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) (s : ℤ) (hs : P 1 0 (f * t ^ (s - a - k))) :
    P 1 (e * t ^ s) 0 ∧ P 1 0 (f * t ^ (s + k)) := by
  rcases h.inc H he hf s with b | b
  · exact ⟨h.proj he hf b, h.proj' he hf b⟩
  · exact absurd hs ((h.swap.mate hf _).1 (h.proj' (neg_sg he) (neg_sg hf) b))

/-- (3): `F(s,e) ≤ F(s+a+b,e')`, any signs. -/
theorem Col1.three (h : Col1 t P) {a k : ℤ} (H : t ^ a + t ^ (a + 2 * k) = 1) {e' : K}
    (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1) (s : ℤ) (hs : P 1 (e * t ^ s) 0) :
    P 1 (e' * t ^ (s + 2 * (a + k))) 0 := by
  have h1 := (h.two H he (Or.inl rfl) (s + a) (by simpa using hs)).2
  have h2 := (h.swap.two H (Or.inl rfl) he' (s + a + k + a) (by simpa using h1)).2
  convert h2 using 3; ring

/-- The return step: if `G(k,f) = 1`, then `F(s+a,e) ≤ F(s,e)`. -/
theorem Col1.ret (h : Col1 t P) {a k : ℤ} (H : t ^ a + t ^ (a + 2 * k) = 1)
    (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) (hG : P 1 0 (f * t ^ k)) (s : ℤ)
    (hs : P 1 (e * t ^ (s + a)) 0) : P 1 (e * t ^ s) 0 := by
  have ht := h.ne
  have h1 := zpow_ne_zero s ht
  have h2 := zpow_ne_zero a ht
  have h3 := zpow_ne_zero k ht
  have e1 := sg_sq he
  have f1 := sg_sq hf
  have H' : t ^ a + t ^ a * (t ^ k * t ^ k) = 1 := by
    rw [← zpow_add₀ ht, ← zpow_add₀ ht, ← two_mul]; exact H
  have r2 : t ^ (-(s + a)) = 1 / (t ^ s * t ^ a) := by rw [zpow_neg, zpow_add₀ ht, one_div]
  have r3 : t ^ (-k) = 1 / t ^ k := by rw [zpow_neg, one_div]
  have d1 : (1 : K) * 1 + e * t ^ s * (-e * t ^ (-(s + a))) + f * t ^ k * (f * t ^ k) = 0 := by
    rw [r2]; field_simp
    linear_combination -e1 + t ^ a * t ^ k * t ^ k * f1 + H'
  have d2 : (1 : K) * 1 + e * t ^ s * 0 + f * t ^ k * (-f * t ^ (-k)) = 0 := by
    rw [r3]; field_simp; linear_combination -f1
  have d3 : (1 : K) * 1 + -e * t ^ (-(s + a)) * 0 + f * t ^ k * (-f * t ^ (-k)) = 0 := by
    rw [r3]; field_simp; linear_combination -f1
  rcases h.base _ _ _ _ _ _ _ _ _ Pw.one (Pw.pow he s) (Pw.pow hf k) Pw.one
    (Pw.pow (neg_sg he) (-(s + a))) (Pw.pow hf k) Pw.one Pw.zero (Pw.pow (neg_sg hf) (-k))
    (by simp) (by simp) (by simp) (by simp) d1 d2 d3 with b | b | b
  · exact h.proj he hf b
  · exact absurd hs ((h.mate he _).1 (h.proj (neg_sg he) hf b))
  · exact absurd hG ((h.swap.mate hf _).1 b)

/-- Closing the chain. -/
theorem Col1.close (h : Col1 t P) {a k : ℤ} (H : t ^ a + t ^ (a + 2 * k) = 1)
    (hG : ∃ f : K, (f = 1 ∨ f = -1) ∧ P 1 0 (f * t ^ k)) : False := by
  obtain ⟨f, hf, hG⟩ := hG
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zpow_zero] at H
    exact zpow_ne_zero (0 + 2 * k) h.ne (by linear_combination H)
  have per : ∀ e : K, (e = 1 ∨ e = -1) → ∀ s, P 1 (e * t ^ (s + a)) 0 ↔ P 1 (e * t ^ s) 0 :=
    fun e he s => ⟨h.ret H he hf hG s,
      fun b => (h.two H he (Or.inl rfl) (s + a) (by simpa using b)).1⟩
  have per' : ∀ e : K, (e = 1 ∨ e = -1) → ∀ n : ℤ, P 1 (e * t ^ (n * a)) 0 ↔ P 1 (e * t ^ (0 : ℤ)) 0 := by
    intro e he n
    induction n with
    | zero => simp
    | succ n ih => rw [← ih, add_mul, one_mul]; exact per e he _
    | pred n ih => rw [← ih, sub_mul, one_mul, ← per e he]; simp
  have up : ∀ e e' : K, (e = 1 ∨ e = -1) → (e' = 1 ∨ e' = -1) → ∀ n : ℕ,
      P 1 (e * t ^ (0 : ℤ)) 0 → P 1 (e' * t ^ (((n : ℤ) + 1) * (2 * (a + k)))) 0 := by
    intro e e' he he' n b
    induction n generalizing e' with
    | zero => simpa using h.three H he he' 0 b
    | succ n ih =>
      have := h.three H (Or.inl rfl) he' _ (ih 1 (Or.inl rfl))
      convert this using 3; push_cast; ring
  have all : ∀ e e' : K, (e = 1 ∨ e = -1) → (e' = 1 ∨ e' = -1) →
      P 1 (e * t ^ (0 : ℤ)) 0 → P 1 (e' * t ^ (0 : ℤ)) 0 := by
    intro e e' he he' b
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 ha)
    have b' := up e e' he he' n b
    have hs : ∃ s : ℤ, (n : ℤ) + 1 = s * a := by
      refine ⟨a.sign, ?_⟩
      rw [Int.sign_mul_self_eq_natAbs, hn]; push_cast; rfl
    obtain ⟨s, hs⟩ := hs
    rw [hs, show s * a * (2 * (a + k)) = s * (2 * (a + k)) * a by ring] at b'
    exact (per' e' he' _).1 b'
  have m := h.mate (e := 1) (Or.inl rfl) 0
  rw [neg_zero] at m
  by_cases b : P 1 (1 * t ^ (0 : ℤ)) 0
  · exact m.1 (all 1 (-1) (Or.inl rfl) (Or.inr rfl) b) b
  · exact b (all (-1) 1 (Or.inr rfl) (Or.inl rfl) (m.2 b))

theorem Col1.false (h : Col1 t P) {a k : ℤ} (H : t ^ a + t ^ (a + 2 * k) = 1) : False := by
  by_cases b : P 1 0 (1 * t ^ k)
  · exact h.close H ⟨1, Or.inl rfl, b⟩
  · refine h.close (a := a + 2 * k) (k := -k) ?_ ⟨-1, Or.inr rfl, (h.swap.mate (Or.inl rfl) k).2 b⟩
    rw [show a + 2 * k + 2 * -k = a by ring, add_comm]; exact H

/-- **No colouring if `t^a + t^b = 1` with `a - b` even**, in any field, for any integers `a`, `b`.
Only bases with a ray in a coordinate plane are used. -/
theorem Col.false (h : Col t P) (ht : t ≠ 0) {a b : ℤ} (hp : a % 2 = b % 2)
    (H : t ^ a + t ^ b = 1) : False := by
  obtain ⟨k, hk⟩ : ∃ k, b = a + 2 * k := ⟨(b - a) / 2, by omega⟩
  subst hk
  rcases h.base 1 0 0 0 1 0 0 0 1 Pw.one Pw.zero Pw.zero Pw.zero Pw.one Pw.zero Pw.zero Pw.zero
    Pw.one (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) with b | b | b
  · exact Col1.false ⟨h, b, ht⟩ H
  · exact Col1.false (P := fun x y z => P y x z) ⟨h.swap', b, ht⟩ H
  · exact Col1.false (P := fun x y z => P z y x) ⟨h.swap.swap'.swap, b, ht⟩ H

end Algebra

end OneGenerator
