import SingleOrbit.Local
import SingleOrbit.Orbit

/-!
# The lemma modulo eight (math-model 061, section 3), for all coefficients

Coordinates `(√d₀ a₀, √d₁ a₁, √d₂ a₂)` with odd whole numbers `aᵢ`: colourable if one `dᵢ` is even, two are odd and
`8 ∤ d₀ + d₁ + d₂`.  The text has `d = (2,1,1)`.
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts ExceptionalProducts

namespace SingleOrbit

/-- The four characters of the odd residues modulo 8, with values in `Bool` (`true` for `-1`):
`α = χ (true, false)`, `β = χ (false, true)` in the text. -/
def χ (c : Bool × Bool) (u : ZMod 8) : Bool :=
  xor (c.1 && (u == 3 || u == 5)) (c.2 && (u == 3 || u == 7))

def IsOdd (u : ZMod 8) : Prop := u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7
instance (u : ZMod 8) : Decidable (IsOdd u) := by unfold IsOdd; infer_instance

theorem chi_mul : ∀ c u v, IsOdd u → IsOdd v → χ c (u * v) = xor (χ c u) (χ c v) := by decide +kernel

/-- For `d₁ + d₂ + d₃ ≠ 0` some pair of characters is `-1` on all odd solutions of `d₁ + d₂ u + d₃ v = 0`. -/
theorem chars : ∀ d1 d2 d3 : ZMod 8, ¬IsOdd d1 → IsOdd d2 → IsOdd d3 → d1 + d2 + d3 ≠ 0 →
    ∃ c c', ∀ u v, IsOdd u → IsOdd v → d1 + d2 * u + d3 * v = 0 → xor (χ c u) (χ c' v) = true := by
  decide +kernel

/-- The converse: for `d₁ + d₂ + d₃ = 0` there is none. -/
theorem no_chars : ∀ d1 d2 d3 : ZMod 8, d1 + d2 + d3 = 0 →
    ¬∃ c c', ∀ u v, IsOdd u → IsOdd v → d1 + d2 * u + d3 * v = 0 → xor (χ c u) (χ c' v) = true := by
  decide +kernel

theorem odd_sq : ∀ u : ZMod 8, IsOdd u → u * u = 1 := by decide +kernel
theorem odd_mul : ∀ u v : ZMod 8, IsOdd u → IsOdd v → IsOdd (u * v) := by decide +kernel
theorem odd_cases : ∀ u : ZMod 8, IsOdd u ∨ u = 0 ∨ u = 2 ∨ u = 4 ∨ u = 6 := by decide +kernel

theorem isOdd_iff (a : ℤ) : IsOdd (a : ZMod 8) ↔ Odd a := by
  have e : ∀ r : ℤ, (a : ZMod 8) = (r : ZMod 8) ↔ a % 8 = r % 8 := fun r => ZMod.intCast_eq_intCast_iff' a r 8
  have e1 := e 1; have e3 := e 3; have e5 := e 5; have e7 := e 7
  push_cast at e1 e3 e5 e7
  unfold IsOdd; rw [e1, e3, e5, e7, Int.odd_iff]; omega

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

/-- The interior ray `p` has a representative `(√d₀ a₀, √d₁ a₁, √d₂ a₂)` with `aᵢ` odd. -/
def OddShape (d : Fin 3 → ℤ) (p : E) : Prop :=
  ∃ (t : ℝ) (a : Fin 3 → ℤ), (∀ i, Odd (a i)) ∧ ∀ i, ⟪b i, p⟫_ℝ = t * (√(d i : ℝ) * a i)

/-- **The lemma modulo eight** (section 3), general coefficients.  `d m` even, the two others odd, all positive,
`d 0 + d 1 + d 2` no multiple of 8. -/
theorem odd_colourable (h0 : ∀ v, x v ≠ 0) (d : Fin 3 → ℤ) (dp : ∀ i, 0 < d i) (m : Fin 3) (dm : Even (d m))
    (dn : ∀ i, i ≠ m → Odd (d i)) (d8 : ¬(8 : ℤ) ∣ d 0 + d 1 + d 2)
    (hx : ∀ v, Interior b (x v) → OddShape b d (x v)) : ∃ c, Colours x c := by
  let y : V → R3 := fun v => co b (x v)
  have y0 : ∀ v, y v ≠ 0 := fun v => co_ne b (h0 v)
  have hy : ∀ v, ∃ (t : ℝ) (a : Fin 3 → ℤ), In (y v) → t ≠ 0 ∧ (∀ i, Odd (a i)) ∧ ∀ i, y v i = t * (√(d i : ℝ) * a i) := by
    intro v
    by_cases iv : In (y v)
    · obtain ⟨t, a, h1, h2⟩ := hx v iv
      refine ⟨t, a, fun _ => ⟨?_, h1, h2⟩⟩
      rintro rfl; exact iv 0 ((h2 0).trans (zero_mul _))
    · exact ⟨0, 0, fun h => absurd h iv⟩
  choose t a H using hy
  -- one product of coordinates
  have pr : ∀ {v w}, In (y v) → In (y w) → ∀ i, y v i * y w i = t v * t w * (d i * a v i * a w i : ℤ) := by
    intro v w iv iw i
    rw [(H v iv).2.2 i, (H w iw).2.2 i]; push_cast
    have : √(d i : ℝ) * √(d i : ℝ) = d i := Real.mul_self_sqrt (by exact_mod_cast (dp i).le)
    linear_combination (t v * t w * a v i * a w i) * this
  obtain ⟨j, l, D3⟩ := ex_D m
  have s8 : ((d m : ZMod 8) + d j + d l) ≠ 0 := by
    have e : d m + d j + d l = d 0 + d 1 + d 2 := by
      revert D3; unfold D; clear * -
      fin_cases m <;> fin_cases j <;> fin_cases l <;> simp <;> ring
    intro q
    apply d8
    rw [← e]; refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1 ?_; push_cast; exact q
  obtain ⟨c, c', hc⟩ := chars (d m) (d j) (d l) (by rw [isOdd_iff]; exact Int.not_odd_iff_even.2 dm)
    ((isOdd_iff _).2 (dn j D3.1.symm)) ((isOdd_iff _).2 (dn l D3.2.1.symm)) s8
  let f : V → Bool := fun v => xor (χ c (a v j * a v m)) (χ c' (a v l * a v m))
  have alt : ∀ {v w}, In (y v) → In (y w) → dot (y v) (y w) = 0 → xor (f v) (f w) = true := by
    intro v w iv iw e
    rw [D3.dot, pr iv iw, pr iv iw, pr iv iw, ← mul_add, ← mul_add] at e
    have e' := (mul_eq_zero.1 e).resolve_left (mul_ne_zero (H v iv).1 (H w iw).1)
    have e2 : (d m * a v m * a w m + d j * a v j * a w j + d l * a v l * a w l : ℤ) = 0 := by exact_mod_cast e'
    have e3 := congrArg (Int.cast : ℤ → ZMod 8) e2
    push_cast at e3
    have o : ∀ i, IsOdd (a v i : ZMod 8) := fun i => (isOdd_iff _).2 ((H v iv).2.1 i)
    have o' : ∀ i, IsOdd (a w i : ZMod 8) := fun i => (isOdd_iff _).2 ((H w iw).2.1 i)
    have k := hc ((a v j * a v m) * (a w j * a w m)) ((a v l * a v m) * (a w l * a w m))
      (odd_mul _ _ (odd_mul _ _ (o _) (o _)) (odd_mul _ _ (o' _) (o' _)))
      (odd_mul _ _ (odd_mul _ _ (o _) (o _)) (odd_mul _ _ (o' _) (o' _))) (by
        have q := odd_sq _ (o m); have q' := odd_sq _ (o' m)
        linear_combination (a v m * a w m : ZMod 8) * e3 - (d m : ZMod 8) * q * (a w m * a w m) - (d m : ZMod 8) * q')
    rw [chi_mul _ _ _ (odd_mul _ _ (o _) (o _)) (odd_mul _ _ (o' _) (o' _)),
      chi_mul _ _ _ (odd_mul _ _ (o _) (o _)) (odd_mul _ _ (o' _) (o' _))] at k
    show xor (xor _ _) (xor _ _) = true
    rw [← k]
    generalize χ c _ = p; generalize χ c' _ = q; generalize χ c _ = r; generalize χ c' _ = s
    revert p q r s; decide
  let S : Set V := {v | In (y v) ∧ f v = true}
  have noOne : ∀ g, ¬One y S g := by
    rintro g ⟨u, w, iu, iw, e, -, -, n1, n2⟩
    have k := alt iu iw e
    have a1 : f u ≠ true := fun q => n1 ⟨iu, q⟩
    have a2 : f w ≠ true := fun q => n2 ⟨iw, q⟩
    simp_all
  suffices ex : ∃ c, Col y c ∧ (∀ v, In (y v) → (v ∈ c ↔ v ∈ S)) ∧ ∀ h, y h m = 0 → h ∉ c by
    obtain ⟨c, hc, -⟩ := ex
    exact ⟨c, colours_of_col b hc⟩
  refine extend y0 m S (fun v h => h.1) ?_ ?_ (fun h _ => noOne _) (fun _ _ _ _ o => absurd o (noOne _))
    (fun _ _ _ _ _ _ _ o => absurd o (noOne _)) ?_
  · rintro v ⟨iv, fv⟩ w ⟨iw, fw⟩ e
    have := alt iv iw e
    simp [fv, fw] at this
  · intro u v w iu iv iw e1 e2 e3
    have k1 := alt iu iv e1; have k2 := alt iu iw e2; have k3 := alt iv iw e3
    exfalso; revert k1 k2 k3
    generalize f u = p; generalize f v = q; generalize f w = r
    revert p q r; decide
  · -- normals of interior rays in the plane `i ≠ m` are never mates: parity
    rintro i hi h h' p p' e ⟨v, ⟨iv, -⟩, z⟩ ⟨w, ⟨iw, -⟩, z'⟩
    obtain ⟨n, D4⟩ := ex_D2 hi
    have q := p.2 m D4.1.symm; have r := p.2 n D4.2.1.symm
    have q' := p'.2 m D4.1.symm; have r' := p'.2 n D4.2.1.symm
    rw [D4.dot, p.1, zero_mul, zero_add] at e
    rw [D4.dot, p.1, mul_zero, zero_add] at z
    rw [D4.dot, p'.1, mul_zero, zero_add] at z'
    have key : y v m * y w m + y v n * y w n = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero q q')
      linear_combination (y w m * y h' m) * z - (y v n * y h n) * z' + (y v n * y w n) * e
    rw [pr iv iw, pr iv iw, ← mul_add] at key
    have e' := (mul_eq_zero.1 key).resolve_left (mul_ne_zero (H v iv).1 (H w iw).1)
    have e2 : (d m * a v m * a w m + d n * a v n * a w n : ℤ) = 0 := by exact_mod_cast e'
    have o1 : Odd (d n * a v n * a w n) := ((dn n D4.2.2.symm).mul ((H v iv).2.1 n)).mul ((H w iw).2.1 n)
    have o2 : Even (d m * a v m * a w m) := (dm.mul_right _).mul_right _
    have := o2.add_odd o1
    rw [e2] at this; exact absurd this (by decide)

/-- **The lemma of the text**: every set whose interior rays have representatives `(√2 a, b, c)`, with `√2` at the
index `m` and `a, b, c` odd whole numbers with signs, is colourable. -/
theorem odd_colourable_two (h0 : ∀ v, x v ≠ 0) (m : Fin 3)
    (hx : ∀ v, Interior b (x v) → ∃ (t : ℝ) (a : Fin 3 → ℤ), (∀ i, Odd (a i)) ∧
      ∀ i, ⟪b i, x v⟫_ℝ = t * ((if i = m then √2 else 1) * a i)) : ∃ c, Colours x c := by
  refine odd_colourable b h0 (fun i => if i = m then 2 else 1) (fun i => by split_ifs <;> norm_num) m (by simp)
    (fun i hi => by simp [hi]) (by fin_cases m <;> simp) fun v iv => ?_
  obtain ⟨t, a, h1, h2⟩ := hx v iv
  refine ⟨t, a, h1, fun i => ?_⟩
  rw [h2]; by_cases q : i = m <;> simp [q]

/-! ### The orbit of `(1/2, 1/4, 1/4)` -/

/-- The triple with `1/2` at the index `m` and `1/4` at the others. -/
noncomputable def half (m : Fin 3) : Fin 3 → ℝ := fun i => if i = m then 1 / 2 else 1 / 4

/-- Every triple of that orbit is `(2a², b², c²) / (4abc)` with odd positive `a, b, c`. -/
theorem half_orbit {m j l : Fin 3} (d : D m j l) {q : Fin 3 → ℝ} (h : Orbit (half m) q) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ Odd a ∧ Odd b ∧ Odd c ∧ 2 * a ^ 2 + b ^ 2 + c ^ 2 = 4 * a * b * c ∧
      q m = a / (2 * b * c) ∧ q j = b / (4 * a * c) ∧ q l = c / (4 * a * b) := by
  have ht : Triple (half m) := by
    refine triple_of d ?_ ?_ ?_ ?_ <;> simp [half, d.1.symm, d.2.1.symm]; norm_num
  induction h with
  | refl => exact ⟨1, 1, 1, by simp [half, d.1.symm, d.2.1.symm]⟩
  | @move i q h ih =>
    obtain ⟨a, b, c, a0, b0, c0, oa, ob, oc, e, h1, h2, h3⟩ := ih
    have T := h.triple ht
    have a0' : (0 : ℝ) < a := by exact_mod_cast a0
    have b0' : (0 : ℝ) < b := by exact_mod_cast b0
    have c0' : (0 : ℝ) < c := by exact_mod_cast c0
    rcases d.cov i with q1 | q1 | q1 <;> subst q1
    · have k : 1 - q i = ((2 * b * c - a : ℤ) : ℝ) / (2 * b * c) := by rw [h1]; push_cast; field_simp
      have p : 0 < 2 * b * c - a := by
        have := T.lt i; have h : 0 < 1 - q i := by linarith
        rw [k, div_pos_iff_of_pos_right (by positivity)] at h; exact_mod_cast h
      have p' : (0 : ℝ) < ((2 * b * c - a : ℤ) : ℝ) := by exact_mod_cast p
      refine ⟨2 * b * c - a, b, c, p, b0, c0, ?_, ob, oc, by linear_combination e, by rw [move_same, k], ?_, ?_⟩
      · rw [mul_assoc]; exact (even_two_mul _).sub_odd oa
      · rw [move_ne d.1.symm, k, h1, h2]; field_simp
      · rw [move_ne d.2.1.symm, k, h1, h3]; field_simp
    · have k : 1 - q i = ((4 * a * c - b : ℤ) : ℝ) / (4 * a * c) := by rw [h2]; push_cast; field_simp
      have p : 0 < 4 * a * c - b := by
        have := T.lt i; have h : 0 < 1 - q i := by linarith
        rw [k, div_pos_iff_of_pos_right (by positivity)] at h; exact_mod_cast h
      have p' : (0 : ℝ) < ((4 * a * c - b : ℤ) : ℝ) := by exact_mod_cast p
      refine ⟨a, 4 * a * c - b, c, a0, p, c0, oa, ?_, oc, by linear_combination e, ?_, by rw [move_same, k], ?_⟩
      · rw [mul_assoc]; exact (show Even (4 * (a * c)) from ⟨2 * (a * c), by ring⟩).sub_odd ob
      · rw [move_ne d.1, k, h1, h2]; field_simp
      · rw [move_ne d.2.2.symm, k, h2, h3]; field_simp
    · have k : 1 - q i = ((4 * a * b - c : ℤ) : ℝ) / (4 * a * b) := by rw [h3]; push_cast; field_simp
      have p : 0 < 4 * a * b - c := by
        have := T.lt i; have h : 0 < 1 - q i := by linarith
        rw [k, div_pos_iff_of_pos_right (by positivity)] at h; exact_mod_cast h
      have p' : (0 : ℝ) < ((4 * a * b - c : ℤ) : ℝ) := by exact_mod_cast p
      refine ⟨a, b, 4 * a * b - c, a0, b0, p, oa, ob, ?_, by linear_combination e, ?_, ?_, by rw [move_same, k]⟩
      · rw [mul_assoc]; exact (show Even (4 * (a * b)) from ⟨2 * (a * b), by ring⟩).sub_odd oc
      · rw [move_ne d.2.1, k, h1, h3]; field_simp
      · rw [move_ne d.2.2, k, h2, h3]; field_simp

/-- A set whose interior rays all lie in the orbit of `(1/2, 1/4, 1/4)` is colourable. -/
theorem half_colourable (h0 : ∀ v, x v ≠ 0) (m : Fin 3) (hx : ∀ v, Interior b (x v) → Orbit (half m) (sq b (x v))) :
    ∃ c, Colours x c := by
  refine odd_colourable_two b h0 m fun v iv => ?_
  obtain ⟨j, l, d⟩ := ex_D m
  obtain ⟨a, r, c, a0, r0, c0, oa, or, oc, e, h1, h2, h3⟩ := half_orbit d (hx v iv)
  have a0' : (0 : ℝ) < a := by exact_mod_cast a0
  have r0' : (0 : ℝ) < r := by exact_mod_cast r0
  have c0' : (0 : ℝ) < c := by exact_mod_cast c0
  let A : Fin 3 → ℤ := fun i => if i = m then a else if i = j then r else c
  have Am : A m = a := by simp [A]
  have Aj : A j = r := by simp [A, d.1.symm]
  have Al : A l = c := by simp [A, d.2.1.symm, d.2.2.symm]
  let s : Fin 3 → ℝ := fun i => if i = m then √2 else 1
  have n : 0 < ‖x v‖ := norm_pos_iff.2 (h0 v)
  let t : ℝ := ‖x v‖ / √(4 * a * r * c)
  have rt : √(4 * a * r * c : ℝ) ^ 2 = 4 * a * r * c := Real.sq_sqrt (by positivity)
  have rp : (0 : ℝ) < √(4 * a * r * c) := Real.sqrt_pos.2 (by positivity)
  have key : ∀ i, co b (x v) i ^ 2 = (t * (s i * A i)) ^ 2 := by
    intro i
    rw [sq_mul b (h0 v), mul_pow, mul_pow, div_pow, rt]
    rcases d.cov i with q | q | q
    · rw [q, h1, Am]; simp only [s, ite_true]
      rw [Real.sq_sqrt (by norm_num)]; field_simp; norm_num
    · rw [q, h2, Aj]; simp only [s, d.1.symm, ite_false]; field_simp
    · rw [q, h3, Al]; simp only [s, d.2.1.symm, ite_false]; field_simp
  have sg : ∀ i, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ co b (x v) i = t * (s i * (ε * A i : ℤ)) := by
    intro i
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (key i) with q | q
    · exact ⟨1, .inl rfl, by rw [q]; push_cast; ring⟩
    · exact ⟨-1, .inr rfl, by rw [q]; push_cast; ring⟩
  choose ε h4 h5 using sg
  refine ⟨t, fun i => ε i * A i, fun i => ?_, h5⟩
  have oA : Odd (A i) := by
    rcases d.cov i with q | q | q <;> rw [q]
    exacts [Am ▸ oa, Aj ▸ or, Al ▸ oc]
  show Odd (ε i * A i)
  rcases h4 i with q | q <;> rw [q] <;> simpa using oA

end SingleOrbit
