import FourBodyDiagonals.Three

/-!
# Arithmetic for the last two sections of 081k: isotropic lines modulo three, expansions in a base, units at five
-/

open Matrix PrimeClearing PrimeRetraction Matrix

namespace FourBodyDiagonals

/-- A rational vector that is not zero has an integral multiple that is not divisible by `p`. -/
theorem primitive {p : ℕ} (hp : p.Prime) {v : Fin 3 → ℚ} (h : v ≠ 0) : ∃ (r : ℚ) (Y : Fin 3 → ℤ), r ≠ 0 ∧ (∀ k, (Y k : ℚ) = r * v k) ∧ ¬∀ k, (p : ℤ) ∣ Y k := by
  -- a multiple with the least sum of absolute values
  let S : Set ℕ := {n | ∃ (r : ℚ) (Y : Fin 3 → ℤ), r ≠ 0 ∧ (∀ k, (Y k : ℚ) = r * v k) ∧ n = (Y 0).natAbs + (Y 1).natAbs + (Y 2).natAbs}
  have ne : S.Nonempty := ⟨_, (v 0).den * (v 1).den * (v 2).den, ![(v 0).num * (v 1).den * (v 2).den, (v 1).num * (v 0).den * (v 2).den, (v 2).num * (v 0).den * (v 1).den],
    by have := (v 0).den_ne_zero; have := (v 1).den_ne_zero; have := (v 2).den_ne_zero; positivity, fun k => by
      have e : ∀ k, (v k) * (v k).den = (v k).num := fun k => Rat.mul_den_eq_num _
      fin_cases k <;> simp <;> [rw [← e 0]; rw [← e 1]; rw [← e 2]] <;> ring, rfl⟩
  classical
  obtain ⟨r, Y, r0, hY, hn⟩ := Nat.find_spec ne
  refine ⟨r, Y, r0, hY, fun d => ?_⟩
  choose Z hZ using d
  have p0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have mem : (Z 0).natAbs + (Z 1).natAbs + (Z 2).natAbs ∈ S := ⟨r / p, Z, div_ne_zero r0 p0, fun k => by
    have := hY k; rw [hZ] at this; push_cast at this; field_simp; linear_combination this, rfl⟩
  have le := Nat.find_min' ne mem
  rw [hn, hZ, hZ, hZ] at le
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at le
  have two := hp.two_le
  have z : (Z 0).natAbs + (Z 1).natAbs + (Z 2).natAbs = 0 := by
    rw [← mul_add, ← mul_add] at le
    by_contra k
    have := Nat.mul_le_mul_right ((Z 0).natAbs + (Z 1).natAbs + (Z 2).natAbs) two
    omega
  refine h (funext fun k => ?_)
  have zk : Z k = 0 := by fin_cases k <;> simp <;> omega
  have := hY k; rw [hZ, zk] at this; push_cast at this
  simpa [r0] using this.symm

/-- Expansion in an orthogonal base. -/
theorem expand {u b c : Fin 3 → ℚ} {l m n : ℚ} (hu : dq u u = l) (hb : dq b b = m) (hc : dq c c = n) (l0 : l ≠ 0) (m0 : m ≠ 0) (n0 : n ≠ 0) (ub : dq u b = 0) (uc : dq u c = 0) (bc : dq b c = 0) :
    (∀ Y k, Y k = dq Y u / l * u k + dq Y b / m * b k + dq Y c / n * c k) ∧ ∀ Y Z, dq Y Z = dq Y u * dq Z u / l + dq Y b * dq Z b / m + dq Y c * dq Z c / n := by
  let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![u, b, c]
  let B : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j => ![u i / l, b i / m, c i / n] j
  have AB : A * B = 1 := by
    have s := fun x y => dq_comm x y
    have e : ∀ x y : Fin 3 → ℚ, ∀ t, x 0 * (y 0 / t) + x 1 * (y 1 / t) + x 2 * (y 2 / t) = dq x y / t := fun x y t => by unfold dq; ring
    ext i j
    rw [mul_apply, Fin.sum_univ_three]
    have i3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have j3 : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases i3 with rfl | rfl | rfl <;> rcases j3 with rfl | rfl | rfl <;> simp only [A, B, Matrix.of_apply, cons_val_zero, cons_val_one, cons_val] <;>
      rw [e] <;> simp [hu, hb, hc, ub, uc, bc, s b u, s c u, s c b, l0, m0, n0]
  have BA := mul_eq_one_comm.1 AB
  have ent : ∀ i j, u i / l * u j + b i / m * b j + c i / n * c j = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun BA i) j
    rw [mul_apply, Fin.sum_univ_three, one_apply] at this
    exact this
  have first : ∀ Y k, Y k = dq Y u / l * u k + dq Y b / m * b k + dq Y c / n * c k := fun Y k => by
    have e : dq Y u / l * u k + dq Y b / m * b k + dq Y c / n * c k = Y 0 * (u 0 / l * u k + b 0 / m * b k + c 0 / n * c k) + Y 1 * (u 1 / l * u k + b 1 / m * b k + c 1 / n * c k) +
        Y 2 * (u 2 / l * u k + b 2 / m * b k + c 2 / n * c k) := by unfold dq; ring
    rw [e, ent, ent, ent]
    fin_cases k <;> simp
  refine ⟨first, fun Y Z => ?_⟩
  have h0 := first Y 0; have h1 := first Y 1; have h2 := first Y 2
  have : dq Y Z = Y 0 * Z 0 + Y 1 * Z 1 + Y 2 * Z 2 := rfl
  rw [this, h0, h1, h2]; unfold dq; ring

/-- A vector at right angles to two others is their cross product up to sign, if the lengths agree. -/
theorem normal_eq {w c d : Fin 3 → ℚ} {n : ℚ} (n0 : n ≠ 0) (ww : dq w w = n) (cr : dq (TwoPrimePentagons.cr c d) (TwoPrimePentagons.cr c d) = n) (wc : dq w c = 0) (wd : dq w d = 0) :
    ∃ s : ℚ, s ^ 2 = 1 ∧ w = s • TwoPrimePentagons.cr c d := by
  obtain ⟨e, he⟩ : ∃ e, e = TwoPrimePentagons.cr c d := ⟨_, rfl⟩
  rw [← he] at cr ⊢
  have z : dq (TwoPrimePentagons.cr w e) (TwoPrimePentagons.cr w e) = 0 := by
    have : TwoPrimePentagons.cr w e = fun i => c i * dq w d - d i * dq w c := by
      rw [he]; funext i; fin_cases i <;> simp [TwoPrimePentagons.cr, dq] <;> ring
    rw [this, wc, wd]; simp [dq]
  rw [TwoPrimePentagons.cr_sq, ww, cr] at z
  have s2 : (dq w e / n) ^ 2 = 1 := by rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 n0)]; linear_combination -z
  refine ⟨dq w e / n, s2, ?_⟩
  have k : dq (w - (dq w e / n) • e) (w - (dq w e / n) • e) = 0 := by
    have : dq (w - (dq w e / n) • e) (w - (dq w e / n) • e) = dq w w - 2 * (dq w e / n) * dq w e + (dq w e / n) ^ 2 * dq e e := by
      unfold dq; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, s2, ww, cr]
    have : dq w e = dq w e / n * n := by rw [div_mul_cancel₀ _ n0]
    have q : dq w e / n * dq w e = n * (dq w e / n) ^ 2 := by field_simp
    linear_combination -2 * q - 2 * n * s2
  have v0 := zero_of_dq k
  ext i; have := v0 i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith

/-- The dot product of integral multiples. -/
theorem dot_mult {v v' : Fin 3 → ℚ} {r r' : ℚ} {Y Y' : Fin 3 → ℤ} (h : ∀ k, (Y k : ℚ) = r * v k) (h' : ∀ k, (Y' k : ℚ) = r' * v' k) : ((dot Y Y' : ℤ) : ℚ) = r * r' * dq v v' := by
  unfold dot dq; push_cast; rw [h, h, h, h', h', h']; ring

/-- `W` and `D` rays give isotropic lines modulo three. -/
theorem iso_dw {v : Fin 3 → ℚ} {r : ℚ} {Y : Fin 3 → ℤ} {n : ℤ} (h : ∀ k, (Y k : ℚ) = r * v k) (n1 : (3 : ℤ) ∣ n) (n2 : ¬(3 : ℤ) ^ 2 ∣ n) (vv : dq v v = n) : (3 : ℤ) ∣ dot Y Y := by
  have d := dot_mult h h
  rw [vv] at d
  have e : (n : ℚ) * r ^ 2 = (dot Y Y : ℤ) := by rw [d]; ring
  have a : At 3 r := RankFourTable.at_of_exact Nat.prime_three (k := n) (by exact_mod_cast n1) (by exact_mod_cast n2) (by rw [e]; exact at_int Nat.prime_three _)
  obtain ⟨m, rfl⟩ := n1
  have := dvd_of_at Nat.prime_three (n := 1) (z := dot Y Y) (at_mul Nat.prime_three (at_int Nat.prime_three m) (at_pow Nat.prime_three a 2)) (by rw [← e]; push_cast; ring)
  simpa using this

/-- A nonintegral `C` ray gives an isotropic line modulo three. -/
theorem iso_c {v : Fin 3 → ℚ} {r : ℚ} {Y : Fin 3 → ℤ} (r0 : r ≠ 0) (h : ∀ k, (Y k : ℚ) = r * v k) (vv : dq v v = 2) (n : ¬AtV 3 v) : (3 : ℤ) ∣ dot Y Y := by
  have d := dot_mult h h
  rw [vv] at d
  have p3 := Nat.prime_three
  have a : At 3 r := by
    rw [← at_sq p3]
    refine at_cancel p3 (n := 2) (by decide) ?_
    rw [show ((2 : ℤ) : ℚ) * r ^ 2 = (dot Y Y : ℤ) by rw [d]; push_cast; ring]; exact at_int p3 _
  by_cases k : (3 : ℤ) ∣ r.num
  · obtain ⟨m, hm⟩ := k
    have rd : r * r.den = 3 * m := by rw [Rat.mul_den_eq_num, hm]; push_cast; ring
    have dd : ((r.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    have a' : At 3 ((m : ℚ) / (r.den : ℤ)) := at_cancel p3 (n := r.den) (by exact_mod_cast a) (by rw [mul_div_cancel₀ _ dd]; exact at_int p3 m)
    have := dvd_of_at p3 (n := 1) (z := dot Y Y) (at_mul p3 (at_int p3 6) (at_pow p3 a' 2)) (by
      have : r = 3 * ((m : ℚ) / (r.den : ℤ)) := by rw [mul_div_assoc', eq_div_iff dd]; exact_mod_cast rd
      rw [d]; conv_lhs => rw [this]
      push_cast; ring)
    simpa using this
  · refine (n fun i => at_cancel p3 (n := r.num) (by exact_mod_cast k) ?_).elim
    have : ((r.num : ℤ) : ℚ) * v i = (r.den * Y i : ℤ) := by push_cast; rw [h, ← Rat.mul_den_eq_num r]; push_cast; ring
    rw [this]; exact at_int p3 _

/-- **Two `B` rays of a base are not both at right angles to one isotropic line.** `Y` is isotropic and not zero modulo three, and `s`, `s'` are multiples of `Y` modulo three, not zero, at right angles
to the integral vectors `b`, `b'`. -/
theorem no_line {u b b' : Fin 3 → ℚ} {a : ℕ} (a3 : ¬(3 : ℤ) ∣ a) (hu : dq u u = 1) (hb : dq b b = a) (hb' : dq b' b' = a) (ub : dq u b = 0) (ub' : dq u b' = 0) (bb : dq b b' = 0) (iu : AtV 3 u) (ib : AtV 3 b)
    (ib' : AtV 3 b') {Y Z Z' : Fin 3 → ℤ} (YY : (3 : ℤ) ∣ dot Y Y) (nY : ¬∀ k, (3 : ℤ) ∣ Y k) (hZ : ∃ l : ℤ, ¬3 ∣ l ∧ ∀ i, 3 ∣ Z i - l * Y i) (hZ' : ∃ l : ℤ, ¬3 ∣ l ∧ ∀ i, 3 ∣ Z' i - l * Y i)
    (bZ : dq b (fun k => Z k) = 0) (bZ' : dq b' (fun k => Z' k) = 0) : False := by
  have p3 := Nat.prime_three
  have a0 : (a : ℚ) ≠ 0 := by exact_mod_cast fun h : a = 0 => a3 (by rw [h]; exact dvd_zero _)
  have D : ∀ {b : Fin 3 → ℚ} {Z : Fin 3 → ℤ}, AtV 3 b → (∃ l : ℤ, ¬3 ∣ l ∧ ∀ i, 3 ∣ Z i - l * Y i) → dq b (fun k => Z k) = 0 → At 3 (dq (fun k => Y k) b / 3) := fun {b Z} ib ⟨l, l3, h⟩ o => by
    choose q hq using h
    refine at_cancel p3 (n := l) (by exact_mod_cast l3) ?_
    have e : (l : ℚ) * (dq (fun k => (Y k : ℚ)) b / 3) = -dq b (fun k => (q k : ℚ)) := by
      have f : ∀ i, (Z i : ℚ) = l * Y i + 3 * q i := fun i => by have : Z i = l * Y i + 3 * q i := by linear_combination hq i
                                                                 rw [this]; push_cast; ring
      unfold dq at o ⊢; beta_reduce at o ⊢; rw [f, f, f] at o; linear_combination (1 / 3) * o
    rw [e]; exact at_neg p3 (at_dq p3 ib fun k => at_int p3 _)
  have d1 := D ib hZ bZ
  have d2 := D ib' hZ' bZ'
  obtain ⟨ex, ey⟩ := expand hu hb hb' one_ne_zero a0 a0 ub ub' bb
  have inv : ∀ {t : ℚ}, At 3 t → At 3 (t / a) := fun {t} h => at_cancel p3 (n := a) (by exact_mod_cast a3) (by
    rw [show ((a : ℤ) : ℚ) * (t / a) = t by push_cast; exact mul_div_cancel₀ _ a0]; exact h)
  have d0 : At 3 (dq (fun k => (Y k : ℚ)) u / 3) := by
    obtain ⟨m, hm⟩ := YY
    have s := ey (fun k => (Y k : ℚ)) fun k => (Y k : ℚ)
    have s' : dq (fun k => (Y k : ℚ)) (fun k => (Y k : ℚ)) = 3 * m := by have : ((dot Y Y : ℤ) : ℚ) = 3 * m := by rw [hm]; push_cast; ring
                                                                         rw [← this]; unfold dq dot; push_cast; rfl
    rw [s'] at s
    refine RankFourTable.at_of_exact p3 (k := 3) (by decide) (by decide) ?_
    have e : ((3 : ℤ) : ℚ) * (dq (fun k => (Y k : ℚ)) u / 3) ^ 2 = m - 3 * ((dq (fun k => (Y k : ℚ)) b / 3) ^ 2 / a) - 3 * ((dq (fun k => (Y k : ℚ)) b' / 3) ^ 2 / a) := by
      push_cast; field_simp at s ⊢; linear_combination -s
    rw [e]
    exact at_sub p3 (at_sub p3 (at_int p3 m) (at_mul p3 (at_int p3 3) (inv (at_pow p3 d1 2)))) (at_mul p3 (at_int p3 3) (inv (at_pow p3 d2 2)))
  refine nY fun k => ?_
  have e := ex (fun k => (Y k : ℚ)) k
  have := dvd_of_at p3 (n := 1) (z := Y k) (at_add p3 (at_add p3 (at_mul p3 d0 (iu k)) (at_mul p3 (inv d1) (ib k))) (at_mul p3 (inv d2) (ib' k))) (by
    beta_reduce at e; rw [e]; push_cast; ring)
  simpa using this

/-- Composition of proportionalities modulo three. -/
theorem prop_trans {X Y Z : Fin 3 → ℤ} (h : ∃ l : ℤ, ¬3 ∣ l ∧ ∀ i, 3 ∣ Y i - l * X i) (k : ∃ l : ℤ, ¬3 ∣ l ∧ ∀ i, 3 ∣ Z i - l * Y i) : ∃ l : ℤ, ¬3 ∣ l ∧ ∀ i, 3 ∣ Z i - l * X i := by
  obtain ⟨l, l3, h⟩ := h; obtain ⟨m, m3, k⟩ := k
  exact ⟨m * l, fun d => (Int.prime_three.dvd_or_dvd d).elim m3 l3, fun i => by
    rw [show Z i - m * l * X i = (Z i - m * Y i) + m * (Y i - l * X i) by ring]; exact dvd_add (k i) (Dvd.dvd.mul_left (h i) _)⟩

/-- Perpendicular isotropic lines modulo three agree. -/
theorem lines_agree {X Y : Fin 3 → ℤ} (nX : ¬∀ k, (3 : ℤ) ∣ X k) (nY : ¬∀ k, (3 : ℤ) ∣ Y k) (XX : (3 : ℤ) ∣ dot X X) (YY : (3 : ℤ) ∣ dot Y Y) (XY : dot X Y = 0) : ∃ l : ℤ, ¬3 ∣ l ∧ ∀ i, 3 ∣ Y i - l * X i := by
  obtain ⟨l, h⟩ := same_line Int.prime_three nX XX YY (by rw [XY]; exact dvd_zero _)
  exact ⟨l, fun d => nY fun i => by have := dvd_add (h i) (Dvd.dvd.mul_right d (X i)); rwa [sub_add_cancel] at this, h⟩

/-- **Section 5**: `6 = U² + 5 v²` makes `U` a unit at five. -/
theorem unit_five {U v : ℚ} (h : U ^ 2 + 5 * v ^ 2 = 6) : ∃ m n : ℤ, ¬5 ∣ m ∧ U * n = m := by
  obtain ⟨r, Y, r0, hY, nY⟩ := primitive Nat.prime_five (v := ![U, v, 1]) fun e => by have := congrFun e 2; simp at this
  have h0 := hY 0; have h1 := hY 1; have h2 := hY 2
  simp at h0 h1 h2
  have e : Y 0 * Y 0 + 5 * (Y 1 * Y 1) = 6 * (Y 2 * Y 2) := by
    have : ((Y 0 * Y 0 + 5 * (Y 1 * Y 1) : ℤ) : ℚ) = ((6 * (Y 2 * Y 2) : ℤ) : ℚ) := by push_cast; rw [h0, h1, h2]; linear_combination r ^ 2 * h
    exact_mod_cast this
  have p5 : Prime (5 : ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.1 Nat.prime_five
  refine ⟨Y 0, Y 2, fun d => nY ?_, by rw [h0, h2]; ring⟩
  have d2 : 5 ∣ Y 2 := by
    have : 5 ∣ 6 * (Y 2 * Y 2) := by rw [← e]; exact dvd_add (Dvd.dvd.mul_right d _) ⟨_, rfl⟩
    rcases p5.dvd_or_dvd this with h | h
    · omega
    · exact (p5.dvd_or_dvd h).elim id id
  have d1 : 5 ∣ Y 1 := by
    obtain ⟨s, hs⟩ := d; obtain ⟨t, ht⟩ := d2
    have : 5 ∣ Y 1 * Y 1 := ⟨6 * (t * t) - s * s, by
      rw [hs, ht] at e
      have : 5 * (Y 1 * Y 1) = 5 * (5 * (6 * (t * t) - s * s)) := by linear_combination e
      omega⟩
    exact (p5.dvd_or_dvd this).elim id id
  intro k; fin_cases k; exacts [d, d1, d2]

end FourBodyDiagonals
