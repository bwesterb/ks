import ComponentsAtThree.Colour
import ComponentsAtThree.Phases

/-!
# The `C` turns, and coordinates of a `C, W` component (081j)
-/

open scoped InnerProductSpace
open Matrix IntegralTurns SimpleGraph TriangleRules BowTies FrameRings DyadicAngles FiveLabels PrimeClearing TwoForests RankFourTable ConnectedUnits

namespace ComponentsAtThree

/-! ### Integral at two -/

/-- A rational vector whose squared length is integral at 2 is integral at 2. -/
theorem at_two {u : Fin 3 → ℚ} (h : At 2 (dq u u)) : AtV 2 u := by
  have down : ∀ k : ℕ, AtV 2 (((2 : ℕ) : ℚ) ^ (k + 1) • u) → AtV 2 (((2 : ℕ) : ℚ) ^ k • u) := fun k a => by
    obtain ⟨N, Y, hN, hY⟩ := odd_multiple a
    have e : ((Y 0 * Y 0 + Y 1 * Y 1 + Y 2 * Y 2 : ℤ) : ℚ) = ((2 : ℕ) : ℚ) ^ 2 * (((N * N * 4 ^ k : ℤ) : ℚ) * dq u u) := by
      push_cast; rw [hY, hY, hY]; simp only [Pi.smul_apply, smul_eq_mul, dq]; push_cast
      rw [show (4 : ℚ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]; ring
    have d := dvd_of_at (q := 2) Nat.prime_two (n := 2) (at_mul Nat.prime_two (at_int Nat.prime_two _) h) e
    have s : ∀ k : ℤ, k * k % 4 = 1 ∧ k % 2 = 1 ∨ k * k % 4 = 0 ∧ k % 2 = 0 := fun k => by
      rcases Int.emod_two_eq_zero_or_one k with e | e
      · right; obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
        exact ⟨by rw [hm, show 2 * m * (2 * m) = 4 * (m * m) by ring]; omega, e⟩
      · left; obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
        exact ⟨by rw [hm, show (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 by ring]; omega, e⟩
    have ev : ∀ i, Y i % 2 = 0 := by
      have a := s (Y 0); have b := s (Y 1); have c := s (Y 2)
      push_cast at d
      intro i; fin_cases i <;> simp <;> omega
    intro i
    obtain ⟨m, hm⟩ : ∃ m, Y i = 2 * m := ⟨Y i / 2, by have := ev i; omega⟩
    refine at_cancel Nat.prime_two (n := N) (by push_cast; omega) ?_
    have := hY i
    rw [hm] at this; simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [show (N : ℚ) * (((2 : ℕ) : ℚ) ^ k * u i) = m by push_cast at this ⊢; rw [pow_succ] at this; linear_combination -(1 / 2) * this]
    exact at_int Nat.prime_two m
  obtain ⟨k, hk⟩ := exists_level (q := 2) (by exact Nat.prime_two) u
  induction k with
  | zero => simpa using hk
  | succ k ih => exact ih (down k hk)

section
variable {V : Type} {x : V → E} {a : ℕ} {L : V → Lab} {y : V → Fin 3 → ℚ} (R : Rep x a L y)
include R

/-- **The turns at `C`** (section 2): the denominator of `4 cos² - 2` is a positive power of three, and the doubled phase is up to sign and inversion a power of `(1 + 2 √-2) / 3`
(this is the statement about its real part `cos 2θ = 2 cos² - 1`). -/
theorem C_turn (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4) (con : ∀ u v, L u = .A → L v = .A → Link x (fun v => L v = .A) u v)
    {v u w : V} (t : TurnAt x v u w) (lv : L v = .C) : ∃ c : ℚ, (c : ℝ) = sqCos (x u) (x w) ∧
      ∃ k : ℕ, 1 ≤ k ∧ (4 * c - 2).den = 3 ^ k ∧ ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (2 * c - 1) * 3 ^ k = e * (((⟨1, 2⟩ : ℤ√(-2)) ^ k).re : ℤ) := by
  obtain ⟨z, hz⟩ := exists_wholeCoordinates R.crit.1 hr
  have tt : FiveClasses.IsTurn x v u w := ⟨t.left, t.right, t.ne, t.not_orth⟩
  have lab : HasLabel x v 2 := by have := R.hasLabel v; rwa [lv] at this
  obtain ⟨r, -, hr2⟩ := (turn_label R.crit hz tt lab.1).2 lab
  have ca : Real.cos (FiveClasses.turnAngle x u w) ^ 2 = sqCos (x u) (x w) := FiveClasses.cos_angle_sq _ _
  have v0 : ∀ v, ((val a (L v) : ℕ) : ℚ) ≠ 0 := fun v => by have := R.sqa.ne_zero; exact_mod_cast (by cases L v <;> simp [val, this])
  have c0 : sqCos (x u) (x w) ≠ 0 := fun h => by
    rw [R.cos] at h
    have h : TwoPrimePentagons.co (y u) (y w) = 0 := by exact_mod_cast h
    unfold TwoPrimePentagons.co at h
    rw [R.len, R.len, div_eq_zero_iff] at h
    exact t.not_orth ((R.orth u w).1 (pow_eq_zero_iff two_ne_zero |>.1 (h.resolve_right (mul_ne_zero (v0 u) (v0 w)))))
  refine ⟨TwoPrimePentagons.co (y u) (y w), (R.cos u w).symm, phase_power (r := r) ?_ (fun p pp p3 => ?_) ?_⟩
  · have : ((TwoPrimePentagons.co (y u) (y w) * (1 + 2 * r ^ 2) : ℚ) : ℝ) = (1 : ℚ) := by
      push_cast; rw [← R.cos, ← ca]
      have hr2 : Real.tan (FiveClasses.turnAngle x u w) ^ 2 = 2 * r ^ 2 := by rw [hr2]; norm_num
      rw [← hr2]
      have h0 : Real.cos (FiveClasses.turnAngle x u w) ≠ 0 := fun h => c0 (by rw [← ca, h]; norm_num)
      rw [Real.tan_eq_sin_div_cos]; field_simp; linarith [Real.sin_sq_add_cos_sq (FiveClasses.turnAngle x u w)]
    exact_mod_cast this
  · by_cases p2 : p = 2
    · subst p2
      have d := at_sq pp |>.2 (at_dq pp (R.two u) (R.two w))
      have a1 : L u ≠ .B := (R.types v u t.left).2.2.2.2 lv
      have a2 : L w ≠ .B := (R.types v w t.right).2.2.2.2 lv
      obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℚ) * ((val a (L u) : ℕ) * (val a (L w) : ℕ)) = 36 := by
        revert a1 a2; cases L u <;> cases L w <;> simp only [val, ne_eq, not_true, not_false_iff, false_imp_iff, true_imp_iff, reduceCtorEq] <;> push_cast
        exacts [⟨36, by norm_num⟩, ⟨18, by norm_num⟩, ⟨6, by norm_num⟩, ⟨12, by norm_num⟩, ⟨18, by norm_num⟩, ⟨9, by norm_num⟩, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩,
          ⟨6, by norm_num⟩, ⟨3, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨12, by norm_num⟩, ⟨6, by norm_num⟩, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩]
      refine at_cancel pp (n := 9) (by decide) ?_
      have e : ((9 : ℤ) : ℚ) * (4 * TwoPrimePentagons.co (y u) (y w)) = m * dq (y u) (y w) ^ 2 := by
        unfold TwoPrimePentagons.co
        rw [R.len, R.len, mul_div_assoc', mul_div_assoc', div_eq_iff (mul_ne_zero (v0 u) (v0 w))]; push_cast; linear_combination (-(dq (y u) (y w) ^ 2)) * hm
      rw [e]; exact at_mul pp (at_int pp m) d
    · obtain ⟨P, hP⟩ := exists_over pp
      have := C_still R hr h4 con pp (by have := pp.two_le; omega) hP v u w t lv
      rw [R.cos, rat_mem pp hP] at this
      exact at_mul pp (by exact_mod_cast at_int pp 4) this
  · obtain ⟨q, hq, qa, q5, T⟩ := R.turns hr h4
    obtain ⟨O, hO⟩ := exists_over Nat.prime_three
    obtain ⟨P, hP⟩ := exists_over hq
    have := (T O P hO hP).three_col v u w t (Or.inr lv)
    rwa [R.cos, rat_mem Nat.prime_three hO] at this

/-! ### Section 3 -/

/-- Rays in frames at distance zero have an integral dot product. -/
theorem dot_of_rel (hx : IsRays x) (Ax : Axes x) {p : ℕ} (pp : p.Prime) {P : ValuationSubring ℝ} (hP : Over p P) {u v : V} {F G : Frame (orthGraph x)} (hF : u ∈ F) (hG : v ∈ G)
    (r : (realSystem hx Ax).Rel P F G) : At p (dq (y u) (y v)) := by
  have m := cos_of_rel hx Ax hF hG r
  rw [R.cos, rat_mem pp hP] at m
  have l0 : ∀ v, dq (y v) (y v) ≠ 0 := fun v => by
    rw [R.len]; have := R.sqa.ne_zero
    exact_mod_cast (by cases L v <;> simp [val, this])
  rw [← at_sq pp]
  have e : dq (y u) (y v) ^ 2 = ((val a (L u) * val a (L v) : ℕ) : ℤ) * TwoPrimePentagons.co (y u) (y v) := by
    unfold TwoPrimePentagons.co
    have k := mul_ne_zero (l0 u) (l0 v)
    have : (((val a (L u) * val a (L v) : ℕ) : ℤ) : ℚ) = dq (y u) (y u) * dq (y v) (y v) := by rw [R.len, R.len]; push_cast; ring
    rw [this, mul_div_cancel₀ _ k]
  rw [e]; exact at_mul pp (at_int pp _) m

/-- A ray of the component of `o` in `C, W`, or a neighbour of one. -/
def Near (x : V → E) (L : V → Lab) (o v : V) : Prop := ∃ u, Link x (fun v => L v = .C ∨ L v = .W) o u ∧ (L u = .C ∨ L u = .W) ∧ (v = u ∨ ⟪x u, x v⟫_ℝ = 0)

theorem link_symm {S : V → Prop} {u v : V} (h : Link x S u v) : Link x S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact Relation.ReflTransGen.head ⟨R.symm' h.1, h.2.2, h.2.1⟩ ih

/-- The dot products of these rays are integral at all primes but three. -/
theorem near_dots (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4) (con : ∀ u v, L u = .A → L v = .A → Link x (fun v => L v = .A) u v) {o : V} {u v : V}
    (hu : Near x L o u) (hv : Near x L o v) {p : ℕ} (pp : p.Prime) (p3 : p ≠ 3) : At p (dq (y u) (y v)) := by
  have hx := R.crit.1.isRays
  obtain ⟨Ax⟩ := exists_axes hx
  by_cases p2 : p = 2
  · subst p2; exact at_dq pp (R.two u) (R.two v)
  have p4 : p ≠ 4 := by rintro rfl; revert pp; decide
  have big : 3 < p := by have := pp.two_le; omega
  obtain ⟨P, hP⟩ := exists_over pp
  have Eqv := (realSystem hx Ax).rel_equiv (O := P)
  have f4 : ∀ m : ℤ, (((m : ℚ) / ((4 : ℤ) : ℚ) : ℚ) : ℝ) ∈ P := fun m => (rat_mem pp hP _).2 (at_frac R pp fun h => by
    have := Nat.le_of_dvd (by omega) (show p ∣ 4 by exact_mod_cast h); omega)
  have st : ∀ v F G, (L v = .C ∨ L v = .W) → v ∈ F → v ∈ G → (realSystem hx Ax).Rel P F G := fun v F G l h k => rel_of_turns hx Ax h k fun y z t => by
    rcases l with l | l
    · exact C_still R hr h4 con pp big hP v y z t l
    · by_cases e : L y = L z
      · rw [(R.atW v y z t l).1 e]; have := f4 1; push_cast at this; exact this
      · rw [(R.atW v y z t l).2 e]; have := f4 3; push_cast at this; exact this
  have rel : ∀ {u v}, Link x (fun v => L v = .C ∨ L v = .W) u v → (L u = .C ∨ L u = .W) → ∀ {F G : Frame (orthGraph x)}, u ∈ F → v ∈ G → (realSystem hx Ax).Rel P F G := fun {u v} h lu => by
    induction h with
    | refl => exact fun hF hG => st _ _ _ lu hF hG
    | tail _ h ih =>
      intro F G hF hG
      obtain ⟨-, K, k1, k2⟩ := frame_with hx h.1
      exact Eqv.trans (ih hF k1) (st _ _ _ h.2.2 k2 hG)
  have fr : ∀ {v}, Near x L o v → ∃ u F, Link x (fun v => L v = .C ∨ L v = .W) o u ∧ (L u = .C ∨ L u = .W) ∧ u ∈ F ∧ v ∈ F := fun {v} ⟨u, h1, h2, h3⟩ => by
    rcases h3 with rfl | h3
    · obtain ⟨s, _, h, -⟩ := R.crit.tight.base v
      obtain ⟨-, F, hF, -⟩ := frame_with hx h
      exact ⟨v, F, h1, h2, hF, hF⟩
    · obtain ⟨-, F, hF, hF'⟩ := frame_with hx h3
      exact ⟨u, F, h1, h2, hF, hF'⟩
  obtain ⟨u', F, h1, h2, h3, h3'⟩ := fr hu
  obtain ⟨v', G, k1, k2, k3, k3'⟩ := fr hv
  have back := link_symm R h1
  exact dot_of_rel R hx Ax pp hP h3' k3' (rel (back.trans k1) h2 h3 k3)

set_option maxHeartbeats 2000000 in
/-- **Section 3**: the component of `o` in `C, W` together with all its neighbours has coordinates in `ℤ[1/3]³` in which every `A` neighbour is a coordinate axis, and every `C` ray of the component
with such a neighbour is a face diagonal. -/
theorem component_coordinates (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4) (con : ∀ u v, L u = .A → L v = .A → Link x (fun v => L v = .A) u v) (o : V) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℚ, M * Mᵀ = 1 ∧ (∀ v, Near x L o v → ∀ q : ℕ, q.Prime → q ≠ 3 → AtV q (M *ᵥ y v)) ∧
      ∀ u c, L u = .A → L c = .C → Link x (fun v => L v = .C ∨ L v = .W) o c → ⟪x u, x c⟫_ℝ = 0 →
        (∃ i, ∀ j, (M *ᵥ y u) j ^ 2 = if j = i then 1 else 0) ∧ ∃ i, ∀ j, (M *ᵥ y c) j ^ 2 = if j = i then 0 else 1 := by
  have hx := R.crit.1.isRays
  obtain ⟨Ax⟩ := exists_axes hx
  by_cases ex : ∃ u c, L u = .A ∧ L c = .C ∧ Link x (fun v => L v = .C ∨ L v = .W) o c ∧ ⟪x u, x c⟫_ℝ = 0
  swap
  · have := R.crit.finite
    have := Fintype.ofFinite {v // Near x L o v}
    obtain ⟨M, hM, h⟩ := (proposition (fun v : {v // Near x L o v} => y v.1) {3}).2 fun q hq q3 u v => near_dots R hr h4 con u.2 v.2 hq (by simpa using q3)
    exact ⟨M, hM, fun v hv q hq q3 => h q hq (by simpa using q3) ⟨v, hv⟩, fun u c a b d e => (ex ⟨u, c, a, b, d, e⟩).elim⟩
  obtain ⟨u1, c1, lu1, lc1, k1, o1⟩ := ex
  have L1 : ∀ {u l}, L u = l → dq (y u) (y u) = (val a l : ℕ) := fun {u l} h => by rw [R.len, h]
  have aa : dq (y u1) (y u1) = 1 := by rw [L1 lu1]; simp [val]
  have cc : dq (y c1) (y c1) = 2 := by rw [L1 lc1]; simp [val]
  have ac : dq (y u1) (y c1) = 0 := (R.orth _ _).2 o1
  obtain ⟨e, he⟩ : ∃ e, e = TwoPrimePentagons.cr (y u1) (y c1) := ⟨_, rfl⟩
  have ee : dq e e = 2 := by rw [he, TwoPrimePentagons.cr_sq, aa, cc, ac]; norm_num
  have ae : dq (y u1) e = 0 := by rw [he]; simp [TwoPrimePentagons.cr, dq]; ring
  have ce : dq (y c1) e = 0 := by rw [he]; simp [TwoPrimePentagons.cr, dq]; ring
  let M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![y u1, (1 / 2 : ℚ) • (y c1 + e), (1 / 2 : ℚ) • (y c1 - e)]
  have row : ∀ u, M *ᵥ u = ![dq (y u1) u, (dq (y c1) u + dq e u) / 2, (dq (y c1) u - dq e u) / 2] := fun u => by
    funext k; rw [mulVec_apply]; fin_cases k <;> simp [M, dq] <;> ring
  have orth : M * Mᵀ = 1 := by
    have c := fun x y => dq_comm x y
    ext i j
    have : (M * Mᵀ) i j = (M *ᵥ (M j)) i := by rw [mulVec_apply, mul_apply, Fin.sum_univ_three]; rfl
    rw [this, row]
    have d1 : ∀ u v w : Fin 3 → ℚ, dq u ((1 / 2 : ℚ) • (v + w)) = (dq u v + dq u w) / 2 := fun u v w => by simp [dq]; ring
    have d2 : ∀ u v w : Fin 3 → ℚ, dq u ((1 / 2 : ℚ) • (v - w)) = (dq u v - dq u w) / 2 := fun u v w => by simp [dq]; ring
    have m0 : M 0 = y u1 := rfl
    have m1 : M 1 = (1 / 2 : ℚ) • (y c1 + e) := rfl
    have m2 : M 2 = (1 / 2 : ℚ) • (y c1 - e) := rfl
    have j3 : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    have i3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases j3 with rfl | rfl | rfl <;> [rw [m0]; rw [m1]; rw [m2]] <;> simp only [d1, d2, aa, cc, ac, ee, ae, ce, c (y c1) (y u1), c e (y u1), c e (y c1)] <;>
      rcases i3 with rfl | rfl | rfl <;> simp <;> norm_num
  have nA : ∀ {u c}, Link x (fun v => L v = .C ∨ L v = .W) o c → L c = .C → ⟪x u, x c⟫_ℝ = 0 → Near x L o u := fun h l k => ⟨_, h, Or.inl l, Or.inr (R.symm' k)⟩
  have nC : ∀ {c}, Link x (fun v => L v = .C ∨ L v = .W) o c → L c = .C → Near x L o c := fun h l => ⟨_, h, Or.inl l, Or.inl rfl⟩
  refine ⟨M, orth, fun v hv q hq q3 => ?_, fun u c lu lc k uc => ?_⟩
  · by_cases q2 : q = 2
    · subst q2; exact at_two (by rw [dq_turn orth]; exact at_dq hq (R.two v) (R.two v))
    have h1 := near_dots R hr h4 con (nA k1 lc1 o1) hv hq q3
    have h2 := near_dots R hr h4 con (nC k1 lc1) hv hq q3
    have h3 : At q (dq e (y v)) := by
      have s := dq_turn orth (y v) (y v)
      rw [row] at s
      have : dq e (y v) ^ 2 = ((2 : ℤ) : ℚ) * (dq (y v) (y v) - dq (y u1) (y v) ^ 2) - dq (y c1) (y v) ^ 2 := by
        rw [← s]; simp [dq]; ring
      rw [← at_sq hq, this]
      exact at_sub hq (at_mul hq (at_int hq 2) (at_sub hq (near_dots R hr h4 con hv hv hq q3) (at_pow hq h1 2))) (at_pow hq h2 2)
    have half : ∀ {t : ℚ}, At q t → At q (t / 2) := fun {t} h => by simpa using at_div_pow hq Nat.prime_two q2 h 1
    rw [row]; intro i; fin_cases i
    exacts [h1, half (at_add hq h2 h3), half (at_sub hq h2 h3)]
  · -- the other contacts
    have au : dq (y u) (y u) = 1 := by rw [L1 lu]; simp [val]
    have a2 : dq (y c) (y c) = 2 := by rw [L1 lc]; simp [val]
    have a3 : dq (y u) (y c) = 0 := (R.orth _ _).2 uc
    have su := dq_turn orth (y u) (y u)
    have sc := dq_turn orth (y c) (y c)
    have sm := dq_turn orth (y u) (y c)
    have ru := row (y u); have rc := row (y c)
    have e1 : (M *ᵥ y u) 0 = dq (y u1) (y u) := by rw [ru]; rfl
    have e2 : (M *ᵥ y c) 0 = dq (y u1) (y c) := by rw [rc]; rfl
    have e3 : (M *ᵥ y u) 1 + (M *ᵥ y u) 2 = dq (y c1) (y u) := by rw [ru]; simp; ring
    have e4 : (M *ᵥ y c) 1 + (M *ᵥ y c) 2 = dq (y c1) (y c) := by rw [rc]; simp; ring
    rw [au] at su; rw [a2] at sc; rw [a3] at sm
    unfold dq at su sc sm
    rw [e1] at su sm; rw [e2] at sc sm
    suffices H : (∃ i, ∀ j, (M *ᵥ y u) j ^ 2 = if j = i then 1 else 0) ∧ ∃ i, ∀ j, (M *ᵥ y c) j ^ 2 = if j = i then 0 else 1 from H
    obtain ⟨-, G1, g1, g1'⟩ := frame_with hx o1
    obtain ⟨-, G2, g2, g2'⟩ := frame_with hx uc
    have adj : ∀ {F : Frame (orthGraph x)} {u v}, u ∈ F → v ∈ F → u ≠ v → ⟪x u, x v⟫_ℝ = 0 := fun h k ne => (Frame.adj _ h k ne).2
    obtain ⟨p0, hp0⟩ : ∃ t, t = (M *ᵥ y u) 1 := ⟨_, rfl⟩
    obtain ⟨p1, hp1⟩ : ∃ t, t = (M *ᵥ y u) 2 := ⟨_, rfl⟩
    obtain ⟨q0, hq0⟩ : ∃ t, t = (M *ᵥ y c) 1 := ⟨_, rfl⟩
    obtain ⟨q1, hq1⟩ : ∃ t, t = (M *ᵥ y c) 2 := ⟨_, rfl⟩
    rw [← hp0, ← hp1] at su e3; rw [← hq0, ← hq1] at sc e4; rw [← hp0, ← hp1, ← hq0, ← hq1] at sm
    have out : ∀ (i j : Fin 3), (∀ k, (![dq (y u1) (y u), p0, p1] k) ^ 2 = if k = i then 1 else 0) → (∀ k, (![dq (y u1) (y c), q0, q1] k) ^ 2 = if k = j then 0 else 1) →
        (∃ i, ∀ j, (M *ᵥ y u) j ^ 2 = if j = i then 1 else 0) ∧ ∃ i, ∀ j, (M *ᵥ y c) j ^ 2 = if j = i then 0 else 1 := fun i j h k => by
      have f1 : M *ᵥ y u = ![dq (y u1) (y u), p0, p1] := by funext k; fin_cases k; exacts [e1, hp0.symm, hp1.symm]
      have f2 : M *ᵥ y c = ![dq (y u1) (y c), q0, q1] := by funext k; fin_cases k; exacts [e2, hq0.symm, hq1.symm]
      rw [f1, f2]; exact ⟨⟨i, h⟩, j, k⟩
    by_cases G12 : G1 = G2
    · -- one frame: the same `A` ray
      subst G12
      have uu : u = u1 := by_contra fun m => R.aac u u1 c (adj g2 g1 m) uc (adj g1 g2' fun e => by rw [e, lc] at lu1; cases lu1) lu lu1 lc
      subst uu
      rw [aa] at su sm
      have c0 : dq (y u) (y c) = 0 := a3
      rw [c0] at sc sm
      have p00 : p0 = 0 := by nlinarith [mul_self_nonneg p0, mul_self_nonneg p1]
      have p10 : p1 = 0 := by nlinarith [mul_self_nonneg p0, mul_self_nonneg p1]
      have prod : q0 ^ 2 = 1 ∧ q1 ^ 2 = 1 := by
        by_cases m : c = c1
        · rw [m, cc] at e4; constructor <;> nlinarith [sq_nonneg (q0 - q1)]
        · rw [(R.orth _ _).2 (adj g1' g2' (Ne.symm m))] at e4
          have : q1 = -q0 := by linarith
          subst this; constructor <;> nlinarith
      refine out 0 0 (fun k => ?_) fun k => ?_
      · fin_cases k <;> simp [aa, p00, p10]
      · fin_cases k <;> simp [c0, prod.1, prod.2]
    · have C1 : ∀ {v}, L v = .C → cw L v = true := fun h => cw_iff.2 (Or.inl h)
      have rc : (sideGraph (inFrame x) (cw L) true).Reachable (.inr G1) (.inr G2) := by
        have back : Link x (fun v => L v = .C ∨ L v = .W) c1 o := link_symm R k1
        have : (sideGraph (inFrame x) (cw L) true).Reachable (.inl c1) (.inl c) := by
          have := back.trans k
          clear * - this hx
          induction this with
          | refl => exact Reachable.refl _
          | tail _ h ih =>
            obtain ⟨-, F, a, b⟩ := frame_with hx h.1
            exact ih.trans ((adj_side (cw_iff.2 h.2.1) a).reachable.trans (adj_side (mem := inFrame x) (cw_iff.2 h.2.2) b).symm.reachable)
        exact (adj_side (C1 lc1) g1').symm.reachable.trans (this.trans (adj_side (mem := inFrame x) (C1 lc) g2').reachable)
      obtain ⟨z1, z2, z3, -⟩ := contact_pair R hr h4 Ax lu1 lu lc1 lc g1 g1' g2 g2' G12 (con _ _ lu1 lu) rc
      have half : ∀ {u v}, L u = .C → L v = .A → sqCos (x u) (x v) = 1 / 2 → dq (y u) (y v) ^ 2 = 1 := fun {u v} lu lv h => by
        have c := R.cos u v; rw [h] at c
        have c : TwoPrimePentagons.co (y u) (y v) = 1 / 2 := by
          have : ((TwoPrimePentagons.co (y u) (y v) : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by rw [← c]; norm_num
          exact_mod_cast this
        unfold TwoPrimePentagons.co at c; rw [R.len, R.len, lu, lv] at c; simp only [val] at c; push_cast at c; linarith
      have w1 := half lc1 lu z2
      have w2 := half lc lu1 z3
      rw [dq_comm] at w2
      have u0 : dq (y u1) (y u) = 0 := (R.orth _ _).2 z1
      rw [u0] at su sm
      rw [← e3] at w1
      have pq : p0 * p1 = 0 := by nlinarith
      have qs : q0 * q0 + q1 * q1 = 1 := by nlinarith
      rcases mul_eq_zero.1 pq with h | h
      · subst h
        have p2 : p1 ^ 2 = 1 := by nlinarith
        have q20 : q1 = 0 := by have : p1 * q1 = 0 := by linarith
                                exact (mul_eq_zero.1 this).resolve_left fun e => by rw [e] at p2; norm_num at p2
        subst q20
        have q2 : q0 ^ 2 = 1 := by nlinarith
        refine out 2 2 (fun k => ?_) fun k => ?_
        · fin_cases k <;> simp [u0, p2]
        · fin_cases k <;> simp [w2, q2]
      · subst h
        have p2 : p0 ^ 2 = 1 := by nlinarith
        have q20 : q0 = 0 := by have : p0 * q0 = 0 := by linarith
                                exact (mul_eq_zero.1 this).resolve_left fun e => by rw [e] at p2; norm_num at p2
        subst q20
        have q2 : q1 ^ 2 = 1 := by nlinarith
        refine out 1 1 (fun k => ?_) fun k => ?_
        · fin_cases k <;> simp [u0, p2]
        · fin_cases k <;> simp [w2, q2]

end

/-- **Theorem (081j)** in terms of the system alone: a ray-critical system with rational squared cosines and turn rank four whose rays of label 1 are connected.  At every turn at a ray of label 2 the
number `4 cos² - 2` has as denominator a positive power of three, and the doubled phase is up to sign and inversion a power of `(1 + 2 √-2) / 3`. -/
theorem turns_at_two {V : Type} {x : V → E} (hx : RayCritical x) (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4)
    (con : ∀ u v, HasLabel x u 1 → HasLabel x v 1 → Link x (fun v => HasLabel x v 1) u v) {v u w : V} (t : TurnAt x v u w) (lv : HasLabel x v 2) : ∃ c : ℚ, (c : ℝ) = sqCos (x u) (x w) ∧
      ∃ k : ℕ, 1 ≤ k ∧ (4 * c - 2).den = 3 ^ k ∧ ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (2 * c - 1) * 3 ^ k = e * (((⟨1, 2⟩ : ℤ√(-2)) ^ k).re : ℤ) := by
  obtain ⟨a, L, y, R⟩ := exists_rep hx hr h4
  have l := R.label_iff hr
  simp only [(l _).1, (l _).2.1] at con lv
  exact C_turn R hr h4 con t lv

/-- **Theorem (081j), the coordinates**: representatives `y` of the rays of the squared lengths 1, a, 2, 6, 3, and for every ray `o` an orthogonal matrix, such that the component of `o` in the rays of labels
2 and 3 with all its neighbours lies in `ℤ[1/3]³`, all its neighbours of label 1 are coordinate axes, and all rays of label 2 with such a neighbour are face diagonals. -/
theorem coordinates {V : Type} {x : V → E} (hx : RayCritical x) (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4)
    (con : ∀ u v, HasLabel x u 1 → HasLabel x v 1 → Link x (fun v => HasLabel x v 1) u v) : ∃ a L y, Rep x a L y ∧ ∀ o, ∃ M : Matrix (Fin 3) (Fin 3) ℚ, M * Mᵀ = 1 ∧
      (∀ v, Near x L o v → ∀ q : ℕ, q.Prime → q ≠ 3 → AtV q (M *ᵥ y v)) ∧
      ∀ u c, L u = .A → L c = .C → Link x (fun v => L v = .C ∨ L v = .W) o c → ⟪x u, x c⟫_ℝ = 0 →
        (∃ i, ∀ j, (M *ᵥ y u) j ^ 2 = if j = i then 1 else 0) ∧ ∃ i, ∀ j, (M *ᵥ y c) j ^ 2 = if j = i then 0 else 1 := by
  obtain ⟨a, L, y, R⟩ := exists_rep hx hr h4
  have l := R.label_iff hr
  simp only [(l _).1] at con
  exact ⟨a, L, y, R, component_coordinates R hr h4 con⟩

end ComponentsAtThree
