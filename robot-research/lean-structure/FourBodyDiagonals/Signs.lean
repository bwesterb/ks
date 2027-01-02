import ComponentsAtThree.Main

/-!
# Indices and signs (081k, section 1)

`idx v` is the place of the odd coordinate for the labels `A`, `B` and of the even coordinate for `C`, `D`; `sgn v` the product of the two odd coordinates modulo 4 for `C`, `D` (`true` is `+1`);
`tau w k` the product of the two coordinates other than `k` for `W`.
-/

open scoped InnerProductSpace
open Matrix IntegralTurns SimpleGraph TriangleRules BowTies FrameRings DyadicAngles FiveLabels PrimeClearing TwoForests RankFourTable ConnectedUnits ComponentsAtThree

namespace FourBodyDiagonals

abbrev T4 := ZMod 4 × ZMod 4 × ZMod 4

def od (a : ZMod 4) : Bool := a = 1 || a = 3
def dot4 (p q : T4) : ZMod 4 := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2
def KA (p : T4) : Bool := (od p.1 && !od p.2.1 && !od p.2.2) || (!od p.1 && od p.2.1 && !od p.2.2) || (!od p.1 && !od p.2.1 && od p.2.2)
/-- one even coordinate, equal to `e` -/
def KE (e : ZMod 4) (p : T4) : Bool := (p.1 = e && od p.2.1 && od p.2.2) || (od p.1 && p.2.1 = e && od p.2.2) || (od p.1 && od p.2.1 && p.2.2 = e)
def KW (p : T4) : Bool := od p.1 && od p.2.1 && od p.2.2
def oddAt (p : T4) : Fin 3 := if od p.1 then 0 else if od p.2.1 then 1 else 2
def evenAt (p : T4) : Fin 3 := if od p.1 then (if od p.2.1 then 2 else 1) else 0
def pr (p : T4) : Fin 3 → Bool := ![p.2.1 * p.2.2 = 1, p.1 * p.2.2 = 1, p.1 * p.2.1 = 1]

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2000 in
theorem pairs4 : ∀ p q : T4, dot4 p q = 0 → (KA p → KA q → oddAt p ≠ oddAt q) ∧ (KA p → KE 0 q → oddAt p = evenAt q) ∧ (KA p → KE 2 q → oddAt p = evenAt q) ∧
    (KE 0 p → KE 0 q → evenAt p = evenAt q ∧ pr p (evenAt p) ≠ pr q (evenAt q)) ∧ (KE 0 p → KE 2 q → evenAt p = evenAt q ∧ pr p (evenAt p) ≠ pr q (evenAt q)) ∧
    (KE 0 p → KW q → pr p (evenAt p) ≠ pr q (evenAt p)) ∧ (KE 2 p → KW q → pr p (evenAt p) = pr q (evenAt p)) := by decide +kernel

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2000 in
theorem even4 : ∀ p q : T4, evenAt p = evenAt q → (KE 0 p → KE 0 q → pr p (evenAt p) = pr q (evenAt q) → od (dot4 p q) = false) ∧ (KE 2 p → KE 2 q → pr p (evenAt p) = pr q (evenAt q) → od (dot4 p q) = false) ∧
    (KE 0 p → KE 2 q → pr p (evenAt p) ≠ pr q (evenAt q) → od (dot4 p q) = false) := by decide +kernel

theorem triple4 : ∀ p : T4, KW p → (pr p 0 ^^ pr p 1 ^^ pr p 2) = true := by decide +kernel

def lo : ZMod 8 → ZMod 4 := fun a => (a.val : ZMod 4)

theorem kinds8 : ∀ a b c : ZMod 8, (a * a + b * b + c * c = 1 ∨ a * a + b * b + c * c = 5 → KA (lo a, lo b, lo c)) ∧ (a * a + b * b + c * c = 2 → KE 0 (lo a, lo b, lo c)) ∧
    (a * a + b * b + c * c = 6 → KE 2 (lo a, lo b, lo c)) ∧ (a * a + b * b + c * c = 3 → KW (lo a, lo b, lo c)) := by decide +kernel

theorem lo_cast (a : ℤ) : lo (a : ZMod 8) = (a : ZMod 4) := by
  have h : ((a : ZMod 8).val : ℤ) = a % 8 := ZMod.val_intCast a
  have h4 : (((a % 8 : ℤ)) : ZMod 4) = (a : ZMod 4) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).2 (by push_cast; omega)
  unfold lo; rw [← h4, ← h]; push_cast; rfl

theorem od_cast (a : ℤ) : od (a : ZMod 4) = decide (a % 2 = 1) := by
  have h : (((a % 4 : ℤ)) : ZMod 4) = (a : ZMod 4) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).2 (by push_cast; omega)
  rw [← h]
  have e : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases e with e | e | e | e <;> rw [e]
  · have : a % 2 = 0 := by omega
    rw [this]; decide
  · have : a % 2 = 1 := by omega
    rw [this]; decide
  · have : a % 2 = 0 := by omega
    rw [this]; decide
  · have : a % 2 = 1 := by omega
    rw [this]; decide

section
variable {V : Type} {x : V → E} {a : ℕ} {L : V → Lab} {y : V → Fin 3 → ℚ}

/-- **The rules for indices and signs.** -/
structure Signs (x : V → E) (L : V → Lab) (y : V → Fin 3 → ℚ) (idx : V → Fin 3) (sgn : V → Bool) (tau : V → Fin 3 → Bool) : Prop where
  ab : ∀ u v, (L u = .A ∨ L u = .B) → (L v = .A ∨ L v = .B) → ⟪x u, x v⟫_ℝ = 0 → idx u ≠ idx v
  ac : ∀ u v, L u = .A → L v = .C → ⟪x u, x v⟫_ℝ = 0 → idx u = idx v
  bd : ∀ u v, L u = .B → L v = .D → ⟪x u, x v⟫_ℝ = 0 → idx u = idx v
  cc : ∀ u v, L u = .C → L v = .C → ⟪x u, x v⟫_ℝ = 0 → idx u = idx v ∧ sgn u ≠ sgn v
  cd : ∀ u v, L u = .C → L v = .D → ⟪x u, x v⟫_ℝ = 0 → idx u = idx v ∧ sgn u ≠ sgn v
  cw : ∀ u v, L u = .C → L v = .W → ⟪x u, x v⟫_ℝ = 0 → sgn u ≠ tau v (idx u)
  dw : ∀ u v, L u = .D → L v = .W → ⟪x u, x v⟫_ℝ = 0 → sgn u = tau v (idx u)
  prod : ∀ w, L w = .W → (tau w 0 ^^ tau w 1 ^^ tau w 2) = true
  /-- at most one `C` neighbour of a `W` ray at each index -/
  oneC : ∀ w c c', L w = .W → L c = .C → L c' = .C → ⟪x w, x c⟫_ℝ = 0 → ⟪x w, x c'⟫_ℝ = 0 → idx c = idx c' → c = c'
  /-- at most one `D` neighbour of a `W` ray at each index -/
  oneD : ∀ w d d', L w = .W → L d = .D → L d' = .D → ⟪x w, x d⟫_ℝ = 0 → ⟪x w, x d'⟫_ℝ = 0 → idx d = idx d' → d = d'
  /-- a `C` and a `D` neighbour of a `W` ray at one index make a base -/
  base : ∀ w c d, L w = .W → L c = .C → L d = .D → ⟪x w, x c⟫_ℝ = 0 → ⟪x w, x d⟫_ℝ = 0 → idx c = idx d → ⟪x c, x d⟫_ℝ = 0
  /-- the index of a coordinate axis -/
  axis : ∀ u e, L u = .A → (∀ j, y u j ^ 2 = if j = e then 1 else 0) → idx u = e
  /-- the even coordinate of an integral `C` ray -/
  even : ∀ c (z : Fin 3 → ℤ), L c = .C → (∀ k, y c k = z k) → z (idx c) % 2 = 0
  /-- the signs of an integral `W` ray -/
  tauW : ∀ w (z : Fin 3 → ℤ), L w = .W → (∀ k, y w k = z k) → (tau w 0 = true ↔ z 1 * z 2 % 4 = 1) ∧ (tau w 1 = true ↔ z 0 * z 2 % 4 = 1) ∧ (tau w 2 = true ↔ z 0 * z 1 % 4 = 1)

theorem exists_signs (R : Rep x a L y) : ∃ idx sgn tau, Signs x L y idx sgn tau := by
  have ne : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → u ≠ v := fun {u v} h => (frame_with R.crit.1.isRays h).1
  choose N Y hN hY using fun v => odd_multiple (R.two v)
  let t : V → T4 := fun v => ((Y v 0 : ZMod 4), (Y v 1 : ZMod 4), (Y v 2 : ZMod 4))
  have N8 : ∀ v, N v * N v % 8 = 1 := fun v => by
    have e : N v % 8 = 1 ∨ N v % 8 = 3 ∨ N v % 8 = 5 ∨ N v % 8 = 7 := by have := hN v; omega
    rcases e with e | e | e | e <;> rw [Int.mul_emod, e] <;> rfl
  -- squared lengths modulo eight
  have len : ∀ v, ((Y v 0 : ZMod 8) * (Y v 0 : ZMod 8) + (Y v 1 : ZMod 8) * (Y v 1 : ZMod 8) + (Y v 2 : ZMod 8) * (Y v 2 : ZMod 8)) = ((val a (L v) : ℕ) : ZMod 8) := fun v => by
    have e : Y v 0 * Y v 0 + Y v 1 * Y v 1 + Y v 2 * Y v 2 = N v * N v * (val a (L v) : ℕ) := by
      have := R.len v; unfold dq at this
      have h : ((Y v 0 * Y v 0 + Y v 1 * Y v 1 + Y v 2 * Y v 2 : ℤ) : ℚ) = ((N v * N v * (val a (L v) : ℕ) : ℤ) : ℚ) := by push_cast; rw [hY, hY, hY, ← this]; ring
      exact_mod_cast h
    have n1 : ((N v * N v : ℤ) : ZMod 8) = ((1 : ℤ) : ZMod 8) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).2 (by have := N8 v; push_cast; omega)
    have := congrArg (Int.cast : ℤ → ZMod 8) e
    rw [Int.cast_mul (N v * N v), n1] at this; push_cast at this; rw [this, one_mul]
  have kd := fun v => kinds8 (Y v 0) (Y v 1) (Y v 2)
  simp only [lo_cast, len] at kd
  have kA : ∀ {v}, (L v = .A ∨ L v = .B) → KA (t v) := fun {v} h => (kd v).1 (by
    rcases h with h | h <;> rw [h]
    · left; simp [val]
    · right; have := R.a5
      exact (ZMod.natCast_eq_natCast_iff a 5 8).2 (by unfold Nat.ModEq; omega))
  have kC : ∀ {v}, L v = .C → KE 0 (t v) := fun {v} h => (kd v).2.1 (by rw [h]; rfl)
  have kD : ∀ {v}, L v = .D → KE 2 (t v) := fun {v} h => (kd v).2.2.1 (by rw [h]; rfl)
  have kW : ∀ {v}, L v = .W → KW (t v) := fun {v} h => (kd v).2.2.2 (by rw [h]; rfl)
  -- dot products
  have dd : ∀ u v, ((Y u 0 * Y v 0 + Y u 1 * Y v 1 + Y u 2 * Y v 2 : ℤ) : ℚ) = N u * N v * dq (y u) (y v) := fun u v => by push_cast; rw [hY, hY, hY, hY, hY, hY]; unfold dq; ring
  have d4 : ∀ u v, dot4 (t u) (t v) = ((Y u 0 * Y v 0 + Y u 1 * Y v 1 + Y u 2 * Y v 2 : ℤ) : ZMod 4) := fun u v => by push_cast; rfl
  have o4 : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → dot4 (t u) (t v) = 0 := fun {u v} h => by
    have := dd u v; rw [(R.orth u v).2 h, mul_zero] at this
    rw [d4, show Y u 0 * Y v 0 + Y u 1 * Y v 1 + Y u 2 * Y v 2 = 0 by exact_mod_cast this]; rfl
  have od4 : ∀ {u v} {m : ℤ}, m % 2 = 1 → dq (y u) (y v) ^ 2 = m ^ 2 → od (dot4 (t u) (t v)) = true := fun {u v m} hm h => by
    rw [d4, od_cast, decide_eq_true_iff]
    have e : (Y u 0 * Y v 0 + Y u 1 * Y v 1 + Y u 2 * Y v 2) ^ 2 = (N u * N v * m) ^ 2 := by
      have : (((Y u 0 * Y v 0 + Y u 1 * Y v 1 + Y u 2 * Y v 2 : ℤ) : ℚ)) ^ 2 = ((N u * N v * m : ℤ) : ℚ) ^ 2 := by rw [dd, mul_pow, h]; push_cast; ring
      exact_mod_cast this
    have o : N u * N v * m % 2 = 1 := by rw [Int.mul_emod, Int.mul_emod (N u), hN, hN, hm]; rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e <;> rw [e] <;> omega
  -- the cosines at a `W` ray
  have atW : ∀ {w u v}, L w = .W → ⟪x w, x u⟫_ℝ = 0 → ⟪x w, x v⟫_ℝ = 0 → u ≠ v → ⟪x u, x v⟫_ℝ ≠ 0 →
      dq (y u) (y v) ^ 2 = (if L u = L v then 1 / 4 else 3 / 4) * ((val a (L u) : ℕ) * (val a (L v) : ℕ)) := fun {w u v} lw h k n o => by
    have t : TurnAt x w u v := ⟨h, k, n, o⟩
    have c := R.cos u v
    have c : TwoPrimePentagons.co (y u) (y v) = if L u = L v then 1 / 4 else 3 / 4 := by
      split_ifs with e
      · rw [(R.atW w u v t lw).1 e] at c
        have : ((TwoPrimePentagons.co (y u) (y v) : ℚ) : ℝ) = ((1 / 4 : ℚ) : ℝ) := by rw [← c]; norm_num
        exact_mod_cast this
      · rw [(R.atW w u v t lw).2 e] at c
        have : ((TwoPrimePentagons.co (y u) (y v) : ℚ) : ℝ) = ((3 / 4 : ℚ) : ℝ) := by rw [← c]; norm_num
        exact_mod_cast this
    have v0 : ∀ v, ((val a (L v) : ℕ) : ℚ) ≠ 0 := fun v => by have := R.sqa.ne_zero; exact_mod_cast (by cases L v <;> simp [val, this])
    unfold TwoPrimePentagons.co at c
    rw [R.len, R.len, div_eq_iff (mul_ne_zero (v0 u) (v0 v))] at c; exact c
  refine ⟨fun v => if L v = .A ∨ L v = .B then oddAt (t v) else evenAt (t v), fun v => pr (t v) (evenAt (t v)), fun v => pr (t v), ?_⟩
  have iA : ∀ {v}, (L v = .A ∨ L v = .B) → (if L v = .A ∨ L v = .B then oddAt (t v) else evenAt (t v)) = oddAt (t v) := fun h => if_pos h
  have iE : ∀ {v}, (L v = .C ∨ L v = .D) → (if L v = .A ∨ L v = .B then oddAt (t v) else evenAt (t v)) = evenAt (t v) := fun h => if_neg (by rcases h with h | h <;> rw [h] <;> decide)
  refine ⟨fun u v hu hv h => ?_, fun u v hu hv h => ?_, fun u v hu hv h => ?_, fun u v hu hv h => ?_, fun u v hu hv h => ?_, fun u v hu hv h => ?_, fun u v hu hv h => ?_, fun w hw => triple4 _ (kW hw),
    fun w c c' hw hc hc' h h' e => ?_, fun w c c' hw hc hc' h h' e => ?_, fun w c d hw hc hd h h' e => ?_, fun u e hu he => ?_, fun c z hc hz => ?_, fun w z hw hz => ?_⟩
  · beta_reduce; rw [iA hu, iA hv]; exact (pairs4 _ _ (o4 h)).1 (kA hu) (kA hv)
  · beta_reduce; rw [iA (Or.inl hu), iE (Or.inl hv)]; exact (pairs4 _ _ (o4 h)).2.1 (kA (Or.inl hu)) (kC hv)
  · beta_reduce; rw [iA (Or.inr hu), iE (Or.inr hv)]; exact (pairs4 _ _ (o4 h)).2.2.1 (kA (Or.inr hu)) (kD hv)
  · beta_reduce; rw [iE (Or.inl hu), iE (Or.inl hv)]; exact (pairs4 _ _ (o4 h)).2.2.2.1 (kC hu) (kC hv)
  · beta_reduce; rw [iE (Or.inl hu), iE (Or.inr hv)]; exact (pairs4 _ _ (o4 h)).2.2.2.2.1 (kC hu) (kD hv)
  · beta_reduce; rw [iE (Or.inl hu)]; exact (pairs4 _ _ (o4 h)).2.2.2.2.2.1 (kC hu) (kW hv)
  · beta_reduce; rw [iE (Or.inr hu)]; exact (pairs4 _ _ (o4 h)).2.2.2.2.2.2 (kD hu) (kW hv)
  · beta_reduce at e; rw [iE (Or.inl hc), iE (Or.inl hc')] at e
    by_contra n
    have s1 := (pairs4 _ _ (o4 (R.symm' h))).2.2.2.2.2.1 (kC hc) (kW hw)
    have s2 := (pairs4 _ _ (o4 (R.symm' h'))).2.2.2.2.2.1 (kC hc') (kW hw)
    have s : pr (t c) (evenAt (t c)) = pr (t c') (evenAt (t c')) := by
      rw [← e] at s2 ⊢; exact (Bool.eq_not.2 s1).trans (Bool.eq_not.2 s2).symm
    have o : ⟪x c, x c'⟫_ℝ ≠ 0 := fun o => ((pairs4 _ _ (o4 o)).2.2.2.1 (kC hc) (kC hc')).2 s
    have q := od4 (u := c) (v := c') (m := 1) (by norm_num) (by rw [atW hw h h' n o, hc, hc']; norm_num [val])
    rw [(even4 _ _ e).1 (kC hc) (kC hc') s] at q; cases q
  · beta_reduce at e; rw [iE (Or.inr hc), iE (Or.inr hc')] at e
    by_contra n
    have s1 := (pairs4 _ _ (o4 (R.symm' h))).2.2.2.2.2.2 (kD hc) (kW hw)
    have s2 := (pairs4 _ _ (o4 (R.symm' h'))).2.2.2.2.2.2 (kD hc') (kW hw)
    have s : pr (t c) (evenAt (t c)) = pr (t c') (evenAt (t c')) := by
      rw [← e] at s2 ⊢; exact s1.trans s2.symm
    have o : ⟪x c, x c'⟫_ℝ ≠ 0 := fun o => by
      have := (R.types c c' o).2.1 hc; rw [hc'] at this; rcases this with h | h | h <;> cases h
    have q := od4 (u := c) (v := c') (m := 3) (by norm_num) (by rw [atW hw h h' n o, hc, hc']; norm_num [val])
    rw [(even4 _ _ e).2.1 (kD hc) (kD hc') s] at q; cases q
  · beta_reduce at e; rw [iE (Or.inl hc), iE (Or.inr hd)] at e
    by_contra o
    have s1 := (pairs4 _ _ (o4 (R.symm' h))).2.2.2.2.2.1 (kC hc) (kW hw)
    have s2 := (pairs4 _ _ (o4 (R.symm' h'))).2.2.2.2.2.2 (kD hd) (kW hw)
    have s : pr (t c) (evenAt (t c)) ≠ pr (t d) (evenAt (t d)) := by
      rw [s2, ← e]; exact s1
    have q := od4 (u := c) (v := d) (m := 3) (by norm_num) (by rw [atW hw h h' (fun k => by rw [k, hd] at hc; cases hc) o, hc, hd]; norm_num [val])
    rw [(even4 _ _ e).2.2 (kC hc) (kD hd) s] at q; cases q
  · beta_reduce; rw [iA (Or.inl hu)]
    have q : ∀ j, Y u j % 2 = 1 ↔ j = e := fun j => by
      have s : ((Y u j : ℤ) : ℚ) ^ 2 = ((N u : ℤ) : ℚ) ^ 2 * (if j = e then 1 else 0) := by rw [hY, mul_pow, he]
      split_ifs at s with c
      · refine ⟨fun _ => c, fun _ => ?_⟩
        have s : Y u j ^ 2 = N u ^ 2 := by rw [mul_one] at s; exact_mod_cast s
        have := hN u
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 s with s | s <;> rw [s] <;> omega
      · refine ⟨fun k => ?_, fun k => (c k).elim⟩
        rw [mul_zero] at s
        have : Y u j = 0 := by exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 s
        omega
    have o : ∀ j, od (Y u j : ZMod 4) = decide (j = e) := fun j => by rw [od_cast]; exact decide_eq_decide.2 (q j)
    unfold oddAt; rw [show od (t u).1 = _ from o 0, show od (t u).2.1 = _ from o 1]
    clear * -
    revert e; decide
  · beta_reduce; rw [iE (Or.inl hc)]
    have q : ∀ k, Y c k % 2 = z k % 2 := fun k => by
      have : Y c k = N c * z k := by have := hY c k; rw [hz] at this; exact_mod_cast this
      rw [this, Int.mul_emod, hN, one_mul, Int.emod_emod_of_dvd _ (dvd_refl 2)]
    have key : ∀ p : T4, KE 0 p → od (![p.1, p.2.1, p.2.2] (evenAt p)) = false := by decide +kernel
    have k := key _ (kC hc)
    have e : ∀ k, (![(t c).1, (t c).2.1, (t c).2.2] : Fin 3 → ZMod 4) k = (Y c k : ZMod 4) := fun k => by fin_cases k <;> rfl
    rw [e, od_cast, decide_eq_false_iff_not, q] at k; omega
  · have q : ∀ k, Y w k = N w * z k := fun k => by have := hY w k; rw [hz] at this; exact_mod_cast this
    have n4 : N w * N w % 4 = 1 := by have := N8 w; omega
    have c : ∀ i j, ((Y w i : ZMod 4) * (Y w j : ZMod 4) = 1 ↔ z i * z j % 4 = 1) := fun i j => by
      have : ((Y w i : ZMod 4) * (Y w j : ZMod 4) = 1 ↔ Y w i * Y w j % 4 = 1) := by
        rw [← Int.cast_mul, show (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) by norm_num, ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; omega
      rw [this, q, q, show N w * z i * (N w * z j) = N w * N w * (z i * z j) by ring, Int.mul_emod, n4, one_mul, Int.emod_emod_of_dvd _ (dvd_refl 4)]
    exact ⟨decide_eq_true_iff.trans (c 1 2), decide_eq_true_iff.trans (c 0 2), decide_eq_true_iff.trans (c 0 1)⟩

/-- A representation in other rational coordinates. -/
theorem rep_turned (R : Rep x a L y) {M : Matrix (Fin 3) (Fin 3) ℚ} (o : M * Mᵀ = 1) : Rep x a L fun v => M *ᵥ y v := by
  have c : ∀ u v, TwoPrimePentagons.co (M *ᵥ y u) (M *ᵥ y v) = TwoPrimePentagons.co (y u) (y v) := fun u v => by unfold TwoPrimePentagons.co; rw [dq_turn o, dq_turn o, dq_turn o]
  exact { R with
    len := fun v => by rw [dq_turn o]; exact R.len v
    orth := fun u v => by rw [dq_turn o]; exact R.orth u v
    cos := fun u v => by rw [c]; exact R.cos u v
    two := fun v => at_two (by rw [dq_turn o]; exact at_dq Nat.prime_two (R.two v) (R.two v)) }

end
end FourBodyDiagonals
