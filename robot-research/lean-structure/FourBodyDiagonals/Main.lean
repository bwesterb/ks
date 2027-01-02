import FourBodyDiagonals.Lines

/-!
# At least four `W` rays (081k)
-/

open scoped InnerProductSpace
open Matrix IntegralTurns SimpleGraph TriangleRules BowTies FrameRings DyadicAngles FiveLabels PrimeClearing PrimeRetraction TwoForests RankFourTable ConnectedUnits ComponentsAtThree

namespace FourBodyDiagonals

/-- The last computation: two body diagonals, two face diagonals, two rays of squared length six. -/
theorem five_dot {p q c c' : Fin 3 → ℤ} (hp : ∀ k, p k = 1 ∨ p k = -1) (hq : ∀ k, q k = 1 ∨ q k = -1) (c0 : c 0 = 0) (hc : ∀ k, k ≠ 0 → c k = 1 ∨ c k = -1) (c2 : c' 2 = 0) (hc' : ∀ k, k ≠ 2 → c' k = 1 ∨ c' k = -1)
    (pc : p 0 * c 0 + p 1 * c 1 + p 2 * c 2 = 0) (qc : q 0 * c' 0 + q 1 * c' 1 + q 2 * c' 2 = 0) (r0 : p 1 * p 2 * (q 1 * q 2) = -1) (r1 : p 0 * p 2 * (q 0 * q 2) = 1) :
    ((p 1 * c 2 - p 2 * c 1) * (q 1 * c' 2 - q 2 * c' 1) + (p 2 * c 0 - p 0 * c 2) * (q 2 * c' 0 - q 0 * c' 2) + (p 0 * c 1 - p 1 * c 0) * (q 0 * c' 1 - q 1 * c' 0)) ^ 2 = 25 := by
  rw [c0] at pc; rw [c2] at qc; rw [c0, c2]
  have c1 := hc 1 (by decide); have c22 := hc 2 (by decide); have d0 := hc' 0 (by decide); have d1 := hc' 1 (by decide)
  have p0 := hp 0; have p1 := hp 1; have p2 := hp 2; have q0 := hq 0; have q1 := hq 1; have q2 := hq 2
  generalize p 0 = p0' at *; generalize p 1 = p1' at *; generalize p 2 = p2' at *; generalize q 0 = q0' at *; generalize q 1 = q1' at *; generalize q 2 = q2' at *
  generalize c 1 = c1' at *; generalize c 2 = c2' at *; generalize c' 0 = d0' at *; generalize c' 1 = d1' at *
  have e1 : c2' = -(p1' * p2' * c1') := by rcases p1 with rfl | rfl <;> rcases p2 with rfl | rfl <;> linarith
  have e2 : d1' = -(q0' * q1' * d0') := by rcases q0 with rfl | rfl <;> rcases q1 with rfl | rfl <;> linarith
  subst e1; subst e2
  rcases p0 with rfl | rfl <;> rcases p1 with rfl | rfl <;> rcases p2 with rfl | rfl <;> rcases q0 with rfl | rfl <;> rcases q1 with rfl | rfl <;> rcases q2 with rfl | rfl <;>
    first
      | (exfalso; revert r0; norm_num; done)
      | (exfalso; revert r1; norm_num; done)
      | (rcases c1 with rfl | rfl <;> rcases d0 with rfl | rfl <;> norm_num)

section
variable {V : Type} {x : V → E} {a : ℕ} {L : V → Lab} {y : V → Fin 3 → ℚ}

set_option maxHeartbeats 2000000 in
/-- **Sections 4 and 5**: three `W` rays are impossible. -/
theorem not_three (R0 : Rep x a L y) (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4) (con : ∀ u v, L u = .A → L v = .A → Link x (fun v => L v = .A) u v)
    (few : ¬∃ f : Fin 4 → V, Function.Injective f ∧ ∀ i, L (f i) = .W) : False := by
  have p3 := Nat.prime_three
  have hx := R0.crit.1.isRays
  have ne : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → u ≠ v := fun {u v} h => (frame_with hx h).1
  -- the coordinates of the component of one `W` ray
  obtain ⟨w0, lw0⟩ : ∃ w0, L w0 = .W := by
    obtain ⟨-, d0, -, -, ld0⟩ := R0.bd
    obtain ⟨w0, -, lw0, -⟩ := R0.baseD d0 ld0
    exact ⟨w0, lw0⟩
  obtain ⟨M, o, near, axes⟩ := component_coordinates R0 hr h4 con w0
  have R := rep_turned R0 o
  obtain ⟨z, hz⟩ : ∃ z : V → Fin 3 → ℚ, z = fun v => M *ᵥ y v := ⟨_, rfl⟩
  have near : ∀ v, Near x L w0 v → ∀ q : ℕ, q.Prime → q ≠ 3 → AtV q (z v) := by rw [hz]; exact near
  have axes : ∀ u c, L u = .A → L c = .C → Link x (fun v => L v = .C ∨ L v = .W) w0 c → ⟪x u, x c⟫_ℝ = 0 → ∃ i, ∀ j, z u j ^ 2 = if j = i then 1 else 0 := by
    rw [hz]; exact fun u c h1 h2 h3 h4 => (axes u c h1 h2 h3 h4).1
  rw [← hz] at R
  obtain ⟨idx, sgn, tau, S⟩ := exists_signs R
  have G : Ground x a L z idx sgn tau := ⟨R, hr, h4, con, S⟩
  obtain ⟨w, star, c, T⟩ := exists_three G few
  have sym := fun {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) => R.symm' h
  have dz : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → dq (z u) (z v) = 0 := fun h => (R.orth _ _).2 h
  have len : ∀ {u l}, L u = l → dq (z u) (z u) = (val a l : ℕ) := fun {u l} h => by rw [R.len, h]
  -- everything about `C, W` is near
  obtain ⟨m0, hm0⟩ := T.all w0 lw0
  have lkW : ∀ m, Link x (fun v => L v = .C ∨ L v = .W) w0 (w m) := fun m => by rw [hm0]; exact one_component G T m0 m
  have lkC : ∀ m l, Link x (fun v => L v = .C ∨ L v = .W) w0 (c m l) := fun m l => (lkW m).tail ⟨T.wc m l, Or.inr (T.lw m), Or.inl (T.lc m l)⟩
  have nearW : ∀ m, Near x L w0 (w m) := fun m => ⟨_, lkW m, Or.inr (T.lw m), Or.inl rfl⟩
  have nearC : ∀ m l, Near x L w0 (c m l) := fun m l => ⟨_, lkC m l, Or.inl (T.lc m l), Or.inl rfl⟩
  -- the three coordinate axes are in the system
  have ax : ∀ i, ∃ u, L u = .A ∧ ⟪x u, x (c i i)⟫_ℝ = 0 ∧ ∀ j, z u j ^ 2 = if j = i then 1 else 0 := fun i => by
    rcases acc_or_two G T i i with ⟨u, c', B, lu, -⟩ | ⟨n, ni, k⟩
    · obtain ⟨e, he⟩ := axes u (c i i) lu (T.lc i i) (lkC i i) B.uv
      have := S.axis u e lu he
      have e' : e = i := by rw [← this, S.ac u _ lu (T.lc i i) B.uv, T.ic]
      exact ⟨u, lu, B.uv, e' ▸ he⟩
    · have := S.cw _ _ (T.lc i i) (T.lw n) (sym k)
      rw [T.ic, c_sgn G T, T.tau, if_pos rfl, if_neg ni] at this
      exact (this rfl).elim
  choose e le ec he using ax
  -- integral at three: `A`, `B`, and the `C` rays in bases `ACC`
  have self : ∀ v, At 3 (dq (z v) (z v)) := fun v => by rw [R.len]; exact_mod_cast at_int p3 (val a (L v) : ℕ)
  have passA : ∀ {u v}, L u = .A → AtV 3 (z u) → ⟪x u, x v⟫_ℝ = 0 → AtV 3 (z v) := fun {u v} lu h k =>
    nonsplit_row p3 h (d := 1) (by rw [len lu]; simp [val]) ns31 (self v) (by rw [dz k]; exact_mod_cast at_int p3 0)
  have eint : AtV 3 (z (e 0)) := fun j => by
    rw [← at_sq p3, he]; split_ifs
    · exact_mod_cast at_int p3 1
    · exact_mod_cast at_int p3 0
  have Aint : ∀ v, L v = .A → AtV 3 (z v) := fun v lv => by
    have h := con (e 0) v (le 0) lv
    clear lv
    induction h with
    | refl => exact eint
    | tail _ h ih => exact passA h.2.1 ih h.1
  have a3 : ¬(3 : ℤ) ∣ a := by have := R.a5; omega
  have a0 : (a : ℚ) ≠ 0 := by exact_mod_cast R.sqa.ne_zero
  -- a nonintegral `C` ray at two `W` rays
  have pr : ∀ v, ∃ (r : ℚ) (Y : Fin 3 → ℤ), r ≠ 0 ∧ (∀ k, (Y k : ℚ) = r * z v k) ∧ ¬∀ k, (3 : ℤ) ∣ Y k := fun v => by
    obtain ⟨r, Y, h1, h2, h3⟩ := primitive p3 (v := z v) fun h => by
      have := R.len v; rw [h] at this
      have v0 : ((val a (L v) : ℕ) : ℚ) ≠ 0 := by have := R.sqa.ne_zero; exact_mod_cast (by cases L v <;> simp [val, this])
      exact v0 (by rw [← this]; simp [dq])
    exact ⟨r, Y, h1, h2, by exact_mod_cast h3⟩
  choose r Y r0 hY nY using pr
  have od : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → dot (Y u) (Y v) = 0 := fun {u v} h => by
    have := dot_mult (hY u) (hY v); rw [dz h, mul_zero] at this; exact_mod_cast this
  have isoW : ∀ {v}, L v = .W → (3 : ℤ) ∣ dot (Y v) (Y v) := fun {v} h => iso_dw (n := 3) (hY v) (by decide) (by decide) (by rw [len h]; simp [val])
  have isoD : ∀ {v}, L v = .D → (3 : ℤ) ∣ dot (Y v) (Y v) := fun {v} h => iso_dw (n := 6) (hY v) (by decide) (by decide) (by rw [len h]; simp [val])
  have Cint : ∀ m l, AtV 3 (z (c m l)) := fun m l => by
    rcases acc_or_two G T m l with ⟨u, c', B, lu, -⟩ | ⟨n, nm, k⟩
    · exact passA lu (Aint u lu) B.uv
    by_contra no
    have iC := iso_c (r0 (c m l)) (hY (c m l)) (by rw [len (T.lc m l)]; simp [val]) no
    have cW : ∀ {m'}, ⟪x (w m'), x (c m l)⟫_ℝ = 0 → ∃ t : ℤ, ¬3 ∣ t ∧ ∀ i, 3 ∣ Y (w m') i - t * Y (c m l) i := fun {m'} h => lines_agree (nY _) (nY _) iC (isoW (T.lw m')) (od (sym h))
    obtain ⟨j, j1, j2⟩ := third_ne m n
    obtain ⟨u, b, b', d, d', B, lu, lb, lb', ld, ld', -, h1, h2, h3, -, h4, -⟩ := blocked G T (i := m) (j := j) (k := n) (Ne.symm j1) (Ne.symm nm) j2
    have rb : ∀ {b d}, ⟪x b, x d⟫_ℝ = 0 → dq (z b) (fun k => Y d k) = 0 := fun {b d} h => by
      have : dq (z b) (fun k => (Y d k : ℚ)) = r d * dq (z b) (z d) := by unfold dq; beta_reduce; rw [hY, hY, hY]; ring
      rw [this, dz h, mul_zero]
    exact no_line a3 (by rw [len lu]; simp [val]) (by rw [len lb]; simp [val]) (by rw [len lb']; simp [val]) (dz B.uv) (dz B.uw) (dz B.vw) (Aint u lu) (passA lu (Aint u lu) B.uv) (passA lu (Aint u lu) B.uw) iC (nY _)
      (prop_trans (cW k) (lines_agree (nY _) (nY _) (isoW (T.lw n)) (isoD ld) (od h3))) (prop_trans (cW (T.wc m l)) (lines_agree (nY _) (nY _) (isoW (T.lw m)) (isoD ld') (od h4))) (rb h1) (rb h2)
  -- the `C` rays are face diagonals
  have Cz : ∀ m l, ∃ Z : Fin 3 → ℤ, ∀ k, z (c m l) k = Z k := fun m l => at_all_int fun q hq => by
    by_cases q3 : q = 3
    · subst q3; exact Cint m l
    · exact near _ (nearC m l) q hq q3
  choose C hC using Cz
  have Csq : ∀ m l, C m l 0 * C m l 0 + C m l 1 * C m l 1 + C m l 2 * C m l 2 = 2 := fun m l => by
    have := len (T.lc m l); unfold dq at this; rw [hC, hC, hC] at this; simp only [val] at this; exact_mod_cast this
  have C0 : ∀ m l, C m l l = 0 ∧ ∀ k, k ≠ l → C m l k = 1 ∨ C m l k = -1 := fun m l => by
    have ev := S.even _ _ (T.lc m l) (hC m l)
    rw [T.ic] at ev
    have s := Csq m l
    have bd : ∀ t : ℤ, t * t ≤ 2 → t = 0 ∨ t = 1 ∨ t = -1 := fun t h => by
      have h1 : t ≤ 1 := by nlinarith
      have h2 : -1 ≤ t := by nlinarith
      omega
    have b0 := bd (C m l 0) (by nlinarith [mul_self_nonneg (C m l 1), mul_self_nonneg (C m l 2)])
    have b1 := bd (C m l 1) (by nlinarith [mul_self_nonneg (C m l 0), mul_self_nonneg (C m l 2)])
    have b2 := bd (C m l 2) (by nlinarith [mul_self_nonneg (C m l 1), mul_self_nonneg (C m l 0)])
    have l3 : l = 0 ∨ l = 1 ∨ l = 2 := by clear * -; revert l; decide
    have k3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    generalize C m l = D at *
    have z0 : D l = 0 := by rcases l3 with rfl | rfl | rfl <;> omega
    refine ⟨z0, fun k kl => ?_⟩
    rcases l3 with rfl | rfl | rfl <;> rcases k3 k with rfl | rfl | rfl <;> first | exact (kl rfl).elim | (rw [z0] at s; rcases b0 with b0 | b0 | b0 <;> rcases b1 with b1 | b1 | b1 <;> rcases b2 with b2 | b2 | b2 <;> simp [b0, b1, b2] at s ⊢)
  -- the `W` rays are body diagonals
  have v0 : ∀ v, ((val a (L v) : ℕ) : ℚ) ≠ 0 := fun v => by have := R.sqa.ne_zero; exact_mod_cast (by cases L v <;> simp [val, this])
  have Wz : ∀ m, ∃ Z : Fin 3 → ℤ, ∀ k, z (w m) k = Z k := fun m => at_all_int fun q hq => by
    by_cases q3 : q = 3
    swap; · exact near _ (nearW m) q hq q3
    subst q3
    have n01 : c m 0 ≠ c m 1 := fun h => by have := T.ic m 0; rw [h, T.ic] at this; exact absurd this (by decide)
    have no : ⟪x (c m 0), x (c m 1)⟫_ℝ ≠ 0 := fun h => by have := (S.cc _ _ (T.lc m 0) (T.lc m 1) h).1; rw [T.ic, T.ic] at this; exact absurd this (by decide)
    have co := R.cos (c m 0) (c m 1)
    rw [(R.atW (w m) _ _ ⟨T.wc m 0, T.wc m 1, n01, no⟩ (T.lw m)).1 (by rw [T.lc, T.lc])] at co
    have co : TwoPrimePentagons.co (z (c m 0)) (z (c m 1)) = 1 / 4 := by
      have : ((TwoPrimePentagons.co (z (c m 0)) (z (c m 1)) : ℚ) : ℝ) = ((1 / 4 : ℚ) : ℝ) := by rw [← co]; norm_num
      exact_mod_cast this
    unfold TwoPrimePentagons.co at co
    rw [len (T.lc m 0), len (T.lc m 1)] at co; simp only [val] at co; push_cast at co
    obtain ⟨s, s1, hs⟩ := normal_eq (w := z (w m)) (c := z (c m 0)) (d := z (c m 1)) (n := 3) (by norm_num) (by rw [len (T.lw m)]; simp [val])
      (by rw [TwoPrimePentagons.cr_sq, len (T.lc m 0), len (T.lc m 1)]; simp only [val]; push_cast; linarith) (dz (T.wc m 0)) (dz (T.wc m 1))
    have sa : At 3 s := by rw [← at_sq p3, s1]; exact_mod_cast at_int p3 1
    have i0 := Cint m 0; have i1 := Cint m 1
    rw [hs]; intro k
    refine at_mul p3 sa ?_
    fin_cases k
    exacts [at_sub p3 (at_mul p3 (i0 1) (i1 2)) (at_mul p3 (i0 2) (i1 1)), at_sub p3 (at_mul p3 (i0 2) (i1 0)) (at_mul p3 (i0 0) (i1 2)), at_sub p3 (at_mul p3 (i0 0) (i1 1)) (at_mul p3 (i0 1) (i1 0))]
  choose Q hQ using Wz
  have Q1 : ∀ m k, Q m k = 1 ∨ Q m k = -1 := fun m k => by
    have s : Q m 0 * Q m 0 + Q m 1 * Q m 1 + Q m 2 * Q m 2 = 3 := by
      have := len (T.lw m); unfold dq at this; rw [hQ, hQ, hQ] at this; simp only [val] at this; exact_mod_cast this
    have bd : ∀ t : ℤ, t * t ≤ 3 → t = 0 ∨ t = 1 ∨ t = -1 := fun t h => by
      have h1 : t ≤ 1 := by nlinarith
      have h2 : -1 ≤ t := by nlinarith
      omega
    have b0 := bd (Q m 0) (by nlinarith [mul_self_nonneg (Q m 1), mul_self_nonneg (Q m 2)])
    have b1 := bd (Q m 1) (by nlinarith [mul_self_nonneg (Q m 0), mul_self_nonneg (Q m 2)])
    have b2 := bd (Q m 2) (by nlinarith [mul_self_nonneg (Q m 1), mul_self_nonneg (Q m 0)])
    have k3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    generalize Q m = D at *
    rcases k3 k with rfl | rfl | rfl <;> (rcases b0 with b0 | b0 | b0 <;> rcases b1 with b1 | b1 | b1 <;> rcases b2 with b2 | b2 | b2 <;> simp [b0, b1, b2] at s ⊢)
  have Qt : ∀ m, (tau (w m) 0 = true ↔ Q m 1 * Q m 2 = 1) ∧ (tau (w m) 1 = true ↔ Q m 0 * Q m 2 = 1) := fun m => by
    obtain ⟨t0, t1, -⟩ := S.tauW _ _ (T.lw m) (hQ m)
    have q0 := Q1 m 0; have q1 := Q1 m 1; have q2 := Q1 m 2
    rw [t0, t1]
    constructor
    · rcases q1 with h | h <;> rcases q2 with h' | h' <;> rw [h, h'] <;> norm_num
    · rcases q0 with h | h <;> rcases q2 with h' | h' <;> rw [h, h'] <;> norm_num
  -- the configuration of 081i, and `a = 5`
  obtain ⟨u, b, b', d, d', B, lu, lb, lb', ld, ld', -, h1, h2, h3, id, h4', id'⟩ := blocked G T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have e1c : ⟪x (e 1), x (c 0 1)⟫_ℝ = 0 := (R.orth _ _).1 (by
    have z0 := he 1 0; have z2 := he 1 2
    simp at z0 z2
    unfold dq; rw [z0, z2, hC 0 1 1, (C0 0 1).1]; simp)
  have n01 : c 0 0 ≠ c 0 1 := fun h => by have := T.ic 0 0; rw [h, T.ic] at this; exact absurd this (by decide)
  have a5 : a = 5 := (local_dots R hr h4 (⟨le 0, le 1, T.lc 0 0, T.lc 0 1, T.lw 0, lu, lb', lb', ld', n01, T.wc 0 0, T.wc 0 1, ec 0, e1c, con _ _ (le 0) (le 1), con _ _ (le 0) lu, B.uw, Relation.ReflTransGen.refl, h2,
    row_step G (T.lw 0) ld' h4'⟩ : Config x L (e 0) (e 1) (c 0 0) (c 0 1) (w 0) u b' b' d')).1
  -- the two `D` rays
  have cr6 : ∀ m l, dq (TwoPrimePentagons.cr (z (w m)) (z (c m l))) (TwoPrimePentagons.cr (z (w m)) (z (c m l))) = 6 := fun m l => by
    rw [TwoPrimePentagons.cr_sq, len (T.lw m), len (T.lc m l), dz (T.wc m l)]; simp [val]; norm_num
  obtain ⟨s, s1, hs⟩ := normal_eq (w := z d) (c := z (w 2)) (d := z (c 2 0)) (n := 6) (by norm_num) (by rw [len ld]; simp [val]) (cr6 2 0) (dz (sym h3)) (dz (sym (S.base _ _ _ (T.lw 2) (T.lc 2 0) ld (T.wc 2 0) h3 (by rw [T.ic, id]))))
  obtain ⟨s', s1', hs'⟩ := normal_eq (w := z d') (c := z (w 0)) (d := z (c 0 2)) (n := 6) (by norm_num) (by rw [len ld']; simp [val]) (cr6 0 2) (dz (sym h4')) (dz (sym (S.base _ _ _ (T.lw 0) (T.lc 0 2) ld' (T.wc 0 2) h4' (by rw [T.ic, id']))))
  have wc' : ∀ m l, Q m 0 * C m l 0 + Q m 1 * C m l 1 + Q m 2 * C m l 2 = 0 := fun m l => by
    have := dz (T.wc m l); unfold dq at this; rw [hQ, hQ, hQ, hC, hC, hC] at this; exact_mod_cast this
  have five := five_dot (p := Q 2) (q := Q 0) (c := C 2 0) (c' := C 0 2) (Q1 2) (Q1 0) (C0 2 0).1 (C0 2 0).2 (C0 0 2).1 (C0 0 2).2 (wc' 2 0) (wc' 0 2)
    (by have t := (Qt 0).1; have t' := (Qt 2).1
        rw [T.tau, if_pos rfl] at t; rw [T.tau, if_neg (by decide)] at t'
        revert t t'
        rcases Q1 0 1 with h | h <;> rcases Q1 0 2 with h' | h' <;> rcases Q1 2 1 with k | k <;> rcases Q1 2 2 with k' | k' <;> rw [h, h', k, k'] <;> cases star 0 <;> norm_num)
    (by have t := (Qt 0).2; have t' := (Qt 2).2
        rw [T.tau, if_neg (by decide)] at t; rw [T.tau, if_neg (by decide)] at t'
        revert t t'
        rcases Q1 0 0 with h | h <;> rcases Q1 0 2 with h' | h' <;> rcases Q1 2 0 with k | k <;> rcases Q1 2 2 with k' | k' <;> rw [h, h', k, k'] <;> cases star 1 <;> norm_num)
  have dd : dq (z d) (z d') ^ 2 = 25 := by
    have e : dq (z d) (z d') = s * s' * dq (TwoPrimePentagons.cr (z (w 2)) (z (c 2 0))) (TwoPrimePentagons.cr (z (w 0)) (z (c 0 2))) := by
      rw [hs, hs']; unfold dq; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have f : (dq (TwoPrimePentagons.cr (z (w 2)) (z (c 2 0))) (TwoPrimePentagons.cr (z (w 0)) (z (c 0 2)))) ^ 2 = 25 := by
      have : ((25 : ℤ) : ℚ) = 25 := by norm_num
      rw [← this, ← five]; unfold dq TwoPrimePentagons.cr; simp only [cons_val_zero, cons_val_one, cons_val, hQ, hC]; push_cast; ring
    rw [e, mul_pow, mul_pow, s1, s1', f]; norm_num
  -- expansion in the blocking base
  have bn : ∀ {b}, L b = .B → dq (z b) (z b) = 5 := fun h => by rw [len h]; simp [val, a5]
  obtain ⟨-, ey⟩ := expand (u := z u) (b := z b) (c := z b') (l := 1) (m := 5) (n := 5) (by rw [len lu]; simp [val]) (bn lb) (bn lb') one_ne_zero (by norm_num) (by norm_num) (dz B.uv) (dz B.uw) (dz B.vw)
  have x1 := ey (z d) (z d'); have x2 := ey (z d) (z d); have x3 := ey (z d') (z d')
  rw [dz (sym h1), dz (sym h2)] at x1
  rw [dz (sym h1), len ld] at x2
  rw [dz (sym h2), len ld'] at x3
  simp only [val] at x2 x3
  obtain ⟨m1, n1, k1, u1⟩ := unit_five (U := dq (z d) (z u)) (v := dq (z d) (z b') / 5) (by push_cast at x2; linear_combination -x2)
  obtain ⟨m2, n2, k2, u2⟩ := unit_five (U := dq (z d') (z u)) (v := dq (z d') (z b) / 5) (by push_cast at x3; linear_combination -x3)
  have fin : (m1 * m2) * (m1 * m2) = 5 * (5 * ((n1 * n2) * (n1 * n2))) := by
    have : (((m1 * m2) * (m1 * m2) : ℤ) : ℚ) = ((5 * (5 * ((n1 * n2) * (n1 * n2))) : ℤ) : ℚ) := by
      have x1 : dq (z d) (z d') = dq (z d) (z u) * dq (z d') (z u) := by rw [x1]; ring
      rw [x1] at dd
      push_cast; rw [← u1, ← u2]; linear_combination ((n1 : ℚ) * n2) ^ 2 * dd
    exact_mod_cast this
  have p5 : Prime (5 : ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.1 Nat.prime_five
  have dv : (5 : ℤ) ∣ (m1 * m2) * (m1 * m2) := ⟨_, fin⟩
  rcases p5.dvd_or_dvd ((p5.dvd_or_dvd dv).elim (fun h => h) fun h => h) with h | h
  exacts [k1 h, k2 h]

end

/-- **Theorem (081k).**  A ray-critical system with rational squared cosines and turn rank four whose rays of label 1 are connected by right angles has at least four rays of label 3. -/
theorem four_body_diagonals {V : Type} {x : V → E} (hx : RayCritical x) (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4)
    (con : ∀ u v, HasLabel x u 1 → HasLabel x v 1 → Link x (fun v => HasLabel x v 1) u v) : ∃ f : Fin 4 → V, Function.Injective f ∧ ∀ i, HasLabel x (f i) 3 := by
  obtain ⟨a, L, y, R⟩ := exists_rep hx hr h4
  have l := R.label_iff hr
  simp only [(l _).1] at con
  simp only [(l _).2.2.2]
  by_contra few
  exact not_three R hr h4 con few

/-- **Theorem (081k), the rows**: outside the component of any ray of label 3 in the rays of labels 6 and 3 there are two more rays of label 3.  So there are at least two components, and if there are two,
each has at least two rays of label 3. -/
theorem two_outside {V : Type} {x : V → E} (hx : RayCritical x) (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4)
    (con : ∀ u v, HasLabel x u 1 → HasLabel x v 1 → Link x (fun v => HasLabel x v 1) u v) (w0 : V) : ∃ w1 w2, w1 ≠ w2 ∧ HasLabel x w1 3 ∧ HasLabel x w2 3 ∧
      ¬Link x (fun v => HasLabel x v 6 ∨ HasLabel x v 3) w0 w1 ∧ ¬Link x (fun v => HasLabel x v 6 ∨ HasLabel x v 3) w0 w2 := by
  obtain ⟨a, L, y, R⟩ := exists_rep hx hr h4
  have l := R.label_iff hr
  simp only [(l _).1] at con
  simp only [(l _).2.2.2, (l _).2.2.1]
  obtain ⟨idx, sgn, tau, S⟩ := exists_signs R
  have G : Ground x a L y idx sgn tau := ⟨R, hr, h4, con, S⟩
  obtain ⟨j, _, _, h⟩ := both_signs G w0
  obtain ⟨-, ⟨w1, c1, l1, r1, k1, o1, e1, s1⟩, w2, c2, l2, r2, k2, o2, e2, s2⟩ := h j (Or.inl rfl)
  refine ⟨w1, w2, fun e => ?_, l1, l2, r1, r2⟩
  have a := S.cw _ _ k1 l1 (R.symm' o1); have b := S.cw _ _ k2 l2 (R.symm' o2)
  rw [e1, s1, e] at a; rw [e2, s2] at b
  revert a b; cases tau w2 j <;> simp

end FourBodyDiagonals
