import FieldRecovered.Ladder

/-! # Section 4: the chain at one axis needs six leaves and two diagonals -/

open TriangleRules OneFailure AnyDeletion

namespace FieldRecovered

variable {V : Type} {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

/-- A leaf of the chain at the axis `i`: at a right angle to a blocker of the axis, with the ratio `t` between transverse and axial component, and bounds for `t`. -/
def Leaf (G : SimpleGraph V) (S : Set V) (a : V → Fin 3 → ℝ) (n m : ℝ) (i j k : Fin 3) (w : V) : Prop :=
  (∃ s ∈ S, G.Adj s w) ∧ a w i ≠ 0 ∧ ∃ e t : ℝ, e ^ 2 = 1 ∧ a w j = -(e * m) * t * a w i ∧ a w k = n * t * a w i ∧ t ^ 2 ≤ (n + m) ^ 2 ∧ 1 ≤ (n + m) ^ 2 * t ^ 2

/-- **What the chain at the axis `i` shows**: six leaves, and two interiors that differ in the coordinate `i` only. -/
structure Found [Fintype V] (G : SimpleGraph V) (S : Set V) (a : V → Fin 3 → ℝ) (n m : ℝ) (i j k : Fin 3) : Prop where
  leaves : ∃ L : Finset V, L.card = 6 ∧ ∀ w ∈ L, Leaf G S a n m i j k w
  two : ∃ c ∈ S, ∃ c' ∈ S, (∀ l, a c l ≠ 0) ∧ (∀ l, a c' l ≠ 0) ∧ a c' j * a c i = -(a c j * a c' i) ∧ a c' k * a c i = -(a c k * a c' i)

theorem ladder_inj {q d t : ℝ} (t2 : t ^ 2 = 1) (q1 : 1 < q) (d0 : 0 < d) (d1 : d < 1) :
    Function.Injective fun p : Fin 3 × Bool => cond p.2 (t * (q * d ^ (p.1 : ℕ))) (-t * (q * d ^ (p.1 : ℕ))⁻¹) := by
  have q0 : 0 < q := by linarith
  have tn : t ≠ 0 := fun h => by rw [h] at t2; norm_num at t2
  have pw : ∀ k l : Fin 3, q * d ^ (k : ℕ) = q * d ^ (l : ℕ) → k = l := fun k l h =>
    Fin.ext (pow_right_injective₀ d0 d1.ne (mul_left_cancel₀ q0.ne' h))
  have ps : ∀ k : Fin 3, 0 < q * d ^ (k : ℕ) := fun k => by positivity
  rintro ⟨k, b⟩ ⟨l, b'⟩ h
  cases b <;> cases b' <;> simp only [cond_true, cond_false] at h
  · rw [pw k l (inv_injective (mul_left_cancel₀ (neg_ne_zero.2 tn) h))]
  · exfalso
    have h' : -(q * d ^ (k : ℕ))⁻¹ = q * d ^ (l : ℕ) := mul_left_cancel₀ tn (by linear_combination h)
    have := ps l; have := inv_pos.2 (ps k); linarith
  · exfalso
    have h' : q * d ^ (k : ℕ) = -(q * d ^ (l : ℕ))⁻¹ := mul_left_cancel₀ tn (by linear_combination h)
    have := ps k; have := inv_pos.2 (ps l); linarith
  · rw [pw k l (mul_left_cancel₀ tn h)]

set_option maxHeartbeats 1600000 in
theorem found [Fintype V] (T : Two G F S a b) {n m : ℝ} (m0 : 0 < m) (mn : m < n) (u : n ^ 2 + m ^ 2 = 1) (D : Turn S a b (m ^ 2))
    (Sg : ∀ i, ∀ s ∈ S, a s i = 0 → b s (i + 1) * b s (i + 2) = a s (i + 1) * a s (i + 2)) (Si : ∀ t ∈ S, (∀ i, a t i ≠ 0) → ∀ i, b t i * b t (i + 1) = a t i * a t (i + 1)) :
    Found G S a n m 0 1 2 := by
  have n0 : 0 < n := m0.trans mn
  have half : m ^ 2 ≠ 1 / 2 := fun h => by nlinarith
  obtain ⟨hx, eG⟩ := isKS T.A T.nc
  -- the two blockers by the sign of their slope
  have squares : ∀ s ∈ S, a s 0 = 0 → a s 1 ^ 2 = n ^ 2 ∧ a s 2 ^ 2 = m ^ 2 ∧ b s 1 ^ 2 = m ^ 2 ∧ b s 2 ^ 2 = n ^ 2 := fun s hs h => by
    obtain ⟨g1, g2, g3, g4⟩ := D 0 s hs h
    exact ⟨by linarith [g1, show a s 1 ^ 2 = a s (0 + 1) ^ 2 from rfl], g2, g3, by linarith [g4, show b s 2 ^ 2 = b s (0 + 2) ^ 2 from rfl]⟩
  have sign : ∀ s ∈ S, a s 0 = 0 → ∃ o, a s 1 * a s 2 = sg o * (n * m) := fun s hs h => by
    obtain ⟨g1, g2, -, -⟩ := squares s hs h
    have : (a s 1 * a s 2 - n * m) * (a s 1 * a s 2 + n * m) = 0 := by linear_combination (a s 2 ^ 2) * g1 + n ^ 2 * g2
    rcases mul_eq_zero.1 this with h | h
    exacts [⟨true, by simp only [sg, cond_true]; linarith⟩, ⟨false, by simp only [sg, cond_false]; linarith⟩]
  have uq : ∀ s ∈ S, ∀ s' ∈ S, a s 0 = 0 → a s' 0 = 0 → a s 1 * a s 2 = a s' 1 * a s' 2 → s = s' := fun s hs s' hs' h h' e => by
    obtain ⟨g1, g2, -, -⟩ := squares s hs h; obtain ⟨g1', g2', -, -⟩ := squares s' hs' h'
    refine T.A.para (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) h h' (mul_right_cancel₀ (T.side hs (by decide : (0 : Fin 3) ≠ 1) h) ?_)
    linear_combination (a s' 2) * g1 - (a s' 2) * g1' - (a s' 1) * e
  obtain ⟨c1, c2, h1, h2, z1, z2, k1, k2⟩ : ∃ c1 c2, c1 ∈ S ∧ c2 ∈ S ∧ a c1 0 = 0 ∧ a c2 0 = 0 ∧ a c1 1 * a c1 2 = n * m ∧ a c2 1 * a c2 2 = -(n * m) := by
    obtain ⟨s, hs, s', hs', ne, z, z'⟩ := T.pair 0
    obtain ⟨o, ho⟩ := sign s hs z; obtain ⟨o', ho'⟩ := sign s' hs' z'
    cases o <;> cases o' <;> simp only [sg, cond_true, cond_false, one_mul, neg_mul] at ho ho'
    exacts [absurd (uq s hs s' hs' z z' (ho.trans ho'.symm)) ne, ⟨s', s, hs', hs, z', z, ho', ho⟩, ⟨s, s', hs, hs', z, z', ho, ho'⟩, absurd (uq s hs s' hs' z z' (ho.trans ho'.symm)) ne]
  have cS : ∀ s, cen c1 c2 s ∈ S := fun s => by cases s; exacts [h2, h1]
  have c0 : ∀ s, a (cen c1 c2 s) 0 = 0 := fun s => by cases s; exacts [z2, z1]
  have cp : ∀ s, a (cen c1 c2 s) 1 * a (cen c1 c2 s) 2 = sg s * (n * m) := fun s => by cases s <;> simp only [sg, cen, cond_true, cond_false]; exacts [by linarith, by linarith]
  have mk : ∀ {c : V → Fin 3 → ℝ} {p q : ℝ}, 0 < p → 0 < q → p ^ 2 + q ^ 2 = 1 → (∀ s, c (cen c1 c2 s) 0 = 0) → (∀ s, c (cen c1 c2 s) 1 ^ 2 = p ^ 2) → (∀ s, c (cen c1 c2 s) 1 * c (cen c1 c2 s) 2 = sg s * (p * q)) → Ctr c c1 c2 p q :=
    fun {c p q} hp hq e z h h' => ⟨e, z, fun s => by
      have n1 : c (cen c1 c2 s) 1 ≠ 0 := fun k => by have := h s; rw [k] at this; have : 0 < p ^ 2 := by positivity
                                                     linarith
      refine ⟨c (cen c1 c2 s) 1 / p, div_ne_zero n1 hp.ne', by field_simp, mul_left_cancel₀ n1 ?_⟩
      rw [h' s, show c (cen c1 c2 s) 1 * (c (cen c1 c2 s) 1 / p * (sg s * q)) = c (cen c1 c2 s) 1 ^ 2 * (sg s * q) / p by ring, h s]
      field_simp⟩
  have A : Ctr a c1 c2 n m := mk n0 m0 u c0 (fun s => (squares _ (cS s) (c0 s)).1) cp
  have B : Ctr b c1 c2 m n := mk m0 n0 (by linarith) (fun s => (T.zero (cS s) 0).2 (c0 s)) (fun s => (squares _ (cS s) (c0 s)).2.2.1) fun s => by
    rw [show b (cen c1 c2 s) 1 * b (cen c1 c2 s) 2 = a (cen c1 c2 s) 1 * a (cen c1 c2 s) 2 from Sg 0 _ (cS s) (c0 s), cp]; ring
  have hB : ∀ s, s ∈ blockers G S (F 0) ↔ s = c1 ∨ s = c2 := fun s => by
    refine ⟨fun ⟨hs, h⟩ => ?_, ?_⟩
    · have z := T.A.zero_of h
      obtain ⟨o, ho⟩ := sign s hs z
      cases o <;> simp only [sg, cond_true, cond_false, one_mul, neg_mul] at ho
      exacts [Or.inr (uq s hs c2 h2 z z2 (ho.trans k2.symm)), Or.inl (uq s hs c1 h1 z z1 (ho.trans k1.symm))]
    · rintro (rfl | rfl)
      exacts [⟨h1, (T.A.adjF (T.out h1 0)).2 z1⟩, ⟨h2, (T.A.adjF (T.out h2 0)).2 z2⟩]
  have dc : SignField.DeletionColouring G S (F 0) := ⟨T.fail.out 0, T.fail.indep, fun p q r hb np nq nr => by
    rcases T.fail.met p q r hb with k | k | k | k
    · exact Or.inl k
    · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr k)
    · rcases k 0 with k | k | k; exacts [absurd k.symm np, absurd k.symm nq, absurd k.symm nr]⟩
  have hB' := hB; have dc' := dc
  rw [← eG] at hB' dc'
  obtain ⟨s, y, z, st, fy, fz⟩ := conflict hx dc' hB'
  obtain ⟨c, o, i, I⟩ := exists_inv T A B hB hx eG fy
  obtain ⟨c', o', i', I'⟩ := exists_inv T A B hB hx eG fz
  have lf := leaf_free hx hB' st; have lf' := leaf_free hx hB' st.swap
  have st0 := st.1
  rw [eG] at lf lf' st0
  have y0 : a y 0 ≠ 0 := fun e => lf ((T.A.adjF st.2.1.symm).2 e).symm
  have z0 : a z 0 ≠ 0 := fun e => lf' ((T.A.adjF st.2.2.symm).2 e).symm
  have y0' : b y 0 ≠ 0 := fun e => lf ((T.B.adjF st.2.1.symm).2 e).symm
  have z0' : b z 0 ≠ 0 := fun e => lf' ((T.B.adjF st.2.2.symm).2 e).symm
  have E1 := A.perp T.A st0.1 y0 z0 st0.2.2
  have E2 := B.perp T.B st0.1 y0' z0' st0.2.2
  rw [I.fst, I'.fst] at E1; rw [I.snd, I'.snd] at E2
  generalize hd : n ^ 2 - m ^ 2 = d at *
  have hd' : m ^ 2 - n ^ 2 = -d := by linarith
  rw [hd'] at E2
  have nm := mul_pos n0 m0
  have d0 : 0 < d := by rw [← hd]; nlinarith
  have d1 : d < 1 := by have : 0 < m ^ 2 := by positivity
                        linarith
  have dk : d ^ 2 = 1 - (2 * (n * m)) ^ 2 := by rw [← hd]; linear_combination (n ^ 2 + m ^ 2 + 1) * u
  have K1 : 2 * (n * m) < 1 := by nlinarith [sq_pos_of_pos (sub_pos.2 mn)]
  -- both ends have the high value
  have hi := ends T n0 m0 u D half Si o I.mem I.c0
  have hi' := ends T n0 m0 u D half Si o' I'.mem I'.c0
  have big : 1 ≤ (hh n m o (a c) * hh m n o (b c)) ^ 2 * (hh n m o' (a c') * hh m n o' (b c')) ^ 2 := by
    have e : ((d ^ i * d ^ i') * ((-d) ^ i * (-d) ^ i')) ^ 2 * ((hh n m o (a c) * hh m n o (b c)) ^ 2 * (hh n m o' (a c') * hh m n o' (b c')) ^ 2) = 1 := by
      have f1 : d ^ i * hh n m o (a c) * (d ^ i' * hh n m o' (a c')) = -1 := by linarith
      have f2 : (-d) ^ i * hh m n o (b c) * ((-d) ^ i' * hh m n o' (b c')) = -1 := by linarith
      calc _ = (d ^ i * hh n m o (a c) * (d ^ i' * hh n m o' (a c'))) ^ 2 * ((-d) ^ i * hh m n o (b c) * ((-d) ^ i' * hh m n o' (b c'))) ^ 2 := by ring
        _ = 1 := by rw [f1, f2]; norm_num
    have l : ((d ^ i * d ^ i') * ((-d) ^ i * (-d) ^ i')) ^ 2 ≤ 1 := by
      have : ((d ^ i * d ^ i') * ((-d) ^ i * (-d) ^ i')) ^ 2 = (d ^ (i + i')) ^ 4 := by
        have : ((-d) ^ i * (-d) ^ i') ^ 2 = (d ^ i * d ^ i') ^ 2 := by rw [← pow_add, ← pow_add, ← pow_mul, ← pow_mul, mul_comm, pow_mul, pow_mul, neg_sq]
        rw [mul_pow, this, pow_add]; ring
      rw [this]; exact pow_le_one₀ (by positivity) (pow_le_one₀ d0.le d1.le)
    rw [← e]
    exact mul_le_of_le_one_left (by positivity) l
  have high : ∀ {c : V} {o : Bool}, (∀ i, a c i ≠ 0) ∧ (∃ t : ℝ, t ^ 2 = 1 ∧ hh n m o (a c) = t * (n + m) ∧ hh m n o (b c) = t * (n + m) ∧ a c 1 = -(sg o * t) * a c 0 ∧ a c 2 = t * a c 0) →
      (hh n m o (a c) * hh m n o (b c)) ^ 2 = (1 + 2 * (n * m)) ^ 2 := by
    rintro c o ⟨-, t, t2, h1, h2, -⟩
    have q : (n + m) ^ 2 = 1 + 2 * (n * m) := by linear_combination u
    rw [h1, h2, ← q]; linear_combination ((n + m) ^ 4 * (t ^ 2 + 1)) * t2
  have up : ∀ {X : ℝ}, X = (n * m) ^ 2 ∨ X = (1 - 2 * (n * m)) ^ 2 → X * (1 + 2 * (n * m)) ^ 2 < 1 := fun {X} h => by
    generalize n * m = k at *
    have k0 : 0 < k := nm
    rcases h with rfl | rfl
    · rw [← mul_pow]; exact pow_lt_one₀ (by positivity) (by nlinarith) two_ne_zero
    · rw [← mul_pow]; exact pow_lt_one₀ (by nlinarith) (by nlinarith) two_ne_zero
  have le : ∀ {X : ℝ}, X = (n * m) ^ 2 ∨ X = (1 - 2 * (n * m)) ^ 2 → X ≤ (1 + 2 * (n * m)) ^ 2 := fun {X} h => by
    generalize n * m = k at *
    have k0 : 0 < k := nm
    rcases h with rfl | rfl <;> nlinarith
  have H : (∀ i, a c i ≠ 0) ∧ ∃ t : ℝ, t ^ 2 = 1 ∧ hh n m o (a c) = t * (n + m) ∧ hh m n o (b c) = t * (n + m) ∧ a c 1 = -(sg o * t) * a c 0 ∧ a c 2 = t * a c 0 := by
    rcases or_assoc.2 hi with h | h
    · exfalso
      have b2 : (hh n m o' (a c') * hh m n o' (b c')) ^ 2 ≤ (1 + 2 * (n * m)) ^ 2 := by
        rcases or_assoc.2 hi' with h' | h'; exacts [le h', (high h').le]
      have := mul_le_mul_of_nonneg_left b2 (sq_nonneg (hh n m o (a c) * hh m n o (b c)))
      linarith [up h]
    · exact h
  have H' : (∀ i, a c' i ≠ 0) ∧ ∃ t : ℝ, t ^ 2 = 1 ∧ hh n m o' (a c') = t * (n + m) ∧ hh m n o' (b c') = t * (n + m) ∧ a c' 1 = -(sg o' * t) * a c' 0 ∧ a c' 2 = t * a c' 0 := by
    rcases or_assoc.2 hi' with h | h
    · exfalso
      rw [high H] at big
      linarith [up h]
    · exact h
  obtain ⟨int, t, t2, g1, g2, g3, g4⟩ := H
  obtain ⟨int', t', t2', g1', g2', g3', g4'⟩ := H'
  have q0 : 0 < n + m := by linarith
  have qq : (n + m) ^ 2 = 1 + 2 * (n * m) := by linear_combination u
  have q1 : 1 < n + m := by nlinarith
  rw [g1, g1'] at E1; rw [g2, g2'] at E2
  have E1' : d ^ (i + i') * (t * t' * (n + m) ^ 2) = -1 := by rw [pow_add]; linear_combination E1
  have E2' : (-d) ^ (i + i') * (t * t' * (n + m) ^ 2) = -1 := by rw [pow_add]; linear_combination E2
  have dN : 0 < d ^ (i + i') := by positivity
  have ev : Even (i + i') := by
    by_contra k
    rw [Nat.not_even_iff_odd] at k
    rw [k.neg_pow] at E2'; linarith
  have tt : t' = -t := by
    have s : (t * t' - 1) * (t * t' + 1) = 0 := by linear_combination t' ^ 2 * t2 + t2'
    rcases mul_eq_zero.1 s with h | h
    · exfalso
      have e : t * t' = 1 := by linarith
      rw [e, one_mul] at E1'
      have : 0 < d ^ (i + i') * (n + m) ^ 2 := by positivity
      linarith
    · linear_combination t * h - t' * t2
  have oo : o = o' := by
    exact (by decide : ∀ s o o' : Bool, (s = o ↔ s = o') → o = o') s o o' (I.par.trans ((Nat.even_add.1 ev).trans I'.par.symm))
  subst oo
  have E3 : d ^ (i + i') * (n + m) ^ 2 = 1 := by rw [tt] at E1'; linear_combination -E1' - d ^ (i + i') * (n + m) ^ 2 * t2
  have N2 : 2 ≤ i + i' := by
    by_contra k
    have : i + i' = 0 := by obtain ⟨r, hr⟩ := ev; omega
    rw [this, pow_zero, one_mul] at E3; nlinarith
  have Q2 : 1 ≤ (n + m) ^ 2 * d ^ 2 := by
    have := pow_le_pow_of_le_one d0.le d1.le N2
    rw [← E3, mul_comm]; exact mul_le_mul_of_nonneg_left this (by positivity)
  -- the six leaves
  have rung : ∀ k : Fin 3, Rung G F a c1 c2 n m (t * ((n + m) * d ^ (k : ℕ))) := fun k => by
    rcases Nat.lt_or_ge i k with l | l
    · have l' : i + i' - k ≤ i' := by omega
      have h := I'.rung (i + i' - k) l'
      rw [g1', tt] at h
      obtain ⟨s, y, z, hb, ny, nz, y0, z0, e⟩ := h
      refine ⟨s, z, y, ⟨hb.2.1, hb.1, hb.2.2.symm⟩, nz, ny, z0, y0, ?_⟩
      have p := A.perp T.A hb.1 y0 z0 hb.2.2
      rw [hd] at e; rw [e] at p
      have k2 : (k : ℕ) ≤ i + i' := by have := k.2; omega
      have pw : d ^ (i + i' - k) * d ^ (k : ℕ) = d ^ (i + i') := by rw [← pow_add, Nat.sub_add_cancel k2]
      have nz' : d ^ (i + i' - (k : ℕ)) * (-t * (n + m)) ≠ 0 := mul_ne_zero (by positivity) (mul_ne_zero (neg_ne_zero.2 fun h => by rw [h] at t2; norm_num at t2) q0.ne')
      refine mul_left_cancel₀ nz' ?_
      linear_combination p + (t ^ 2 * (n + m) ^ 2) * pw + t ^ 2 * E3 + t2
    · have h := I.rung k l
      rw [hd, g1] at h
      convert h using 1; ring
  choose s' y' z' hb ny nz y0' z0' ey using rung
  have ez : ∀ k, hh n m (s' k) (a (z' k)) = -t * ((n + m) * d ^ (k : ℕ))⁻¹ := fun k => by
    have p := A.perp T.A (hb k).1 (y0' k) (z0' k) (hb k).2.2
    rw [ey] at p
    have : (n + m) * d ^ (k : ℕ) ≠ 0 := by positivity
    have tn : t ≠ 0 := fun h => by rw [h] at t2; norm_num at t2
    refine mul_left_cancel₀ (mul_ne_zero tn this) ?_
    rw [show t * ((n + m) * d ^ (k : ℕ)) * (-t * ((n + m) * d ^ (k : ℕ))⁻¹) = -t ^ 2 * (((n + m) * d ^ (k : ℕ)) * ((n + m) * d ^ (k : ℕ))⁻¹) by ring, mul_inv_cancel₀ this]
    linear_combination p + t2
  let g : Fin 3 × Bool → V := fun p => cond p.2 (y' p.1) (z' p.1)
  have gr : ∀ p, a (g p) 2 = n * (cond p.2 (t * ((n + m) * d ^ (p.1 : ℕ))) (-t * ((n + m) * d ^ (p.1 : ℕ))⁻¹)) * a (g p) 0 := by
    rintro ⟨k, b⟩
    cases b
    · simp only [g, cond_false]; rw [← ez]; exact (A.leaf T.A (hb k).2.1 (z0' k)).2
    · simp only [g, cond_true]; rw [← ey]; exact (A.leaf T.A (hb k).1 (y0' k)).2
  have g0 : ∀ p, a (g p) 0 ≠ 0 := by
    rintro ⟨k, b⟩; cases b; exacts [z0' k, y0' k]
  have inj : Function.Injective g := fun p p' h => by
    refine ladder_inj t2 q1 d0 d1 ?_
    have e := gr p; rw [h, gr p'] at e
    exact (mul_left_cancel₀ n0.ne' (mul_right_cancel₀ (g0 p') e)).symm
  have bd : ∀ k : Fin 3, (t * ((n + m) * d ^ (k : ℕ))) ^ 2 ≤ (n + m) ^ 2 ∧ 1 ≤ (n + m) ^ 2 * (t * ((n + m) * d ^ (k : ℕ))) ^ 2 := fun k => by
    have e : (t * ((n + m) * d ^ (k : ℕ))) ^ 2 = (n + m) ^ 2 * (d ^ (k : ℕ)) ^ 2 := by rw [mul_pow, t2]; ring
    have l1 : (d ^ (k : ℕ)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ d0.le d1.le)
    have l2 : d ^ 2 ≤ d ^ (k : ℕ) := pow_le_pow_of_le_one d0.le d1.le (by have := k.2; omega)
    have l3 : 1 ≤ ((n + m) ^ 2 * d ^ (k : ℕ)) ^ 2 := one_le_pow₀ (Q2.trans (mul_le_mul_of_nonneg_left l2 (by positivity)))
    rw [e]
    exact ⟨mul_le_of_le_one_right (by positivity) l1, by linarith [l3, show ((n + m) ^ 2 * d ^ (k : ℕ)) ^ 2 = (n + m) ^ 2 * ((n + m) ^ 2 * (d ^ (k : ℕ)) ^ 2) by ring]⟩
  refine ⟨⟨Finset.univ.map ⟨g, inj⟩, by rw [Finset.card_map]; simp, fun w hw => ?_⟩, c, I.mem, c', I'.mem, int, int', ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hw
    obtain ⟨k, b⟩ := p
    obtain ⟨b1, b2⟩ := bd k
    cases b
    · refine ⟨⟨_, cS (s' k), (hb k).2.1⟩, z0' k, sg (s' k), _, sg_sq _, (A.leaf T.A (hb k).2.1 (z0' k)).1, (A.leaf T.A (hb k).2.1 (z0' k)).2, ?_, ?_⟩ <;> rw [ez]
      all_goals
        have e : (-t * ((n + m) * d ^ (k : ℕ))⁻¹) ^ 2 = ((t * ((n + m) * d ^ (k : ℕ))) ^ 2)⁻¹ := by rw [mul_pow, mul_pow, neg_sq, t2, inv_pow, one_mul, one_mul]
        have p0 : 0 < (t * ((n + m) * d ^ (k : ℕ))) ^ 2 := by by_contra k; push Not at k; nlinarith [sq_nonneg (n + m)]
        rw [e]
      · rw [inv_le_iff_one_le_mul₀ p0]; exact b2
      · rw [← div_eq_mul_inv, le_div_iff₀ p0, one_mul]; exact b1
    · exact ⟨⟨_, cS (s' k), (hb k).1⟩, y0' k, sg (s' k), _, sg_sq _, (A.leaf T.A (hb k).1 (y0' k)).1, (A.leaf T.A (hb k).1 (y0' k)).2, by rw [ey]; exact b1, by rw [ey]; exact b2⟩
  · rw [g3', g3, tt]; ring
  · rw [g4', g4, tt]; ring

end FieldRecovered
