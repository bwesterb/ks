import RankFourTable.Phase

/-! # Two arithmetical lemmas, and the colouring that gives a `C` ray between an `A` ray and a `D` or `W` ray -/

open FiveClasses FiveLabels PrimeClearing

namespace RankFourTable

theorem at_val {q : ℕ} (hq : q.Prime) {r : ℚ} (r0 : r ≠ 0) : At q r ↔ 0 ≤ padicValRat q r := by
  have := Fact.mk hq
  rw [at_iff hq, padicNorm.eq_zpow_of_nonzero r0]
  have h1 : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
  rw [zpow_le_one_iff_right₀ h1]; omega

/-- A number that `q` divides exactly once, times a square: integral at `q` only if the square is. -/
theorem at_of_exact {q : ℕ} (hq : q.Prime) {k : ℤ} (h1 : (q : ℤ) ∣ k) (h2 : ¬(q : ℤ) ^ 2 ∣ k) {r : ℚ} (h : At q (k * r ^ 2)) : At q r := by
  have := Fact.mk hq
  by_cases r0 : r = 0
  · subst r0; simpa using at_int hq 0
  have k0 : k ≠ 0 := by rintro rfl; exact h2 (dvd_zero _)
  have kQ : (k : ℚ) ≠ 0 := by exact_mod_cast k0
  have v1 : padicValRat q (k : ℚ) = 1 := by
    rw [padicValRat.of_int]
    have a := (padicValInt_dvd_iff 1 k).1 (by simpa using h1)
    have b := (padicValInt_dvd_iff (p := q) 2 k).not.1 h2
    push Not at b
    have a := a.resolve_left k0
    have := b.2; omega
  rw [at_val hq (mul_ne_zero kQ (pow_ne_zero 2 r0)), padicValRat.mul kQ (pow_ne_zero 2 r0), v1, padicValRat.pow] at h
  rw [at_val hq r0]; push_cast at h; omega

/-- **The test of section 1**: `t` and `1 - t` both with odd order at `q`: then both orders are negative. -/
theorem pole {q : ℕ} (hq : q.Prime) {k m : ℤ} (k1 : (q : ℤ) ∣ k) (k2 : ¬(q : ℤ) ^ 2 ∣ k) (m1 : (q : ℤ) ∣ m) (m2 : ¬(q : ℤ) ^ 2 ∣ m) {t r s : ℚ}
    (h : t = k * r ^ 2) (h' : 1 - t = m * s ^ 2) : ¬At q t := by
  intro a
  have one : At q 1 := by simpa using at_int hq 1
  have hr := at_of_exact hq k1 k2 (h ▸ a)
  have hs := at_of_exact hq m1 m2 (h' ▸ at_sub hq one a)
  obtain ⟨k', rfl⟩ := k1
  obtain ⟨m', rfl⟩ := m1
  have w : At q (k' * r ^ 2 + m' * s ^ 2) := at_add hq (at_mul hq (at_int hq _) (at_pow hq hr 2)) (at_mul hq (at_int hq _) (at_pow hq hs 2))
  have := dvd_of_at hq (n := 1) (z := 1) w (by push_cast at h h' ⊢; linear_combination h + h')
  rw [pow_one] at this
  exact hq.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)

section
variable {V : Type} {R : V → V → Prop} {l : V → G} {c2 c3 : G} (P : Par8 R l c2 c3)

/-- **Section 1, third witness**: if `D` is independent, some `C` ray with a neighbour in `A` also has a neighbour in `D` or `W`. -/
theorem exists_C (hn : NoCol R) (hD : ∀ v w, R v w → P.D v → P.D w → False) : ∃ v y z, P.C v ∧ P.A y ∧ (P.D z ∨ P.W z) ∧ R v y ∧ R v z := by
  by_contra h
  push Not at h
  have h' : ∀ v y z, P.C v → P.A y → R v y → R v z → ¬P.D z ∧ ¬P.W z := fun v y z a b c d => ⟨fun e => h v y z a b (Or.inl e) c d, fun e => h v y z a b (Or.inr e) c d⟩
  refine P.meet8 hn {v | P.t v = 3 ∨ (P.t v = 1 ∧ P.i v = 0) ∨ (P.C v ∧ P.i v ≠ 0 ∧ P.s v = true ∧ ∃ y, P.A y ∧ R v y)} ?_ ?_ ?_ ?_ ?_ ?_
  · rintro v hv w hw vw
    have a := P.rule vw
    have wv := P.symm _ _ vw
    rcases hv with hv | hv | ⟨c, i, s, y, hy, vy⟩ <;> rcases hw with hw | hw | ⟨c', i', s', y', hy', wy⟩
    · omega
    · omega
    · exact (h' w y' v c' hy' wy wv).2 hv
    · omega
    · exact a.1 hv.1 hw.1 (hv.2.trans hw.2.symm)
    · exact i' ((a.2.1 hv.1 c'.1).1.symm.trans hv.2)
    · exact (h' v y w c hy vy vw).2 hw
    · exact i ((a.2.2.1 c.1 hw.1).1.trans hw.2)
    · have := (a.2.2.2.1 c.1 c'.1).2; rw [s, s'] at this; cases this
  · intro u v w uv uw vw a b c
    rcases P.idx 0 uv uw vw a.1 b.1 c.1 with e | e | e
    exacts [Or.inl (Or.inr (Or.inl ⟨a.1, e⟩)), Or.inr (Or.inl (Or.inr (Or.inl ⟨b.1, e⟩))), Or.inr (Or.inr (Or.inr (Or.inl ⟨c.1, e⟩)))]
  · intro u v w uv uw vw a b c
    rcases P.idx 0 uv uw vw a.1 b.1 c.1 with e | e | e
    exacts [Or.inl (Or.inr (Or.inl ⟨a.1, e⟩)), Or.inr (Or.inl (Or.inr (Or.inl ⟨b.1, e⟩))), Or.inr (Or.inr (Or.inr (Or.inl ⟨c.1, e⟩)))]
  · intro u v w uv uw vw a b c
    by_cases e : P.i u = 0
    · exact Or.inl (Or.inr (Or.inl ⟨a.1, e⟩))
    · have i1 := ((P.rule uv).2.1 a.1 b.1).1
      have i2 := ((P.rule uw).2.1 a.1 c.1).1
      have s := ((P.rule vw).2.2.2.1 b.1 c.1).2
      cases hs : P.s v
      · rw [hs] at s
        have : P.s w = true := by revert s; cases P.s w <;> simp
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, i2 ▸ e, this, u, a, P.symm _ _ uw⟩)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨b, i1 ▸ e, hs, u, a, P.symm _ _ uv⟩)))
  · intro u v w _ _ vw _ b c; exact (hD v w vw b c).elim
  · intro u v w _ _ _ a _ _; exact Or.inl (Or.inl a)

/-- A `B` ray has an `A` neighbour, if `D` is independent. -/
theorem B_has_A (T : Tight R) (hD : ∀ v w, R v w → P.D v → P.D w → False) {v : V} (hv : P.B v) : ∃ u, P.A u ∧ R v u := by
  obtain ⟨y, z, vy, vz, yz⟩ := T.base v
  have a := P.rule vy; have b := P.rule vz; have c := P.rule yz
  have uu := P.uuu8 v y z vy vz yz hv.1
  rcases P.parts y with h | h | h | h | h
  · exact ⟨y, h, vy⟩
  · rcases P.parts z with k | k | k | k | k
    · exact ⟨z, k, vz⟩
    · have := uu h.1 k.1; rw [hv.2, h.2, k.2] at this; cases this
    · have := (b.2.1 hv.1 k.1).2; rw [hv.2, k.2] at this; cases this
    · exact (a.1 hv.1 h.1 ((b.2.1 hv.1 k.1).1.trans (c.2.1 h.1 k.1).1.symm)).elim
    · have := b.2.2.2.2.2 k; have := hv.1; omega
  · have := (a.2.1 hv.1 h.1).2; rw [hv.2, h.2] at this; cases this
  · rcases P.parts z with k | k | k | k | k
    · exact ⟨z, k, vz⟩
    · exact (b.1 hv.1 k.1 ((a.2.1 hv.1 h.1).1.trans (c.2.2.1 h.1 k.1).1)).elim
    · have := (b.2.1 hv.1 k.1).2; rw [hv.2, k.2] at this; cases this
    · exact (hD y z yz h k).elim
    · have := b.2.2.2.2.2 k; have := hv.1; omega
  · have := a.2.2.2.2.2 h; have := hv.1; omega

end
end RankFourTable
