import SharedMate.Certs

/-!
# The finite count: every pattern stays below 1
-/

namespace SharedMate

open Finset
variable {ι : Type*} {D : Dat} {ev : ℕ → ℕ} {P : Finset ι} {h u d : ι → ℕ} {q : ℕ → ℕ → ℕ}

lemma evs_congr (C : Cert) {ev ev' : ℕ → ℕ} (h : ∀ g ∈ grps, ev g = ev' g) : C.evs ev = C.evs ev' := by
  unfold Cert.evs
  rw [h 0 (by simp [grps]), h 1 (by simp [grps]), h 2 (by simp [grps]), h 4 (by simp [grps]), h 6 (by simp [grps])]

lemma ind_nonneg (b : Bool) : 0 ≤ ind b := by unfold ind; split_ifs <;> norm_num

/-- **The finite count of math-model 024**: a possible pattern has total charge below `1`. -/
theorem total_lt (H : Abs D ev P h u d q) (v : D.valid = true) :
    D.const + ∑ p ∈ P, D.cost (h p) (u p) (d p) < 10 ^ 8 := by
  have k : D.kc 0 ≤ 4 ∧ D.kc 1 ≤ 4 ∧ D.kc 2 ≤ 4 := by
    simp only [Dat.valid, Bool.and_eq_true] at v
    exact ⟨Nat.le_of_ble_eq_true v.1.1.1.1.1.1.1, Nat.le_of_ble_eq_true v.1.1.1.1.1.1.2, Nat.le_of_ble_eq_true v.1.1.1.1.1.2⟩
  have m0 : D.mv < 5 :=
    Nat.lt_succ_of_le (le_trans ((Nat.le_add_right D.mv _).trans (Nat.le_add_right _ _) : D.mv ≤ D.kc 0) k.1)
  have m1 : D.mx < 5 :=
    Nat.lt_succ_of_le (le_trans ((Nat.le_add_right D.mx _).trans (Nat.le_add_right _ _) : D.mx ≤ D.kc 1) k.2.1)
  have m2 : D.my < 5 :=
    Nat.lt_succ_of_le (le_trans ((Nat.le_add_right D.my _).trans (Nat.le_add_right _ _) : D.my ≤ D.kc 2) k.2.2)
  have c := checked D.j D.vx D.vy D.xy ⟨D.mv, m0⟩ ⟨D.mx, m1⟩ ⟨D.my, m2⟩
  have c : D.check = true := c
  unfold Dat.check at c
  rw [v, Bool.not_true, Bool.false_or] at c
  split_ifs at c with s
  · -- two private neighbours at each centre
    have sj : D.vx = false ∧ D.vy = false ∧ D.xy = false ∧ D.mv = 2 := by
      simp only [Dat.special, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at s
      exact ⟨s.1.1.1.1.1.2, s.1.1.1.1.2, s.1.1.1.2, s.1.1.2⟩
    have e : ∀ g ∈ grps, (0:ℤ) ≤ ev g := fun _ _ => by positivity
    have mem : ∀ p ∈ P, h p = 0 ∨ h p = 1 ∨ h p = 2 ∨ h p = 4 ∨ h p = 6 := fun p hp => by
      simpa [grps] using (H.typ p hp).1
    have e0 := H.evr 0 (by simp [grps]); have e1 := H.evr 1 (by simp [grps]); have e2 := H.evr 2 (by simp [grps])
    have e4 := H.evr 4 (by simp [grps]); have e6 := H.evr 6 (by simp [grps])
    have z1 : ev 1 = 0 := by
      have : ∑ p ∈ P, ind (h p == 1 && bit (u p) 0) = 0 := Finset.sum_eq_zero fun p hp => by
        by_cases k : h p = 1
        · have o := (H.typ p hp).2.2
          simp only [Dat.okT, Dat.okc, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at o
          have b : bit (h p) 0 = true := by rw [k]; decide
          have : bit (u p) 0 = false := by
            rcases o.1.1.2 with o | o
            · exact o
            · rw [b] at o; simp at o
          rw [this, Bool.and_false]; rfl
        · have : (h p == 1) = false := by simpa using k
          rw [this, Bool.false_and]; rfl
      rw [e1] at this; exact_mod_cast this
    have sum : ev 0 + ev 1 + ev 2 + ev 4 + ev 6 = 2 := by
      have := H.con 0 (by norm_num)
      have t : ∑ p ∈ P, ind (bit (u p) 0) = ev 0 + ev 1 + ev 2 + ev 4 + ev 6 := by
        rw [← e0, ← e1, ← e2, ← e4, ← e6]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        rcases mem p hp with e | e | e | e | e <;> cases bit (u p) 0 <;> simp [e, ind]
      rw [t] at this
      have m : D.m 0 = 2 := by simp [Dat.m, sj.2.2.2]
      rw [m] at this; exact_mod_cast this
    have b1 : ev 2 + ev 6 ≤ 1 := by
      have := H.com 0 1 (by norm_num) (by norm_num)
      have t : (ev 2 + ev 6 : ℤ) ≤ ∑ p ∈ P, wco 0 1 (h p) (u p) := by
        rw [← e2, ← e6, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p hp => ?_
        unfold wco
        generalize bit (u p) 0 = a
        generalize bit (u p) 1 = b
        rcases mem p hp with e | e | e | e | e <;> rw [e] <;> revert a b <;> decide
      have : (ev 2 + ev 6 : ℤ) ≤ 1 := by
        have n : 0 ≤ D.common 0 1 := by unfold Dat.common; positivity
        linarith
      exact_mod_cast this
    have b2 : ev 4 + ev 6 ≤ 1 := by
      have := H.com 0 2 (by norm_num) (by norm_num)
      have t : (ev 4 + ev 6 : ℤ) ≤ ∑ p ∈ P, wco 0 2 (h p) (u p) := by
        rw [← e4, ← e6, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun p hp => ?_
        unfold wco
        generalize bit (u p) 0 = a
        generalize bit (u p) 2 = b
        rcases mem p hp with e | e | e | e | e <;> rw [e] <;> revert a b <;> decide
      have : (ev 4 + ev 6 : ℤ) ≤ 1 := by
        have n : 0 ≤ D.common 0 2 := by unfold Dat.common; positivity
        linarith
      exact_mod_cast this
    rw [List.all_eq_true] at c
    have c' := c (ev 2 + 2 * ev 4 + 4 * ev 6) (by simp; omega)
    have fin : ∀ a b f : ℕ, a ≤ 1 → b ≤ 1 → f ≤ 1 → ((a + 2 * b + 4 * f).testBit 0).toNat = a ∧
        ((a + 2 * b + 4 * f).testBit 1).toNat = b ∧ ((a + 2 * b + 4 * f).testBit 2).toNat = f := by
      intro a b f ha hb hf
      interval_cases a <;> interval_cases b <;> interval_cases f <;> decide
    obtain ⟨f1, f2, f3⟩ := fin (ev 2) (ev 4) (ev 6) (by omega) (by omega) (by omega)
    simp only [f1, f2, f3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c'
    rcases c' with (c' | c') | c'
    · rw [c'.1] at f1; rw [c'.2] at f3; simp at f1 f3; omega
    · rw [c'.1] at f2; rw [c'.2] at f3; simp at f2 f3; omega
    · refine lt_of_le_of_lt (bound H _ c'.1) ?_
      rw [evs_congr (ev' := evl (ev 2) (ev 4) (ev 6))]
      · exact c'.2
      · intro g hg
        simp only [grps, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [evl] <;> omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at c
    refine lt_of_le_of_lt (bound H _ c.1.1) ?_
    have : ∀ C : Cert, C.ev = [] → C.evs ev = 0 := fun C hC => by simp [Cert.evs, hC, at']
    rw [this _ c.1.2, add_zero]; exact c.2

end SharedMate
