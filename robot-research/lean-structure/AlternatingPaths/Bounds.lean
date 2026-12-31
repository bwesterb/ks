import AlternatingPaths.Combi

/-! Section 5: from the ratios to the six lengths. -/

namespace AlternatingPaths

/-- How many of the six numbers are `z`. -/
def cnt (z a b c d e f : Fin 3) : ℕ :=
  (if a = z then 1 else 0) + ((if b = z then 1 else 0) + ((if c = z then 1 else 0) +
    ((if d = z then 1 else 0) + ((if e = z then 1 else 0) + (if f = z then 1 else 0)))))

/-- What is known about two successive direct pairs, written out. -/
def Two (a b c d e f : Fin 3) : Prop :=
    (a = 0 ∧ d = 0 → b = 2) ∧
    (a = 0 ∧ e = 0 → c = 2) ∧
    (b = 0 ∧ d = 0 → a = 2) ∧
    (b = 0 ∧ f = 0 → c = 2) ∧
    (c = 0 ∧ e = 0 → a = 2) ∧
    (c = 0 ∧ f = 0 → b = 2) ∧
    (a = 0 ∧ b = 0 → d = 2) ∧
    (a = 0 ∧ c = 0 → e = 2) ∧
    (d = 0 ∧ f = 0 → e = 2) ∧
    (e = 0 ∧ f = 0 → d = 2) ∧
    (b = 0 ∧ c = 0 → f = 2) ∧
    (d = 0 ∧ e = 0 → f = 2)
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
instance (a b c d e f : Fin 3) : Decidable (Two a b c d e f) := by unfold Two; infer_instance

/-- What is known about three successive direct pairs, written out. -/
def Three (a b c d e f : Fin 3) : Prop :=
    (a = 0 ∧ d = 0 ∧ f = 0 → c = 2) ∧
    (a = 0 ∧ e = 0 ∧ f = 0 → b = 2) ∧
    (b = 0 ∧ d = 0 ∧ e = 0 → c = 2) ∧
    (b = 0 ∧ f = 0 ∧ e = 0 → a = 2) ∧
    (c = 0 ∧ e = 0 ∧ d = 0 → b = 2) ∧
    (c = 0 ∧ f = 0 ∧ d = 0 → a = 2) ∧
    (a = 0 ∧ b = 0 ∧ f = 0 → e = 2) ∧
    (a = 0 ∧ c = 0 ∧ f = 0 → d = 2) ∧
    (d = 0 ∧ b = 0 ∧ c = 0 → e = 2) ∧
    (e = 0 ∧ c = 0 ∧ b = 0 → d = 2) ∧
    (b = 0 ∧ a = 0 ∧ e = 0 → f = 2) ∧
    (d = 0 ∧ a = 0 ∧ c = 0 → f = 2)
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
instance (a b c d e f : Fin 3) : Decidable (Three a b c d e f) := by unfold Three; infer_instance

/-- What is known about only one long pair, written out. -/
def Five (a b c d e f : Fin 3) : Prop :=
    ¬((b ≠ 2 ∧ c ≠ 2 ∧ d ≠ 2 ∧ e ≠ 2 ∧ f ≠ 2) ∧ (b = 0 ∨ c = 0) ∧ (d = 0 ∨ e = 0)) ∧
    ¬((a ≠ 2 ∧ c ≠ 2 ∧ d ≠ 2 ∧ f ≠ 2 ∧ e ≠ 2) ∧ (a = 0 ∨ c = 0) ∧ (d = 0 ∨ f = 0)) ∧
    ¬((a ≠ 2 ∧ b ≠ 2 ∧ e ≠ 2 ∧ f ≠ 2 ∧ d ≠ 2) ∧ (a = 0 ∨ b = 0) ∧ (e = 0 ∨ f = 0)) ∧
    ¬((a ≠ 2 ∧ e ≠ 2 ∧ b ≠ 2 ∧ f ≠ 2 ∧ c ≠ 2) ∧ (a = 0 ∨ e = 0) ∧ (b = 0 ∨ f = 0)) ∧
    ¬((a ≠ 2 ∧ d ≠ 2 ∧ c ≠ 2 ∧ f ≠ 2 ∧ b ≠ 2) ∧ (a = 0 ∨ d = 0) ∧ (c = 0 ∨ f = 0)) ∧
    ¬((b ≠ 2 ∧ d ≠ 2 ∧ c ≠ 2 ∧ e ≠ 2 ∧ a ≠ 2) ∧ (b = 0 ∨ d = 0) ∧ (c = 0 ∨ e = 0))
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
instance (a b c d e f : Fin 3) : Decidable (Five a b c d e f) := by unfold Five; infer_instance

/-- The counting at the end of section 5: 0 stands for direct, 2 for long.  All 3^6 tables, in the kernel. -/
theorem count_fin : ∀ a b c d e f : Fin 3, (a = 2 ∨ b = 2 ∨ c = 2 ∨ d = 2 ∨ e = 2 ∨ f = 2) ∧
    Two a b c d e f ∧ Three a b c d e f ∧ Five a b c d e f → cnt 0 a b c d e f ≤ cnt 2 a b c d e f := by
  decide +kernel

variable {ℓ : Fin 4 → Fin 4 → Fin 3 → ℝ} {L : Fin 4 → Fin 4 → ℕ∞}

theorem sum_pairs {M : Type*} [AddCommMonoid M] (f : Fin 4 × Fin 4 → M) :
    ∑ e ∈ pairs, f e = f (0, 1) + (f (0, 2) + (f (0, 3) + (f (1, 2) + (f (1, 3) + f (2, 3))))) := by
  unfold pairs
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

/-- Section 5, for any odd symmetric lengths: length one gives both inequalities (2), length three gives
one of them. -/
theorem bounds (H : Ratios ℓ) (symm : ∀ i j, L i j = L j i)
    (odd : ∀ i j, i ≠ j → L i j = ⊤ ∨ ∃ n : ℕ, L i j = ((2 * n + 1 : ℕ) : ℕ∞))
    (one : ∀ i j, i ≠ j → L i j = 1 → Direct ℓ i j) (three : ∀ i j, i ≠ j → L i j = 3 → Short ℓ i j) :
    LengthBounds L := by
  have tri : ∀ i j, i ≠ j → L i j = 1 ∨ L i j = 3 ∨ 5 ≤ L i j := by
    intro i j ij
    rcases odd i j ij with h | ⟨n, h⟩
    · right; right; rw [h]; exact le_top
    · rcases n with _ | _ | n
      · left; rw [h]; rfl
      · right; left; rw [h]; rfl
      · right; right; rw [h]; exact_mod_cast (by omega : 5 ≤ 2 * (n + 1 + 1) + 1)
  have n15 : ¬(5 : ℕ∞) ≤ 1 := by decide
  have n35 : ¬(5 : ℕ∞) ≤ 3 := by decide
  have sh1 : ∀ i j, i ≠ j → L i j = 1 → Short ℓ i j := by
    intro i j ij h
    obtain ⟨r, hr⟩ : ∃ r, r ≠ col i j := by generalize col i j = q; revert q; decide
    exact ⟨r, hr, one i j ij h r hr⟩
  have shl : ∀ i j, i ≠ j → ¬5 ≤ L i j → Short ℓ i j := by
    intro i j ij h
    rcases tri i j ij with e | e | e
    exacts [sh1 i j ij e, three i j ij e, absurd e h]
  have lon : ∀ i j, i ≠ j → ¬Short ℓ i j → 5 ≤ L i j := fun i j ij h => by_contra fun h' => h (shl i j ij h')
  have two' : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → L i j = 1 → L j k = 1 → 5 ≤ L i k :=
    fun i j k ij jk ik h1 h2 => lon i k ik (two_direct H ij ik jk (one i j ij h1) (one j k jk h2))
  have three' : ∀ i j k l, i ≠ j → j ≠ k → k ≠ l → i ≠ k → i ≠ l → j ≠ l → L i j = 1 → L j k = 1 → L k l = 1 →
      5 ≤ L i l := fun i j k l ij jk kl ik il jl h1 h2 h3 =>
    lon i l il (three_direct H ij ik il jk jl kl (one i j ij h1) (one j k jk h2) (one k l kl h3))
  have exl : ∃ i j, i ≠ j ∧ 5 ≤ L i j := by
    by_contra hno
    push Not at hno
    exact not_all_short H fun i j ij => shl i j ij.ne (not_le.2 (hno i j ij.ne))
  have five : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬5 ≤ L i k → ¬5 ≤ L i l → ¬5 ≤ L j k → ¬5 ≤ L j l → ¬5 ≤ L k l → (L i k = 1 ∨ L i l = 1) →
      (L j k = 1 ∨ L j l = 1) → False := fun i j k l ij ik il jk jl kl h1 h2 h3 h4 h5 h6 h7 =>
    one_long H ij ik il jk jl kl (shl _ _ ik h1) (shl _ _ il h2) (shl _ _ jk h3) (shl _ _ jl h4) (shl _ _ kl h5)
      (h6.imp (one _ _ ik) (one _ _ il)) (h7.imp (one _ _ jk) (one _ _ jl))
  have adj : ∀ {i j}, (directGraph L).Adj i j → L i j = 1 := by
    rintro i j ⟨_, h | h⟩
    exacts [h, by rw [symm]; exact h]
  have tree : ∀ i j, i ≠ j → (directGraph L).Reachable i j → L i j ≠ 1 → 5 ≤ L i j := by
    classical
    intro i j ij hr hn
    obtain ⟨⟨w, hw⟩⟩ : Nonempty ((directGraph L).Path i j) := hr.elim fun w => ⟨w.toPath⟩
    have hl := hw.length_lt
    rw [Fintype.card_fin] at hl
    have nd := hw.support_nodup
    match w, hl, nd with
    | .nil, _, _ => exact absurd rfl ij
    | .cons e .nil, _, _ => exact absurd (adj e) hn
    | .cons e (.cons f .nil), _, nd =>
      simp at nd
      exact two' _ _ _ (by tauto) (by tauto) (by tauto) (adj e) (adj f)
    | .cons e (.cons f (.cons g .nil)), _, nd =>
      simp at nd
      exact three' _ _ _ _ (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (adj e) (adj f) (adj g)
    | .cons e (.cons f (.cons g (.cons h w))), hl, _ =>
      simp at hl; omega
  have hcount : {e ∈ pairs | L e.1 e.2 = 1}.card ≤ {e ∈ pairs | 5 ≤ L e.1 e.2}.card := by
    classical
    let m : Fin 4 → Fin 4 → Fin 3 := fun i j => if L i j = 1 then 0 else if 5 ≤ L i j then 2 else 1
    have m0 : ∀ i j, m i j = 0 ↔ L i j = 1 := by
      intro i j; simp only [m]; split_ifs with h1 h2 <;> simp [h1]
    have m2 : ∀ i j, m i j = 2 ↔ 5 ≤ L i j := by
      intro i j; simp only [m]; split_ifs with h1 h2
      · simp [h1, n15]
      · simp [h2]
      · simp [h2]
    have key := count_fin (m 0 1) (m 0 2) (m 0 3) (m 1 2) (m 1 3) (m 2 3)
    have ms : ∀ i j, m i j = m j i := fun i j => by simp only [m, symm i j]
    have k1 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → m i j = 0 ∧ m j k = 0 → m i k = 2 := by
      intro i j k ij jk ik; rw [m0, m0, m2]; exact fun h => two' i j k ij jk ik h.1 h.2
    have k2 : ∀ i j k l, i ≠ j → j ≠ k → k ≠ l → i ≠ k → i ≠ l → j ≠ l →
        m i j = 0 ∧ m j k = 0 ∧ m k l = 0 → m i l = 2 := by
      intro i j k l ij jk kl ik il jl; rw [m0, m0, m0, m2]
      exact fun h => three' i j k l ij jk kl ik il jl h.1 h.2.1 h.2.2
    have k3 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        ¬((m i k ≠ 2 ∧ m i l ≠ 2 ∧ m j k ≠ 2 ∧ m j l ≠ 2 ∧ m k l ≠ 2) ∧ (m i k = 0 ∨ m i l = 0) ∧
          (m j k = 0 ∨ m j l = 0)) := by
      intro i j k l ij ik il jk jl kl
      simp only [ne_eq, m0, m2]
      exact fun h => five i j k l ij ik il jk jl kl h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2 h.2.1 h.2.2
    have k0 : m 0 1 = 2 ∨ m 0 2 = 2 ∨ m 0 3 = 2 ∨ m 1 2 = 2 ∨ m 1 3 = 2 ∨ m 2 3 = 2 := by
      obtain ⟨i, j, ij, h⟩ := exl
      rw [← m2] at h
      rw [ms] at h
      have h' := h; rw [ms] at h'
      clear key k1 k2 k3
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | (simp at h h'; tauto)
    have key := key ⟨k0, ?_, ?_, ?_⟩
    rotate_left
    all_goals
      have s1 := ms 1 0; have s2 := ms 2 0; have s3 := ms 3 0
      have s4 := ms 2 1; have s5 := ms 3 1; have s6 := ms 3 2
    · refine ⟨(by simpa only [s1, s2, s3, s4, s5, s6] using k1 0 1 2 (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k1 0 1 3 (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k1 0 2 1 (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k1 0 2 3 (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k1 0 3 1 (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k1 0 3 2 (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k1 1 0 2 (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k1 1 0 3 (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k1 1 2 3 (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k1 1 3 2 (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k1 2 0 3 (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k1 2 1 3 (by decide) (by decide) (by decide))⟩
    · refine ⟨(by simpa only [s1, s2, s3, s4, s5, s6] using k2 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k2 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k2 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k2 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k2 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k2 0 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k2 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k2 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k2 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k2 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k2 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k2 2 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩
    · refine ⟨(by simpa only [s1, s2, s3, s4, s5, s6] using k3 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k3 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k3 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k3 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k3 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        (by simpa only [s1, s2, s3, s4, s5, s6] using k3 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩
    rw [Finset.card_filter, Finset.card_filter, sum_pairs, sum_pairs]
    simpa only [cnt, m0, m2] using key
  refine ⟨symm, odd, exl, ?_, tree, ?_, hcount, ?_⟩
  · intro i w hw
    have hl : w.length ≤ 4 := by
      have := hw.support_nodup.length_le_card
      simpa using this
    have nd := hw.support_nodup
    match w, hw, hl, nd with
    | .nil, hw, _, _ => exact hw.ne_nil rfl
    | .cons e .nil, _, _, _ => exact e.ne rfl
    | .cons e (.cons f .nil), hw, _, _ => have := hw.three_le_length; simp at this
    | .cons e (.cons f (.cons g .nil)), _, _, nd =>
      simp at nd
      have := two' _ _ _ (e.ne) f.ne g.ne.symm (adj e) (adj f)
      rw [adj g.symm] at this; exact n15 this
    | .cons e (.cons f (.cons g (.cons h .nil))), _, _, nd =>
      simp at nd
      have := three' _ _ _ _ e.ne f.ne g.ne (by tauto) h.ne.symm (by tauto) (adj e) (adj f) (adj g)
      rw [adj h.symm] at this; exact n15 this
    | .cons e (.cons f (.cons g (.cons h (.cons h' w)))), _, hl, _ => simp at hl; omega
  · intro i j ij h5 only
    by_contra hno
    push Not at hno
    obtain ⟨⟨k, ki, hk⟩, k', kj', hk'⟩ := hno
    have kj : k ≠ j := by rintro rfl; rw [hk] at h5; exact n15 h5
    have ki' : k' ≠ i := by rintro rfl; rw [symm, hk'] at h5; exact n15 h5
    obtain ⟨l, il, jl, kl⟩ : ∃ l, i ≠ l ∧ j ≠ l ∧ k ≠ l := (by decide : ∀ i j k : Fin 4, ∃ l, i ≠ l ∧ j ≠ l ∧ k ≠ l) i j k
    have hl : k' = k ∨ k' = l := by
      clear hk hk' h5 only
      have : ∀ i j k k' l : Fin 4, i ≠ j → k ≠ i → k ≠ j → k' ≠ i → k' ≠ j → i ≠ l → j ≠ l → k ≠ l →
          k' = k ∨ k' = l := by
        intro i j k k' l; fin_cases i <;> fin_cases j <;> revert k k' l <;> decide
      exact this i j k k' l ij ki kj ki' kj' il jl kl
    have nl : ∀ s t, s ≠ t → s(s, t) ≠ s(i, j) → ¬5 ≤ L s t := fun s t st h h' => h (only s t st h')
    refine five i j k l ij ki.symm il kj.symm jl kl (nl _ _ ki.symm ?_) (nl _ _ il ?_) (nl _ _ kj.symm ?_)
      (nl _ _ jl ?_) (nl _ _ kl ?_) (Or.inl hk) (by rcases hl with rfl | rfl; exacts [Or.inl hk', Or.inr hk'])
    all_goals
      simp only [ne_eq, Sym2.eq_iff]
      have := ki.symm; have := kj.symm; have := il.symm; have := jl.symm
      tauto
  · classical
    have low : ∀ i j, i ≠ j → ∃ g : ℕ, (g : ℕ∞) ≤ L i j ∧
        g + 2 * (if L i j = 1 then 1 else 0) = 3 + 2 * (if 5 ≤ L i j then 1 else 0) := by
      intro i j ij
      rcases tri i j ij with h | h | h
      · exact ⟨1, by rw [h]; rfl, by simp [h, n15]⟩
      · exact ⟨3, by rw [h]; rfl, by simp [h, n35]⟩
      · exact ⟨5, h, by simp [h, show L i j ≠ 1 from fun e => n15 (e ▸ h)]⟩
    rw [Finset.card_filter, Finset.card_filter, sum_pairs, sum_pairs] at hcount
    obtain ⟨g1, a1, b1⟩ := low 0 1 (by decide)
    obtain ⟨g2, a2, b2⟩ := low 0 2 (by decide)
    obtain ⟨g3, a3, b3⟩ := low 0 3 (by decide)
    obtain ⟨g4, a4, b4⟩ := low 1 2 (by decide)
    obtain ⟨g5, a5, b5⟩ := low 1 3 (by decide)
    obtain ⟨g6, a6, b6⟩ := low 2 3 (by decide)
    have hg : 18 ≤ g1 + (g2 + (g3 + (g4 + (g5 + g6)))) := by dsimp only at hcount; omega
    rw [sum_pairs]
    calc (18 : ℕ∞) ≤ ((g1 + (g2 + (g3 + (g4 + (g5 + g6)))) : ℕ) : ℕ∞) := by exact_mod_cast hg
      _ ≤ _ := by
        push_cast
        exact add_le_add a1 (add_le_add a2 (add_le_add a3 (add_le_add a4 (add_le_add a5 a6))))

end AlternatingPaths
