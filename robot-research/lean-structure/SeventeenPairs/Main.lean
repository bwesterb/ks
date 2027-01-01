import SeventeenPairs.Walk

/-! # One full base needs seventeen pair contexts (091t, sections 1 to 4; 056aq) -/

open Real
open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles StarsAndBases
open HorizontalCentres

namespace SeventeenPairs

/-- **The cyclic order of three directions with pairwise obtuse angles**: up to exchanging the last two, each is `π + β` further than the one before, up to full turns. -/
theorem cyclic {a b c : ℝ} (ab : cos (b - a) < 0) (ac : cos (c - a) < 0) (bc : cos (c - b) < 0) :
    (∃ x y z : ℝ, (0 < x ∧ x < π / 2) ∧ (0 < y ∧ y < π / 2) ∧ (0 < z ∧ z < π / 2) ∧ x + y + z = π ∧ (∃ m : ℤ, b = a + π + x - m * (2 * π)) ∧ (∃ m : ℤ, c = b + π + y - m * (2 * π)) ∧ ∃ m : ℤ, a = c + π + z - m * (2 * π)) ∨
    (∃ x y z : ℝ, (0 < x ∧ x < π / 2) ∧ (0 < y ∧ y < π / 2) ∧ (0 < z ∧ z < π / 2) ∧ x + y + z = π ∧ (∃ m : ℤ, c = a + π + x - m * (2 * π)) ∧ (∃ m : ℤ, b = c + π + y - m * (2 * π)) ∧ ∃ m : ℤ, a = b + π + z - m * (2 * π)) := by
  have pp := pi_pos
  have red : ∀ {x : ℝ}, cos x < 0 → ∃ (p : ℤ) (y : ℝ), x = (2 * p + 1) * π + y ∧ -(π / 2) < y ∧ y < π / 2 := by
    intro x h
    obtain ⟨p, ⟨m, rfl⟩, h1, h2⟩ := near_odd h
    have c0 : 0 < cos (((2 * m + 1 : ℤ) : ℝ) * π - x) := by rw [h2]; linarith
    have ne : |((2 * m + 1 : ℤ) : ℝ) * π - x| ≠ π / 2 := fun e => by rw [← cos_abs, e, cos_pi_div_two] at c0; exact lt_irrefl _ c0
    have h3 := abs_lt.1 (lt_of_le_of_ne h1 ne)
    push_cast at h3
    exact ⟨m, x - (2 * m + 1) * π, by ring, by linarith, by linarith⟩
  obtain ⟨p, x, e1, x1, x2⟩ := red ab
  obtain ⟨r, w, e2, w1, w2⟩ := red ac
  have dc : cos (w - x) < 0 := by
    have : c - b = w - x + ((r - p : ℤ) : ℝ) * (2 * π) := by push_cast; linear_combination e2 - e1
    rwa [this, cos_add_int_mul_two_pi] at bc
  have far : π / 2 < |w - x| := by
    by_contra k
    have := cos_nonneg_of_mem_Icc (x := w - x) ⟨(abs_le.1 (not_lt.1 k)).1, (abs_le.1 (not_lt.1 k)).2⟩
    linarith
  rcases lt_abs.1 far with h | h
  · right
    refine ⟨w, π - w + x, -x, ⟨by linarith, w2⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by ring, ⟨-r, by push_cast; linear_combination e2⟩, ⟨r - p + 1, by push_cast; linear_combination e1 - e2⟩, ⟨p + 1, by push_cast; linear_combination -e1⟩⟩
  · left
    refine ⟨x, π - x + w, -w, ⟨by linarith, x2⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by ring, ⟨-p, by push_cast; linear_combination e1⟩, ⟨p - r + 1, by push_cast; linear_combination e2 - e1⟩, ⟨r + 1, by push_cast; linear_combination -e2⟩⟩

variable {X : E} {J : Type} {L : J → Bool → E}

/-- **Three conflicts need seventeen contexts.**  A base `G` with no slot at a right angle to `X` and none through `X`; each slot forces a ray at a right angle to itself. -/
theorem conflicts [Fintype J] (C : Contexts X L) (nX : ‖X‖ = 1) {W : J → E} (nW : ∀ j, ‖W j‖ = 1) (XW : ∀ j, ⟪X, W j⟫_ℝ = 0) (P : ∀ j b, L j b = ⟪X, L j b⟫_ℝ • X + ⟪W j, L j b⟫_ℝ • W j)
    {G : Fin 3 → E} (hG : Orthonormal ℝ G) (act : ∀ i, ⟪X, G i⟫_ℝ ≠ 0) (bad : ∀ i, ∃ y, Forced L {G i} y ∧ ⟪y, G i⟫_ℝ = 0) : 17 ≤ Fintype.card J := by
  have XX := inner_self_one nX
  -- a frame of the horizontal plane
  obtain ⟨b, b0, hb⟩ := exists_perp X
  have F := frame_cr nX (norm_nz b0) (perp_nz hb)
  generalize nz b = E₁ at F
  generalize cr X E₁ = E₂ at F
  have FG : IsFrame (G 0) (G 1) (G 2) := ⟨hG.1 0, hG.1 1, hG.1 2, hG.2 (by decide), hG.2 (by decide), hG.2 (by decide)⟩
  -- polar coordinates of the roots
  have pol : ∀ i, ∃ R α : ℝ, 0 < R ∧ G i = ⟪X, G i⟫_ℝ • (X + R • dir E₁ E₂ α) := by
    intro i
    have r := F.repr (G i)
    obtain ⟨x, hx⟩ : ∃ x, x = ⟪G i, E₁⟫_ℝ / ⟪X, G i⟫_ℝ := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = ⟪G i, E₂⟫_ℝ / ⟪X, G i⟫_ℝ := ⟨_, rfl⟩
    have e : G i = ⟪X, G i⟫_ℝ • (X + (x • E₁ + y • E₂)) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, hx, hy, mul_div_cancel₀ _ (act i), mul_div_cancel₀ _ (act i), ← add_assoc, real_inner_comm (G i) X]; exact r
    have z0 : (⟨x, y⟩ : ℂ) ≠ 0 := fun z => by
      have z1 := congrArg Complex.re z; have z2 := congrArg Complex.im z
      simp only [Complex.zero_re, Complex.zero_im] at z1 z2
      rw [z1, z2, zero_smul, zero_smul, add_zero, add_zero] at e
      have o : ⟪G i, G (i + 1)⟫_ℝ = 0 := hG.2 ((by decide : ∀ i : Fin 3, i ≠ i + 1) i)
      rw [e, real_inner_smul_left] at o
      exact (mul_ne_zero (act i) (act _)) o
    refine ⟨‖(⟨x, y⟩ : ℂ)‖, Complex.arg ⟨x, y⟩, norm_pos_iff.2 z0, ?_⟩
    have c := Complex.norm_mul_cos_arg (⟨x, y⟩ : ℂ)
    have s := Complex.norm_mul_sin_arg (⟨x, y⟩ : ℂ)
    unfold dir
    rw [smul_add ‖(⟨x, y⟩ : ℂ)‖, smul_smul ‖(⟨x, y⟩ : ℂ)‖, smul_smul ‖(⟨x, y⟩ : ℂ)‖, c, s]; exact e
  choose R α R0 hpol using pol
  have obt : ∀ i k, i ≠ k → cos (α k - α i) * (R i * R k) = -1 := by
    intro i k ik
    have o : ⟪G i, G k⟫_ℝ = 0 := hG.2 ik
    rw [hpol i, hpol k, real_inner_smul_left, real_inner_smul_right, ray_inner F] at o
    have o := (mul_eq_zero.1 ((mul_eq_zero.1 o).resolve_left (act i))).resolve_left (act k)
    rw [← cos_neg, neg_sub]; linarith
  have neg : ∀ i k, i ≠ k → cos (α k - α i) < 0 := fun i k ik => by
    have := obt i k ik; have := mul_pos (R0 i) (R0 k); by_contra c; have := mul_nonneg (not_lt.1 c) this.le; linarith
  have ht : ∀ i, 1 / (1 + R i ^ 2) = ⟪X, G i⟫_ℝ ^ 2 := by
    intro i
    have n := inner_self_one (hG.1 i)
    rw [hpol i, real_inner_smul_left, real_inner_smul_right, ray_inner F, sub_self, cos_zero] at n
    rw [div_eq_iff (by positivity)]; linarith
  have hs : ⟪X, G 0⟫_ℝ ^ 2 + ⟪X, G 1⟫_ℝ ^ 2 + ⟪X, G 2⟫_ℝ ^ 2 = 1 := by
    have h := congrArg (fun v => ⟪X, v⟫_ℝ) (FG.repr X)
    simp only [inner_add_right, real_inner_smul_right, XX] at h; linarith
  have tr : ∀ i, ∃ N t ρ, Track (R i) N t ρ fun τ r => ∃ j, Leaf X E₁ E₂ L j (α i + τ) r := fun i => by
    obtain ⟨y, h, o⟩ := bad i
    exact track_of F C nW XW P (act i) (R0 i) (hpol i) h o
  choose N t ρ hT using tr
  -- in cyclic order
  have fin : ∀ σ : Equiv.Perm (Fin 3), (∃ x y z : ℝ, (0 < x ∧ x < π / 2) ∧ (0 < y ∧ y < π / 2) ∧ (0 < z ∧ z < π / 2) ∧ x + y + z = π ∧ (∃ m : ℤ, α (σ 1) = α (σ 0) + π + x - m * (2 * π)) ∧
      (∃ m : ℤ, α (σ 2) = α (σ 1) + π + y - m * (2 * π)) ∧ ∃ m : ℤ, α (σ 0) = α (σ 2) + π + z - m * (2 * π)) → 17 ≤ Fintype.card J := by
    rintro σ ⟨x, y, z, x0, y0, z0, s, n0, n1, n2⟩
    have sumσ : 1 / (1 + R (σ 0) ^ 2) + 1 / (1 + R (σ 1) ^ 2) + 1 / (1 + R (σ 2) ^ 2) = 1 := by
      have := Equiv.sum_comp σ fun i => 1 / (1 + R i ^ 2)
      rw [Fin.sum_univ_three, Fin.sum_univ_three, ht 0, ht 1, ht 2, hs] at this; exact this
    have nx : ∀ i : Fin 3, ∃ m : ℤ, α (σ (i + 1)) = α (σ i) + π + ![x, y, z] i - m * (2 * π) := by
      intro i; fin_cases i; exacts [n0, n1, n2]
    have T : Three (Leaf X E₁ E₂ L) (α ∘ σ) ![x, y, z] (R ∘ σ) (N ∘ σ) (fun i => t (σ i)) fun i => ρ (σ i) := by
      refine ⟨leaf_rel F C nW XW P, fun i => R0 _, fun i => ?_, fun i => ?_, fun i => ?_, nx, fun i => ?_, fun i => ?_, fun i => hT _⟩
      · fin_cases i; exacts [x0.1, y0.1, z0.1]
      · fin_cases i; exacts [x0.2, y0.2, z0.2]
      · fin_cases i
        · exact s
        · change y + z + x = π; linarith
        · change z + x + y = π; linarith
      · obtain ⟨m, hm⟩ := nx i
        have o := obt (σ i) (σ (i + 1)) (fun h => (by decide : ∀ i : Fin 3, i ≠ i + 1) i (σ.injective h))
        rw [show α (σ (i + 1)) - α (σ i) = ![x, y, z] i + π - m * (2 * π) by rw [hm]; ring, cos_sub_int_mul_two_pi, cos_add_pi] at o
        simp only [Function.comp]; linarith
      · simp only [Function.comp]
        fin_cases i
        · exact sumσ
        · change 1 / (1 + R (σ 1) ^ 2) + 1 / (1 + R (σ 2) ^ 2) + 1 / (1 + R (σ 0) ^ 2) = 1; linarith
        · change 1 / (1 + R (σ 2) ^ 2) + 1 / (1 + R (σ 0) ^ 2) + 1 / (1 + R (σ 1) ^ 2) = 1; linarith
    have jx : ∀ i k, ∃ j : J, k ∈ recs (t (σ i)) (N (σ i)) → Leaf X E₁ E₂ L j (α (σ i) + t (σ i) k) (ρ (σ i) k) := by
      have any : Nonempty J := by
        have h := ((T.track 0).height (T.R0 0)).1
        obtain ⟨k, hk⟩ := Finset.card_pos.1 h
        obtain ⟨⟨k0, k1⟩, -⟩ := mem_rec.1 hk
        obtain ⟨j, -⟩ := (T.track 0).leaf k k0 k1
        exact ⟨j⟩
      intro i k
      by_cases hk : k ∈ recs (t (σ i)) (N (σ i))
      · obtain ⟨⟨k0, k1⟩, -⟩ := mem_rec.1 hk
        obtain ⟨j, hj⟩ := (T.track i).leaf k k0 k1
        exact ⟨j, fun _ => hj⟩
      · exact any.elim fun j => ⟨j, fun h => absurd h hk⟩
    choose jj hj using jx
    exact T.seventeen (jj := jj) fun i k hk => hj i k hk
  rcases cyclic (neg 0 1 (by decide)) (neg 0 2 (by decide)) (neg 1 2 (by decide)) with h | h
  · exact fin 1 h
  · exact fin (Equiv.swap 1 2) (by
      have e0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
      have e1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
      have e2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
      rw [e0, e1, e2]; exact h)

/-- **Seventeen pair contexts** (theorem of 091t, first bound; 056aq).  Every base of the list except `k₀` contains `X` or has a slot at a right angle to `X`.  If `X` cannot be selected,
at least seventeen bases other than `k₀` do not contain `X`. -/
theorem seventeen_pairs (nX : ‖X‖ = 1) {ι : Type} {F : ι → Fin 3 → E} (hF : ∀ k, Orthonormal ℝ (F k)) (k₀ : ι) (h : ∀ k, k ≠ k₀ → Contains (F k) X ∨ ∃ i, ⟪X, F k i⟫_ℝ = 0)
    (no : ¬Selectable X F) : 17 ≤ {k : ι | k ≠ k₀ ∧ ¬Contains (F k) X}.encard := by
  classical
  -- select with the help of contexts `K` and prescribed rays `Q`
  have sel : ∀ K : Set ι, (∀ k ∈ K, ¬Contains (F k) X ∧ ∃ i, ⟪X, F k i⟫_ℝ = 0) →
      ∃ (L : K → Bool → E) (W : K → E), Contexts X L ∧ (∀ k, ‖W k‖ = 1) ∧ (∀ k, ⟪X, W k⟫_ℝ = 0) ∧ (∀ k b, L k b = ⟪X, L k b⟫_ℝ • X + ⟪W k, L k b⟫_ℝ • W k) ∧
        ∀ Q : Set E, X ∈ Q → (∀ k, k ∉ K → ∃ i, ∃ r ∈ Q, F k i = r ∨ F k i = -r) → ¬∀ q ∈ Q, ∀ q' ∈ Q, ∀ y, Forced L {q} y → ⟪y, q'⟫_ℝ ≠ 0 := by
    intro K hK
    choose i o using fun k : K => (hK k.1 k.2).2
    obtain ⟨l, l1, C⟩ := contexts_of nX (F := fun k : K => F k.1) (fun k => hF k.1) (fun k => (hK k.1 k.2).1) i o
    have FH := fun k : K => frame_cr nX ((hF k.1).1 (i k)) (o k)
    refine ⟨_, fun k => cr X (F k.1 (i k)), C, fun k => (FH k).2.2.1, fun k => (FH k).2.2.2.2.1, fun k b => ?_, fun Q XQ hQ all => no ?_⟩
    · have z : ⟪F k.1 (i k), F k.1 (l k b)⟫_ℝ = 0 := (hF k.1).2 (l1 k b)
      have r := (FH k).repr (F k.1 (l k b))
      rw [sy z, zero_smul, add_zero, real_inner_comm X, real_inner_comm (cr X (F k.1 (i k)))] at r
      exact r
    · obtain ⟨s, s1, s2⟩ := extend_of C nX all
      have R : ∀ a ∈ (Q ∪ Set.range fun k : K => F k.1 (l k (s k)) : Set E), ∀ b ∈ (Q ∪ Set.range fun k : K => F k.1 (l k (s k)) : Set E), ⟪a, b⟫_ℝ ≠ 0 := by
        rintro a (ha | ⟨k, rfl⟩) b (hb | ⟨k', rfl⟩)
        · exact all a ha b hb a (Forced.base rfl)
        · exact s1 a ha k'
        · rw [real_inner_comm]; exact s1 b hb k
        · exact s2 k k'
      have pick : ∀ k, ∃ i, ∃ r ∈ (Q ∪ Set.range fun k : K => F k.1 (l k (s k)) : Set E), F k i = r ∨ F k i = -r := by
        intro k
        by_cases hk : k ∈ K
        · exact ⟨l ⟨k, hk⟩ (s ⟨k, hk⟩), _, Or.inr ⟨⟨k, hk⟩, rfl⟩, Or.inl rfl⟩
        · obtain ⟨i, r, hr, e⟩ := hQ k hk; exact ⟨i, r, Or.inl hr, e⟩
      choose c r hr e using pick
      have nz2 : ∀ {a b a' b' : E}, ⟪a, b⟫_ℝ ≠ 0 → (a' = a ∨ a' = -a) → (b' = b ∨ b' = -b) → ⟪a', b'⟫_ℝ ≠ 0 := by
        rintro a b a' b' h (rfl | rfl) (rfl | rfl)
        · exact h
        · rw [inner_neg_right]; exact neg_ne_zero.2 h
        · rw [inner_neg_left]; exact neg_ne_zero.2 h
        · rw [inner_neg_neg]; exact h
      exact ⟨c, fun k => nz2 (R X (Or.inl XQ) _ (hr k)) (Or.inl rfl) (e k), fun k l => nz2 (R _ (hr k) _ (hr l)) (e k) (e l)⟩
  have XX : ⟪X, X⟫_ℝ ≠ 0 := by rw [inner_self_one nX]; exact one_ne_zero
  have onlyX : ∀ {K : Set ι} {L : K → Bool → E}, Contexts X L → ∀ y, Forced L {X} y → y = X := by
    intro K L C y h
    induction h with
    | base hq => exact hq
    | step _ o ih => rw [ih] at o; exact absurd o (C.active _ _)
  by_cases full : Contains (F k₀) X ∨ ∃ i, ⟪X, F k₀ i⟫_ℝ = 0
  · -- no full base at all
    exfalso
    have h' : ∀ k, Contains (F k) X ∨ ∃ i, ⟪X, F k i⟫_ℝ = 0 := fun k => by
      by_cases e : k = k₀
      · rw [e]; exact full
      · exact h k e
    obtain ⟨L, W, C, -, -, -, bad⟩ := sel {k | ¬Contains (F k) X} (fun k hk => ⟨hk, (h' k).resolve_left hk⟩)
    refine bad {X} rfl (fun k hk => by obtain ⟨i, hi⟩ := not_not.1 hk; exact ⟨i, X, rfl, hi⟩) ?_
    rintro q rfl q' rfl y hy
    rw [onlyX C y hy]; exact XX
  · push Not at full
    obtain ⟨nc, act⟩ := full
    by_contra small
    have small := not_le.1 small
    have fin : {k : ι | k ≠ k₀ ∧ ¬Contains (F k) X}.Finite := Set.finite_of_encard_le_coe (k := 17) small.le
    have := fin.fintype
    obtain ⟨L, W, C, nW, XW, P, bad⟩ := sel {k : ι | k ≠ k₀ ∧ ¬Contains (F k) X} fun k hk => ⟨hk.2, (h k hk.1).resolve_left hk.2⟩
    have := conflicts C nX nW XW P (hF k₀) act fun i => by
      by_contra none
      push Not at none
      refine bad {X, F k₀ i} (Or.inl rfl) (fun k hk => ?_) ?_
      · by_cases e : k = k₀
        · rw [e]; exact ⟨i, _, Or.inr rfl, Or.inl rfl⟩
        · obtain ⟨i', hi'⟩ : Contains (F k) X := by by_contra c; exact hk ⟨e, c⟩
          exact ⟨i', X, Or.inl rfl, hi'⟩
      · rintro q (rfl | rfl) q' (rfl | rfl) y hy
        · rw [onlyX C y hy]; exact XX
        · rw [onlyX C y hy]; exact act i
        · intro o
          cases hy with
          | base hq => rw [show y = F k₀ i from hq] at o; exact act i (sy o)
          | step _ _ => exact C.active _ _ (sy o)
        · exact none y hy
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at small
    have small : Fintype.card {k : ι | k ≠ k₀ ∧ ¬Contains (F k) X} < 17 := by exact_mod_cast small
    exact absurd this (not_le.2 small)

end SeventeenPairs
