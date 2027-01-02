import RankFourTable.Main

/-!
# Representatives of the rays at turn rank four

`Rep x a L y`: what is known of a critical system with rational squared cosines and turn rank four, in terms of rational vectors `y v` of squared lengths `1, a, 2, 6, 3`.
-/

open scoped InnerProductSpace
open TriangleRules BowTies FiveClasses FiveLabels PrimeClearing TwoForests DyadicAngles RankFourTable

namespace ConnectedUnits

/-- **Rational representatives** `y` of the rays with the labels `L`, and the rules for right angles and turns. -/
structure Rep {V : Type} (x : V → E) (a : ℕ) (L : V → Lab) (y : V → Fin 3 → ℚ) : Prop where
  crit : RayCritical x
  sqa : Squarefree a
  a5 : a % 24 = 5
  hasLabel : ∀ v, HasLabel x v (val a (L v))
  len : ∀ v, dq (y v) (y v) = (val a (L v) : ℕ)
  orth : ∀ v w, dq (y v) (y w) = 0 ↔ ⟪x v, x w⟫_ℝ = 0
  cos : ∀ v w, sqCos (x v) (x w) = ((TwoPrimePentagons.co (y v) (y w) : ℚ) : ℝ)
  /-- the representatives are integral at 2 -/
  two : ∀ v, AtV 2 (y v)
  /-- the labels at the two rays of a right angle -/
  types : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → (L u = .A → L v = .A ∨ L v = .B ∨ L v = .C) ∧ (L u = .D → L v = .B ∨ L v = .C ∨ L v = .W) ∧ (L u = .W → L v = .C ∨ L v = .D) ∧
      (L u = .B → L v ≠ .C) ∧ (L u = .C → L v ≠ .B)
  /-- no base `A A C` -/
  aac : ∀ u v w, ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → L u = .A → L v = .A → L w ≠ .C
  /-- no base `W C C` -/
  wcc : ∀ u v w, ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → L u = .W → L v = .C → L w ≠ .C
  /-- **one denominator at a label is enough** (rank one) -/
  spread : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ Q : ValuationSubring ℝ, Over p Q → ∀ v y w, TurnAt x v y w → L v ≠ .W → sqCos (x y) (x w) ∉ Q →
      ∀ v' y' w', TurnAt x v' y' w' → L v' = L v → sqCos (x y') (x w') ∈ Q → L v' = .A ∧ sqCos (x y') (x w') = 1 / 2
  /-- the turns at `W` are multiples of 30 degrees -/
  atW : ∀ v y w, TurnAt x v y w → L v = .W → (L y = L w → sqCos (x y) (x w) = 1 / 4) ∧ (L y ≠ L w → sqCos (x y) (x w) = 3 / 4)
  /-- every prime factor of `a` occurs in a denominator at `A` -/
  exA : ∀ q : ℕ, q.Prime → q ∣ a → ∀ Q : ValuationSubring ℝ, Over q Q → ∃ v y w, TurnAt x v y w ∧ L v = .A ∧ sqCos (x y) (x w) ∉ Q
  /-- a right angle `B D` in no base -/
  bd : ∃ b d, ⟪x b, x d⟫_ℝ = 0 ∧ L b = .B ∧ L d = .D
  /-- bases at `B`, `D`, `W` rays -/
  baseB : ∀ b, L b = .B → ∃ u, L u = .A ∧ ⟪x b, x u⟫_ℝ = 0
  baseD : ∀ d, L d = .D → ∃ u c, L u = .W ∧ L c = .C ∧ ⟪x d, x u⟫_ℝ = 0 ∧ ⟪x d, x c⟫_ℝ = 0 ∧ ⟪x u, x c⟫_ℝ = 0
  baseW : ∀ w, L w = .W → ∃ c d, L c = .C ∧ L d = .D ∧ ⟪x w, x c⟫_ℝ = 0 ∧ ⟪x w, x d⟫_ℝ = 0 ∧ ⟪x c, x d⟫_ℝ = 0

/-- **Turn rank four gives representatives.** -/
theorem exists_rep {V : Type} {x : V → E} (hx : RayCritical x) (hr : RationalSquaredCosines x) (h4 : turnRank x = 4) : ∃ a L y, Rep x a L y := by
  obtain ⟨a, tc, sqa, a5, pr, rat3, rank, hp⟩ := four_angles hx hr h4
  obtain ⟨z, hz⟩ := exists_wholeCoordinates hx.1 hr
  obtain ⟨k, M⟩ := hz.model
  have hn := (tightR hx hz).nocol
  have l := label_of hx hz hp
  have F := FiveLabels.five hx hz hp
  have ex := (par8 z hz.1).exWCD hn 0
  have bd := bd_index hx hz hp 0
  have abb := F.exABB (tightR hx hz)
  have joined := (connected hx hr hp).2.1
  have hi := fun v s => hasLabel_iff hx hz v s
  have tab := fun v s (h : HasLabel x v s) => (FiveLabels.table hx hz hp h).2.2
  have Dind : ∀ v w, B 1 1 (rv (z v)) (rv (z w)) = 0 → (par8 z hz.1).D v → (par8 z hz.1).D w → False :=
    (par8 z hz.1).D_indep (tightR hx hz) fun v w h h' => (F.hD v h).trans (F.hD w h').symm
  generalize par8 z hz.1 = P at l F ex abb tab Dind
  have O := orth_iff hz
  have a0 : 0 < a := Nat.pos_of_ne_zero sqa.ne_zero
  -- the names
  have nm : ∀ v, ∃ n : Lab, HasLabel x v (val a n) ∧ ((n = .A ↔ P.A v) ∧ (n = .B ↔ P.B v) ∧ (n = .C ↔ P.C v) ∧ (n = .D ↔ P.D v) ∧ (n = .W ↔ P.W v)) := fun v => by
    have q := P.parts v
    have lv := l v
    parts
    have t := P.range v
    rcases q with c | c | c | c | c
    · exact ⟨.A, lv.1 c, by simp [c.1, c.2]⟩
    · exact ⟨.B, lv.2.1 c, by simp [c.1, c.2]⟩
    · exact ⟨.C, lv.2.2.1 c, by simp [c.1, c.2]⟩
    · exact ⟨.D, lv.2.2.2.1 c, by simp [c.1, c.2]⟩
    · exact ⟨.W, lv.2.2.2.2 c, by simp [c]⟩
  choose L hL iA iB iC iD iW using nm
  have sq : ∀ n, Squarefree (val a n) := fun n => by
    cases n
    exacts [squarefree_one, sqa, Nat.prime_two.prime.squarefree, (Nat.squarefree_iff_prime_squarefree.2 (by
      intro p pp d; have := Nat.le_of_dvd (by norm_num) d; have p2 := pp.two_le; have : p = 2 := by nlinarith
      subst this; norm_num at d : ∀ p, p.Prime → ¬p * p ∣ 6)), Nat.prime_three.prime.squarefree]
  have v0 : ∀ n, (val a n : ℚ) ≠ 0 := fun n => by exact_mod_cast (sq n).ne_zero
  have lc : ∀ v, lab 1 1 (rv (z v)) = cls (val a (L v)) := fun v => ((hi _ _).1 (hL v)).2.symm
  -- representatives
  have rep : ∀ v, ∃ r : ℚ, r ≠ 0 ∧ B 1 1 (r • rv (z v)) (r • rv (z v)) = (val a (L v) : ℚ) := fun v => rescale (rv_ne (hz.1 v)) (v0 _) (lc v).symm
  choose r r0 rl using rep
  have Bd : ∀ u w : Fin 3 → ℚ, B 1 1 u w = dq u w := fun u w => by unfold B dq; ring
  have len : ∀ v, dq (r v • rv (z v)) (r v • rv (z v)) = ((val a (L v) : ℕ) : ℤ) := fun v => by rw [← Bd, rl]; norm_cast
  have orth : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → dq (r v • rv (z v)) (r w • rv (z w)) = 0 := fun v w h => by rw [← Bd, B_smul, B_smul', (O v w).2 h]; ring
  have cosq : ∀ v w, sqCos (x v) (x w) = ((TwoPrimePentagons.co (r v • rv (z v)) (r w • rv (z w)) : ℚ) : ℝ) := fun v w => by
    change CosineField.cosSq (x v) (x w) = _
    rw [M.cosSq_eq]; congr 1
    unfold TwoPrimePentagons.co
    rw [← Bd, ← Bd, ← Bd]; simp only [B_smul, B_smul']
    have h1 := r0 v; have h2 := r0 w
    by_cases e1 : B 1 1 (rv (z v)) (rv (z v)) = 0
    · simp [e1]
    by_cases e2 : B 1 1 (rv (z w)) (rv (z w)) = 0
    · simp [e2]
    field_simp
  have turn : ∀ {v y w}, TurnAt x v y w → IsTurn x v y w := fun t => ⟨t.left, t.right, t.ne, t.not_orth⟩
  have ca : ∀ y w, Real.cos (turnAngle x y w) ^ 2 = sqCos (x y) (x w) := fun y w => cos_angle_sq _ _
  -- zero entries
  have sqd : ∀ {p : ℕ} (_ : p.Prime) n, ¬(p : ℤ) ^ 2 ∣ ((val a n : ℕ) : ℤ) := fun {p} pp n d => by
    have d : p * p ∣ val a n := by rw [← _root_.sq]; exact_mod_cast d
    exact Nat.squarefree_iff_prime_squarefree.1 (sq _) p pp d
  have zero : ∀ {p : ℕ} (pp : p.Prime) {Q : ValuationSubring ℝ}, Over p Q → ∀ {v y w}, TurnAt x v y w →
      (Nonsplit p (val a (L v) : ℕ) ∨ (p : ℤ) ∣ (val a (L v) : ℕ) ∧ ¬(p : ℤ) ^ 2 ∣ (val a (L v) : ℕ)) → sqCos (x y) (x w) ∈ Q := by
    intro p pp Q hQ v y w t c
    rw [cosq, rat_mem pp hQ]
    exact TwoPrimePentagons.cos_at pp (len v) (len y) (len w) c (sqd pp _) (sqd pp _) (orth _ _ t.left) (orth _ _ t.right)
  -- classes of the squared cosine
  have cl : ∀ {v y w}, TurnAt x v y w → ∃ c : ℚ, sqCos (x y) (x w) = c ∧ 0 < c ∧ c < 1 ∧ cls c = cls (val a (L y)) * cls (val a (L w)) ∧ cls (1 - c) = cls (val a (L y)) * cls (val a (L w)) * cls (val a (L v)) := by
    intro v y w t
    have hc := M.cosSq_eq y w
    change sqCos (x y) (x w) = _ at hc
    generalize B 1 1 (rv (z y)) (rv (z w)) ^ 2 / (B 1 1 (rv (z y)) (rv (z y)) * B 1 1 (rv (z w)) (rv (z w))) = c at hc
    have hc' : Real.cos (turnAngle x y w) ^ 2 = c := by rw [ca, hc]
    obtain ⟨c0, hcl⟩ := M.cos_class (turn t) hc'
    obtain ⟨s, s0, hs, sl⟩ := M.tan_class hx.1 (turn t)
    have cn : Real.cos (turnAngle x y w) ≠ 0 := by
      intro e; rw [e] at hc'
      exact c0 (by have : (c : ℝ) = 0 := by rw [← hc']; ring
                   exact_mod_cast this)
    have c1 : 0 < c := by
      have : (0 : ℝ) < c := by rw [← hc']; positivity
      exact_mod_cast this
    have sc : s = c⁻¹ - 1 := by
      have := tan_sq_of cn
      rw [hs, hc'] at this; exact_mod_cast this
    have e : 1 - c = c * s := by rw [sc]; field_simp
    refine ⟨c, hc, c1, by nlinarith [mul_pos c1 s0], by rw [hcl, lc, lc], ?_⟩
    rw [e, cls_mul c0 s0.ne', hcl, sl, lc, lc, lc]
  -- a turn with a denominator
  have cm : ∀ m n, cls ((val a m : ℚ) * val a n) = cls (val a m) * cls (val a n) := fun m n => cls_mul (v0 m) (v0 n)
  have pole' : ∀ {p : ℕ} (pp : p.Prime) {Q : ValuationSubring ℝ}, Over p Q → ∀ {v y w}, TurnAt x v y w → ∀ {k m : ℤ}, k = val a (L y) * val a (L w) → m = k * val a (L v) →
      (p : ℤ) ∣ k → ¬(p : ℤ) ^ 2 ∣ m → sqCos (x y) (x w) ∉ Q := by
    intro p pp Q hQ v y w t k m hk hm k1 m2
    obtain ⟨c, h1, c0, c1, h2, h3⟩ := cl t
    have ex : ∀ {n : ℤ} {c : ℚ}, c ≠ 0 → ¬(p : ℤ) ^ 2 ∣ n → cls n = cls c → ∃ s : ℚ, c = n * s ^ 2 := fun {n c} c0 n2 h => by
      have n0 : (n : ℚ) ≠ 0 := by exact_mod_cast fun e : n = 0 => n2 (e ▸ dvd_zero _)
      obtain ⟨s, hs⟩ := (cls_eq n0 c0).1 h
      exact ⟨s / n, by rw [div_pow, ← hs]; field_simp⟩
    have k2 : ¬(p : ℤ) ^ 2 ∣ k := fun d => m2 (hm ▸ d.mul_right _)
    have m1 : (p : ℤ) ∣ m := hm ▸ k1.mul_right _
    have kQ : (k : ℚ) = val a (L y) * val a (L w) := by rw [hk]; push_cast; rfl
    have mQ : (m : ℚ) = val a (L y) * val a (L w) * val a (L v) := by rw [hm, hk]; push_cast; rfl
    obtain ⟨s, hs⟩ := ex c0.ne' k2 (by rw [kQ, cm, h2])
    obtain ⟨s', hs'⟩ := ex (sub_pos.2 c1).ne' m2 (by rw [mQ, cls_mul (mul_ne_zero (v0 _) (v0 _)) (v0 _), cm, h3])
    rw [h1, rat_mem pp hQ]
    exact pole pp k1 k2 m1 m2 hs hs'
  -- rational turns
  have ratl : ∀ {v y w}, TurnAt x v y w → FiveClasses.RationalAngle (turnAngle x y w) → L v = .A ∧ sqCos (x y) (x w) = 1 / 2 ∨ L v = .W := by
    intro v y w t h
    have n1 : ∀ {n}, cls (val a n) = 1 → n = .A := fun {n} e => by
      have := sqf_inj (sq n) (sq .A) (by rw [e]; simp [val, cls_one])
      cases n <;> simp only [val] at this <;> first | rfl | omega
    have n3 : ∀ {n}, cls (val a n) = cls 3 → n = .W := fun {n} e => by
      have := sqf_inj (sq n) (sq .W) (by rw [e]; simp [val])
      cases n <;> simp only [val] at this <;> first | rfl | omega
    rcases M.rational_turn hx.1 (turn t) h with ⟨h1, h2⟩ | ⟨h1, -⟩
    · left
      refine ⟨n1 ((lc v).symm.trans h1), ?_⟩
      obtain ⟨c, e, c0, c1, hc, -⟩ := cl t
      rw [lc, lc, ← hc] at h2
      rw [e]
      rcases rational_angle h (by rw [ca, e]) with rfl | rfl | rfl | rfl | rfl
      · exact absurd c0 (lt_irrefl _)
      · obtain ⟨s, hs⟩ := (cls_eq (by norm_num) (by norm_num)).1 h2
        have : IsSquare ((2 : ℕ) : ℚ) := ⟨2 * s, by push_cast; linear_combination 4 * hs⟩
        rw [Rat.isSquare_natCast_iff] at this; exact absurd this (by decide +kernel)
      · norm_num
      · obtain ⟨s, hs⟩ := (cls_eq (by norm_num) (by norm_num)).1 h2
        have : IsSquare ((6 : ℕ) : ℚ) := ⟨2 * s, by push_cast; linear_combination 4 * hs⟩
        rw [Rat.isSquare_natCast_iff] at this; exact absurd this (by decide +kernel)
      · exact absurd c1 (lt_irrefl _)
    · right; exact n3 ((lc v).symm.trans h1)
  have half : ∀ {p : ℕ} (_ : p.Prime) (_ : p ≠ 2) {Q : ValuationSubring ℝ}, Over p Q → (1 / 2 : ℝ) ∈ Q := fun {p} pp p2 {Q} hQ => by
    have := (rat_mem pp hQ (1 / 2)).2 (by
      unfold At
      rw [show (1 / 2 : ℚ).den = 2 by norm_num]
      exact fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h))
    push_cast at this; exact this
  -- one positive length suffices
  have one : ∀ {p : ℕ} (_ : p.Prime) (_ : p ≠ 2) {Q : ValuationSubring ℝ}, Over p Q → ∀ {v y w}, TurnAt x v y w → L v ≠ .W → sqCos (x y) (x w) ∉ Q →
      ∀ {v' y' w'}, TurnAt x v' y' w' → L v' = L v → sqCos (x y') (x w') ∈ Q → L v' = .A ∧ sqCos (x y') (x w') = 1 / 2 := by
    intro p pp p2 Q hQ v y w t nW h v' y' w' t' e h'
    by_cases n' : FiveClasses.RationalAngle (turnAngle x y' w')
    · exact (ratl t' n').resolve_right (e ▸ nW)
    · have n : ¬FiveClasses.RationalAngle (turnAngle x y w) := fun n => by
        have := ((ratl t n).resolve_right nW).2
        rw [this] at h; exact h (half pp p2 hQ)
      have rk : turnRankAt x (val a (L v)) ≤ 1 := (rank _ (by revert nW; cases L v <;> simp [val])).le
      have c1 := (turn_label hx hz (turn t) (sq _)).2 (hL v)
      have c2 := (turn_label hx hz (turn t') (sq _)).2 (hL v')
      rw [e] at c2
      rw [← ca, rank_iff rk pp p2 hQ (turn t) c1 n (turn t') c2 n', ca] at h; exact (h h').elim
  -- right angles in terms of the parity rules
  have rel : ∀ {v w}, ⟪x v, x w⟫_ℝ = 0 → B 1 1 (rv (z v)) (rv (z w)) = 0 := fun h => (O _ _).2 h
  have uniqL : ∀ {v n}, HasLabel x v (val a n) → L v = n := fun {v n} h => by
    have := label_unique hx hz (hL v) h
    revert this; generalize L v = m; cases m <;> cases n <;> simp only [val] <;> first | (intros; rfl) | (intro h; omega)
  have rows' : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → (L u = .A → L v = .A ∨ L v = .B ∨ L v = .C) ∧ (L u = .D → L v = .B ∨ L v = .C ∨ L v = .W) ∧ (L u = .W → L v = .C ∨ L v = .D) ∧
      (L u = .B → L v ≠ .C) ∧ (L u = .C → L v ≠ .B) := by
    intro u v h
    have h := rel h
    have ru := P.rule h
    have di := Dind u v h
    rw [ne_eq, ne_eq, iA u, iD u, iW u, iB u, iC u, iA v, iB v, iC v, iD v, iW v]
    exact type_rules (P.range v) (fun a b => (ru.2.1 a b).2) (fun a b => (ru.2.2.1 a b).2) ru.2.2.2.2.1 ru.2.2.2.2.2 di
  have exA : ∀ q, q.Prime → q ∣ a → ∀ P', Over q P' → ∃ v y w, TurnAt x v y w ∧ L v = .A ∧ sqCos (x y) (x w) ∉ P' := by
    intro q hq qa P' hP
    have q2 : q ≠ 2 := by rintro rfl; omega
    have q2' : ¬(q : ℤ) ∣ 2 := fun h => by
      have h : q ∣ 2 := by exact_mod_cast h
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h; omega
    have hqi := Nat.prime_iff_prime_int.1 hq
    have qa' : (q : ℤ) ∣ a := by exact_mod_cast qa
    have cop : ∀ {c n : ℤ}, ¬(q : ℤ) ∣ c → ¬(q : ℤ) ^ 2 ∣ n → ¬(q : ℤ) ^ 2 ∣ c * n := fun {c n} h k d =>
      k ((((Prime.coprime_iff_not_dvd hqi).2 h).pow_left (m := 2)).dvd_of_dvd_mul_left d)
    have a2 : ¬(q : ℤ) ^ 2 ∣ a := sqd hq .B
    have go : ∀ n, n = .A ∨ n = .C → Joined x a (val a n) → ∃ v y w, TurnAt x v y w ∧ L v = .A ∧ sqCos (x y) (x w) ∉ P' := by
      rintro n hn ⟨v, y, w, h1, h2, h3, h4, h5⟩
      have lv : L v = .A := uniqL h1; have ly : L y = .B := uniqL h4; have lw : L w = n := uniqL h5
      have yw : ¬⟪x y, x w⟫_ℝ = 0 := fun o => by
        rcases hn with rfl | rfl
        · have hv := (iA v).1 lv; have hy := (iB y).1 ly; have hw := (iA w).1 lw
          have := P.uuu8 v w y (rel h3) (rel h2) (rel (by rw [real_inner_comm]; exact o)) hv.1 hw.1 hy.1
          rw [hv.2, hw.2, hy.2] at this; cases this
        · exact (rows' y w o).2.2.2.1 ly lw
      have t : TurnAt x v y w := ⟨h2, h3, fun e => (by rw [e, lw] at ly; rcases hn with rfl | rfl <;> cases ly), yw⟩
      refine ⟨v, y, w, t, lv, pole' hq hP t rfl rfl ?_ ?_⟩
      · rw [ly]; exact Dvd.dvd.mul_right qa' _
      · rw [ly, lw, lv]
        rcases hn with rfl | rfl
        · simpa [val] using a2
        · have := cop q2' a2; simpa [val, mul_comm] using this
    rcases joined with h | h
    exacts [go .A (Or.inl rfl) h, go .C (Or.inr rfl) h]
  obtain ⟨b, d, ⟨bd0, hb, hd, -⟩, -⟩ := bd
  have T := tightR hx hz
  refine ⟨a, L, fun v => r v • rv (z v), hx, sqa, a5, hL, len, fun v w => ?_, cosq, fun v => ?_, rows', ?_, ?_, fun p pp p2 Q hQ v y w t nW h v' y' w' t' e h' => one pp p2 hQ t nW h t' e h', ?_, exA,
    ⟨b, d, bd0, uniqL hb, uniqL hd⟩, fun b hb => ?_, fun d hd => ?_, fun w hw => ?_⟩
  · rw [← Bd, B_smul, B_smul', ← O v w]
    exact ⟨fun h => by simpa [r0 v, r0 w] using h, fun h => by rw [h]; ring⟩
  · -- at two: the squared length of the primitive vector is not divisible by four
    have e := len v
    have n4 := (norm8 (hz.1 v)).1
    have nn : dq (rv (z v)) (rv (z v)) = (normSq (z v) : ℤ) := by unfold dq rv normSq; push_cast; ring
    have e' : (val a (L v) : ℤ) = (normSq (z v) : ℚ) * r v ^ 2 := by
      have : dq (r v • rv (z v)) (r v • rv (z v)) = r v ^ 2 * dq (rv (z v)) (rv (z v)) := by unfold dq; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [← e, this, nn]; ring
    have n0 : normSq (z v) ≠ 0 := fun h => by rw [h] at e'; push_cast at e'; exact v0 (L v) (by push_cast; linarith)
    have nQ : ((normSq (z v) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast n0
    have rr : At 2 (r v) := by
      rw [at_val Nat.prime_two (r0 v)]
      have f2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have g := congrArg (padicValRat 2) e'
      rw [padicValRat.mul nQ (pow_ne_zero 2 (r0 v)), padicValRat.pow] at g
      have a1 : 0 ≤ padicValRat 2 (((val a (L v) : ℕ) : ℤ) : ℚ) := by rw [padicValRat.of_int]; positivity
      have a2 : padicValRat 2 ((normSq (z v) : ℤ) : ℚ) < 2 := by
        rw [padicValRat.of_int]
        have b := (padicValInt_dvd_iff (p := 2) 2 (normSq (z v))).not.1 (fun h => by
          obtain ⟨i, hi⟩ := hz.1 v
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;> omega)
        push Not at b; exact_mod_cast b.2
      rw [g] at a1; push_cast at a1; omega
    intro i
    change At 2 (r v * ((z v i : ℤ) : ℚ))
    exact at_mul Nat.prime_two rr (at_int Nat.prime_two _)
  · intro u v w uv uw vw hu hv hw
    have hu := (iA u).1 hu; have hv := (iA v).1 hv; have hw := (iC w).1 hw
    exact (P.rule (rel uv)).1 hu.1 hv.1 (((P.rule (rel uw)).2.1 hu.1 hw.1).1.trans ((P.rule (rel vw)).2.1 hv.1 hw.1).1.symm)
  · intro u v w uv uw vw hu hv hw
    have hu := (iW u).1 hu; have hv := (iC v).1 hv; have hw := (iC w).1 hw
    have := P.wvv8 _ _ _ (rel uv) (rel uw) (rel vw) hu hv.1 hw.1
    rw [hv.2, hw.2] at this; cases this
  · intro v y w t h
    have ra : FiveClasses.RationalAngle (turnAngle x y w) := by
      have := (turn_label hx hz (turn t) (sq .W)).2 (h ▸ hL v)
      exact rat3 v y w (turn t) this
    obtain ⟨c, e, c0, c1, hc, -⟩ := cl t
    have rc := rational_angle ra (by rw [ca, e])
    have nb := fun u (h' : ⟪x v, x u⟫_ℝ = 0) => (rows' v u h').2.2.1 h
    have f4 : cls (1 / 4) = 1 := (cls_eq_one (by norm_num)).2 ⟨1 / 2, by norm_num⟩
    have f2 : cls (1 / 2) = cls (val a .C) := (cls_eq (by norm_num) (v0 .C)).2 ⟨1, by norm_num [val]⟩
    have f3 : cls (3 / 4) = cls (val a .W) := (cls_eq (by norm_num) (v0 .W)).2 ⟨3 / 2, by norm_num [val]⟩
    have inj : ∀ {m n}, cls (val a m) = cls (val a n) → val a m = val a n := fun h => sqf_inj (sq _) (sq _) h
    have one' : cls (val a .A) = 1 := by simp [val, cls_one]
    have cd : cls (val a .C) * cls (val a .D) = cls (val a .W) := by
      rw [← cm]; exact (cls_eq (mul_ne_zero (v0 _) (v0 _)) (v0 _)).2 ⟨6, by norm_num [val]⟩
    constructor
    · intro yw
      rw [yw, FiveClasses.self_mul] at hc
      rw [e]
      rcases rc with rfl | rfl | rfl | rfl | rfl
      · exact absurd c0 (lt_irrefl _)
      · norm_num
      · rw [f2, ← one'] at hc; exact absurd (inj hc) (by simp [val])
      · rw [f3, ← one'] at hc; exact absurd (inj hc) (by simp [val])
      · exact absurd c1 (lt_irrefl _)
    · intro yw
      have hc : cls c = cls (val a .W) := by
        rw [hc, ← cd]
        rcases nb y t.left with h1 | h1 <;> rcases nb w t.right with h2 | h2 <;> rw [h1, h2] at yw ⊢
        exacts [absurd rfl yw, mul_comm _ _, absurd rfl yw]
      rw [e]
      rcases rc with rfl | rfl | rfl | rfl | rfl
      · exact absurd c0 (lt_irrefl _)
      · rw [f4, ← one'] at hc; exact absurd (inj hc) (by simp [val])
      · rw [f2] at hc; exact absurd (inj hc) (by simp [val])
      · norm_num
      · exact absurd c1 (lt_irrefl _)
  · obtain ⟨u, hu, h⟩ := B_has_A P T Dind ((iB b).1 hb)
    exact ⟨u, (iA u).2 hu, (O _ _).1 h⟩
  · rcases P.baseD T ((iD d).1 hd) with ⟨u, v, uv, h, h', hu, hv⟩ | ⟨u, v, -, -, h, -, hv⟩
    · exact ⟨u, v, (iW u).2 hu, (iC v).2 hv, (O _ _).1 (P.symm _ _ h), (O _ _).1 (P.symm _ _ h'), (O _ _).1 uv⟩
    · exact (Dind v d h hv ((iD d).1 hd)).elim
  · obtain ⟨c, d, h1, h2, h3, h4, h5⟩ := P.baseW T ((iW w).1 hw)
    exact ⟨c, d, (iC c).2 h4, (iD d).2 h5, (O _ _).1 h1, (O _ _).1 h2, (O _ _).1 h3⟩

end ConnectedUnits
