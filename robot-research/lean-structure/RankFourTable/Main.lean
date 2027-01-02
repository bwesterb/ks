import RankFourTable.Witness
import PrimeClearing.Two
import TwoPrimePentagons.Geometry
import TwoForests.Real
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# The table of transition lengths at turn rank four (081h, section 1), and the two forests without further hypotheses
-/

open scoped InnerProductSpace
open TriangleRules BowTies FiveClasses FiveLabels PrimeClearing TwoForests DyadicAngles

namespace RankFourTable

/-- The label with a given name. -/
def val (a : ℕ) : Lab → ℕ | .A => 1 | .B => a | .C => 2 | .D => 6 | .W => 3

/-! ### Two nonresidues -/

theorem ns2 {q : ℕ} (hq : q.Prime) (h : q % 24 = 5) : Nonsplit q 2 := by
  have := Fact.mk hq
  rintro ⟨l, hl⟩
  have e : ((l * l + 2 : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hl
  have : IsSquare (-2 : ZMod q) := ⟨l, by push_cast at e; linear_combination -e⟩
  rw [ZMod.exists_sq_eq_neg_two_iff (by omega)] at this; omega

theorem two_mod_three : ¬IsSquare (2 : ZMod 3) := by decide

theorem ns3 {q : ℕ} (hq : q.Prime) (h : q % 24 = 5) : Nonsplit q 3 := by
  have := Fact.mk hq
  have := Fact.mk Nat.prime_three
  rintro ⟨l, hl⟩
  have e : ((l * l + 3 : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hl
  obtain ⟨i, hi⟩ := ZMod.exists_sq_eq_neg_one_iff (p := q) |>.2 (by omega)
  have s : IsSquare ((3 : ℕ) : ZMod q) := ⟨l * i, by push_cast at e ⊢; linear_combination (l : ZMod q) * l * hi + e⟩
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) (by decide)] at s
  have q3 : ((q : ℕ) : ZMod 3) = 2 := by
    have : ((q : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) := (ZMod.natCast_eq_natCast_iff _ _ _).2 (by unfold Nat.ModEq; omega)
    rw [this]; rfl
  rw [q3] at s; exact two_mod_three s

/-- **A prime factor of `a` that is 5 modulo 24 exists.** -/
theorem exists_five {a : ℕ} (a5 : a % 24 = 5) (h : ∀ p, p.Prime → p ∣ a → p % 24 = 1 ∨ p % 24 = 5) : ∃ q, q.Prime ∧ q ∣ a ∧ q % 24 = 5 := by
  by_contra hc
  push Not at hc
  have key : ∀ n : ℕ, 0 < n → (∀ p, p.Prime → p ∣ n → p % 24 = 1) → n % 24 = 1 := by
    intro n
    induction n using Nat.recOnMul with
    | zero => intro h; omega
    | one => intros; rfl
    | prime p hp => intro _ h; exact h p hp dvd_rfl
    | mul x y ihx ihy =>
      intro h0 h
      have hx := ihx (Nat.pos_of_mul_pos_right h0) fun p hp d => h p hp (d.mul_right _)
      have hy := ihy (Nat.pos_of_mul_pos_left h0) fun p hp d => h p hp (d.mul_left _)
      rw [Nat.mul_mod, hx, hy]
  have := key a (by omega) fun p hp d => (h p hp d).resolve_right (hc p hp d)
  omega

/-- The possible labels at the two rays of a right angle: `t` is the number of odd coordinates, `e` separates `A`, `C` from `B`, `D`. -/
theorem type_rules {t t' : ℕ} {e e' : Bool} (r : t' = 1 ∨ t' = 2 ∨ t' = 3) (h1 : t = 1 → t' = 2 → e = e') (h2 : t = 2 → t' = 1 → e = e') (h3 : t = 3 → t' = 2)
    (h4 : t' = 3 → t = 2) (di : t = 2 ∧ e = false → t' = 2 ∧ e' = false → False) :
    (t = 1 ∧ e = true → t' = 1 ∧ e' = true ∨ t' = 1 ∧ e' = false ∨ t' = 2 ∧ e' = true) ∧
    (t = 2 ∧ e = false → t' = 1 ∧ e' = false ∨ t' = 2 ∧ e' = true ∨ t' = 3) ∧ (t = 3 → t' = 2 ∧ e' = true ∨ t' = 2 ∧ e' = false) ∧
    (t = 1 ∧ e = false → ¬(t' = 2 ∧ e' = true)) ∧ (t = 2 ∧ e = true → ¬(t' = 1 ∧ e' = false)) := by
  rcases r with rfl | rfl | rfl <;> cases e <;> cases e' <;> simp at * <;> omega

section
variable {V : Type} {x : V → E} (hx : RayCritical x) (hr : RationalSquaredCosines x) (h4 : turnRank x = 4)
include hx hr h4

/-- **081h, section 1.**  The system is critical with rational squared cosines and turn rank four.  Then there are names `L` of the labels `1, a, 2, 6, 3`, and for **every** prime
factor `q` of `a` that is 5 modulo 24 (there is one) and every two places of the real numbers over 3 and over `q`, the turns obey the table. -/
theorem table : ∃ (a : ℕ) (L : V → Lab), (∀ v, HasLabel x v (val a (L v))) ∧ Squarefree a ∧ a % 24 = 5 ∧ (∃ q, q.Prime ∧ q ∣ a ∧ q % 24 = 5) ∧
    ∀ q, q.Prime → q ∣ a → q % 24 = 5 → ∀ O P, Over 3 O → Over q P → Turns x L O P := by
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
  refine ⟨a, L, hL, sqa, a5, exists_five a5 pr, fun q hq qa q5 O3 P' h3 hP => ?_⟩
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
  have a3 : ¬(3 : ℤ) ∣ a := by omega
  have q2 : q ≠ 2 := by rintro rfl; omega
  have q3 : ¬(q : ℤ) ∣ 3 := fun h => by
    have h : q ∣ 3 := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h; omega
  have q2' : ¬(q : ℤ) ∣ 2 := fun h => by
    have h : q ∣ 2 := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h; omega
  have hqi := Nat.prime_iff_prime_int.1 hq
  have qa' : (q : ℤ) ∣ a := by exact_mod_cast qa
  have cop : ∀ {c n : ℤ}, ¬(q : ℤ) ∣ c → ¬(q : ℤ) ^ 2 ∣ n → ¬(q : ℤ) ^ 2 ∣ c * n := fun {c n} h k d =>
    k ((((Prime.coprime_iff_not_dvd hqi).2 h).pow_left (m := 2)).dvd_of_dvd_mul_left d)
  have a2 : ¬(q : ℤ) ^ 2 ∣ a := sqd hq .B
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
  -- the witnesses
  obtain ⟨v1, y1, w1, t1, l1, n1⟩ : ∃ v y w, TurnAt x v y w ∧ L v = .A ∧ sqCos (x y) (x w) ∉ P' := by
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
  have lb : L b = .B := uniqL hb; have ld : L d = .D := uniqL hd
  have db0 : ⟪x d, x b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bd0
  obtain ⟨w2, t2, n2⟩ : ∃ w, TurnAt x d b w ∧ sqCos (x b) (x w) ∉ P' := by
    obtain ⟨u, hu, h⟩ : ∃ u, P.W u ∧ B 1 1 (rv (z d)) (rv (z u)) = 0 := by
      rcases P.baseD (tightR hx hz) ((iD d).1 ld) with ⟨u, v, -, h, -, hu, -⟩ | ⟨u, v, -, -, h, -, hv⟩
      · exact ⟨u, hu, P.symm _ _ h⟩
      · exact (Dind v d h hv ((iD d).1 ld)).elim
    have lu := (iW u).2 hu
    have t : TurnAt x d b u := ⟨db0, (O _ _).1 h, fun e => (by rw [e, lu] at lb; cases lb), fun o => by
      have := (rows' u b (by rw [real_inner_comm]; exact o)).2.2.1 lu; rw [lb] at this; rcases this with h | h <;> cases h⟩
    refine ⟨u, t, pole' hq hP t rfl rfl ?_ ?_⟩
    · rw [lb]; exact Dvd.dvd.mul_right qa' _
    · rw [lb, lu, ld]
      have := cop (c := 2) (n := 3 * (3 * a)) q2' (cop q3 (cop q3 a2))
      rw [show ((val a .B : ℕ) : ℤ) * (val a .W : ℕ) * (val a .D : ℕ) = 2 * (3 * (3 * a)) by simp [val]; ring]; exact this
  obtain ⟨w3, t3, n3⟩ : ∃ w, TurnAt x b d w ∧ sqCos (x d) (x w) ∉ O3 := by
    obtain ⟨u, hu, h⟩ := B_has_A P (tightR hx hz) Dind ((iB b).1 lb)
    have lu := (iA u).2 hu
    have t : TurnAt x b d u := ⟨bd0, (O _ _).1 h, fun e => (by rw [e, lu] at ld; cases ld), fun o => by
      have := (rows' d u o).2.1 ld; rw [lu] at this; rcases this with h | h | h <;> cases h⟩
    refine ⟨u, t, pole' Nat.prime_three h3 t rfl rfl ?_ ?_⟩
    · rw [ld, lu]; simp only [val]; omega
    · rw [ld, lu, lb]; simp only [val]; omega
  obtain ⟨v4, y4, w4, t4, l4, n4⟩ : ∃ v y w, TurnAt x v y w ∧ L v = .C ∧ sqCos (x y) (x w) ∉ O3 := by
    obtain ⟨v, y, w, hv, hy, hw, h1, h2⟩ := exists_C P hn Dind
    have lv := (iC v).2 hv; have ly := (iA y).2 hy
    have lw : L w = .D ∨ L w = .W := hw.imp (iD w).2 (iW w).2
    have t : TurnAt x v y w := ⟨(O _ _).1 h1, (O _ _).1 h2, fun e => (by rw [← e, ly] at lw; rcases lw with h | h <;> cases h), fun o => by
      have := (rows' y w o).1 ly; rcases lw with k | k <;> rw [k] at this <;> rcases this with h | h | h <;> cases h⟩
    refine ⟨v, y, w, t, lv, pole' Nat.prime_three h3 t rfl rfl ?_ ?_⟩ <;> rcases lw with k | k <;> rw [ly, k] <;> (try rw [lv]) <;> simp only [val] <;> omega
  have p3 := Nat.prime_three
  exact {
    rows := fun u v _ h a b => by
      have := rows' u v h
      rcases a with a | a | a <;> rcases b with b | b | b <;> rw [a, b] at this ⊢ <;> simp at this ⊢
    cols := fun u v _ h a b => by
      have := rows' u v h
      rcases a with a | a <;> rcases b with b | b <;> rw [a, b] at this ⊢ <;> simp at this ⊢
    three_row := fun v y w t h => zero p3 h3 t (by
      rcases h with h | h | h <;> rw [h]
      · exact Or.inl ns31
      · right; simp only [val]; omega
      · right; simp only [val]; omega)
    three_col := fun v y w t h k => by
      rcases h with h | h
      · have := (one p3 (by decide) h3 t3 (by rw [lb]; decide) n3 t (h.trans lb.symm) k).1; rw [h] at this; cases this
      · have := (one p3 (by decide) h3 t4 (by rw [l4]; decide) n4 t (h.trans l4.symm) k).1; rw [h] at this; cases this
    q_col := fun v y w t h => zero hq hP t (by
      rcases h with h | h <;> rw [h]
      · exact Or.inr ⟨qa', a2⟩
      · exact Or.inl (ns2 hq q5))
    q_A := fun v y w t h k => (one hq q2 hP t1 (by rw [l1]; decide) n1 t (h.trans l1.symm) k).2
    A_square := fun y w hy hw h => by
      have c := cosq y w
      rw [h] at c
      have c : TwoPrimePentagons.co (r y • rv (z y)) (r w • rv (z w)) = 1 / 2 := by
        have : ((TwoPrimePentagons.co (r y • rv (z y)) (r w • rv (z w)) : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by rw [← c]; norm_num
        exact_mod_cast this
      unfold TwoPrimePentagons.co at c
      rw [len, len, hy, hw] at c
      have : IsSquare ((2 : ℕ) : ℚ) := ⟨2 * dq (r y • rv (z y)) (r w • rv (z w)), by simp only [val] at c; push_cast at c ⊢; linear_combination -4 * c⟩
      rw [Rat.isSquare_natCast_iff] at this; exact absurd this (by decide +kernel)
    q_D := fun v y w t h k => by
      have := (one hq q2 hP t2 (by rw [ld]; decide) n2 t (h.trans ld.symm) k).1; rw [h] at this; cases this
    W_quarter := fun v y w t h hy hw => by
      have ra : FiveClasses.RationalAngle (turnAngle x y w) := by
        have := (turn_label hx hz (turn t) (sq .W)).2 (h ▸ hL v)
        exact rat3 v y w (turn t) this
      obtain ⟨c, e, c0, c1, hc, -⟩ := cl t
      rw [hy, hw, FiveClasses.self_mul, cls_eq_one c0.ne'] at hc
      obtain ⟨s, hs⟩ := hc
      rw [e]
      rcases rational_angle ra (by rw [ca, e]) with rfl | rfl | rfl | rfl | rfl
      · exact absurd c0 (lt_irrefl _)
      · norm_num
      · have : IsSquare ((2 : ℕ) : ℚ) := ⟨2 * s, by push_cast; linear_combination 4 * hs⟩
        rw [Rat.isSquare_natCast_iff] at this; exact absurd this (by decide +kernel)
      · have : IsSquare ((3 : ℕ) : ℚ) := ⟨2 * s, by push_cast; linear_combination 4 * hs⟩
        rw [Rat.isSquare_natCast_iff] at this; exact absurd this (by decide +kernel)
      · exact absurd c1 (lt_irrefl _)
    q_W := fun v y w t h => zero hq hP t (by rw [h]; exact Or.inl (ns3 hq q5))
    unit := by
      have a := val_int hq hP (n := 3) q3
      have b := val_int hq hP (n := 2) q2'
      push_cast at a b
      rw [map_div₀, a, show (4 : ℝ) = 2 * 2 by norm_num, map_mul, b]; simp }

/-- **081h, sections 1 to 3 together.**  For a ray-critical system with rational squared cosines and turn rank four: with the names `L` of the labels (rows `A, D, W`, columns `B, C`) both
sides are forests, and a row and a column have at most one frame in common (`Sides`); pentagons correspond bijectively to rectangles. -/
theorem two_forests : ∃ (a : ℕ) (L : V → Lab), (∀ v, HasLabel x v (val a (L v))) ∧ Sides (inFrame x) (side L) ∧
    (∀ b, (sideGraph (inFrame x) (side L) b).IsAcyclic) ∧ Set.BijOn (blocksOf (inFrame x) (side L)) (Pentagons (inFrame x)) {ρ | IsRectangle (inFrame x) (side L) ρ} := by
  have hV : IsRays x := hx.1.isRays
  obtain ⟨a, L, hL, -, -, ⟨q, hq, qa, q5⟩, h⟩ := table hx hr h4
  obtain ⟨O, hO⟩ := exists_over Nat.prime_three
  obtain ⟨P, hP⟩ := exists_over hq
  have T := h q hq qa q5 O P hO hP
  exact ⟨a, L, hL, T.sides hV, T.forests hV, T.bijection hV⟩

/-- **The count** `M = 2T + E - N + R + S` and `(R - 1)(S - 1) ≥ 2T + E - N + 1`. -/
theorem count [Fintype V] : ∃ (a : ℕ) (L : V → Lab), (∀ v, HasLabel x v (val a (L v))) ∧
    (Nat.card {F // Mixed (inFrame x) (side L) F} : ℤ) =
      2 * IntegralTurns.numBases x + IntegralTurns.numExtra x - Fintype.card V + (blocks (inFrame x) (side L) true).ncard + (blocks (inFrame x) (side L) false).ncard ∧
    2 * (IntegralTurns.numBases x : ℤ) + IntegralTurns.numExtra x - Fintype.card V + 1 ≤
      ((blocks (inFrame x) (side L) true).ncard - 1) * ((blocks (inFrame x) (side L) false).ncard - 1) := by
  have hV : IsRays x := hx.1.isRays
  obtain ⟨a, L, hL, -, -, ⟨q, hq, qa, q5⟩, h⟩ := table hx hr h4
  obtain ⟨O, hO⟩ := exists_over Nat.prime_three
  obtain ⟨P, hP⟩ := exists_over hq
  have T := h q hq qa q5 O P hO hP
  refine ⟨a, L, hL, T.count hV fun v => ?_⟩
  obtain ⟨y, z, h, -⟩ := hx.tight.base v
  exact ⟨y, fun e => hx.1.ne_zero v (by rw [e] at h; exact inner_self_eq_zero.1 h), h⟩

end
end RankFourTable
