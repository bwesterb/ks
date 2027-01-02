import ConnectedUnits.Square

/-!
# No prime greater than five moves either row (081i, sections 1, 3 and 4)
-/

open scoped InnerProductSpace
open Matrix IntegralTurns SimpleGraph TriangleRules BowTies FrameRings DyadicAngles FiveLabels PrimeClearing TwoForests RankFourTable

namespace ConnectedUnits

variable {V : Type} {x : V → E}

/-- **The configuration of section 1**: one `A` row with two contacts to `C` neighbours of a `W` ray, and a `B` column that meets this `A` row and the `D, W` row of the `W` ray. -/
structure Config (x : V → E) (L : V → Lab) (a1 a2 c1 c2 w a3 b b' d : V) : Prop where
  la1 : L a1 = .A
  la2 : L a2 = .A
  lc1 : L c1 = .C
  lc2 : L c2 = .C
  lw : L w = .W
  la3 : L a3 = .A
  lb : L b = .B
  lb' : L b' = .B
  ld : L d = .D
  cc : c1 ≠ c2
  w1 : ⟪x w, x c1⟫_ℝ = 0
  w2 : ⟪x w, x c2⟫_ℝ = 0
  o1 : ⟪x a1, x c1⟫_ℝ = 0
  o2 : ⟪x a2, x c2⟫_ℝ = 0
  link12 : Link x (fun v => L v = .A) a1 a2
  link13 : Link x (fun v => L v = .A) a1 a3
  ab : ⟪x a3, x b⟫_ℝ = 0
  linkB : Link x (fun v => L v = .B) b b'
  bd : ⟪x b', x d⟫_ℝ = 0
  linkD : Link x (fun v => L v = .D ∨ L v = .W) w d

section
variable {a : ℕ} {L : V → Lab} {y : V → Fin 3 → ℚ} (R : Rep x a L y)
include R

theorem Rep.symm' {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) : ⟪x v, x u⟫_ℝ = 0 := by rw [real_inner_comm]; exact h

/-- The neighbours on the same side: `A` of `A`, `B` of `B`, `C` of `C`, `D` and `W` of each other. -/
theorem Rep.same_side {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) (s : TwoForests.side L u = TwoForests.side L v) :
    (L u = .A → L v = .A) ∧ (L u = .B → L v = .B) ∧ (L u = .C → L v = .C) ∧ (L u = .D → L v = .W) ∧ (L u = .W → L v = .D) := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := R.types u v h
  obtain ⟨t1', t2', t3', t4', t5'⟩ := R.types v u (R.symm' h)
  have sd : ∀ l : Lab, decide (l = .A ∨ l = .D ∨ l = .W) = match l with | .A => true | .B => false | .C => false | .D => true | .W => true := by intro l; cases l <;> simp
  have f : ∀ u, TwoForests.side L u = decide (L u = .A ∨ L u = .D ∨ L u = .W) := fun u => by unfold TwoForests.side Lab.IsRow; congr
  rw [f, f, sd, sd] at s
  revert t1 t2 t3 t4 t5 t1' t2' t3' t4' t5' s
  cases L u <;> cases L v <;> simp

/-- All pivots of a path in an `A` row are `A` rays; the same for `B`. -/
theorem labels_along {s : Bool} {l : Lab} (hl : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → TwoForests.side L u = TwoForests.side L v → L u = l → L v = l) {p q : V} {F G : Frame (orthGraph x)}
    (c : Chain (inc (inFrame x) (TwoForests.side L) s) Eq p q F G) (hp : L p = l) : L q = l ∧ inFrame x q G ∧ TwoForests.side L q = s := by
  induction c with
  | one a b n => exact ⟨hp, b.2, b.1⟩
  | snoc _ ne a b n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨hl _ _ (Frame.adj _ h2 a.2 (Ne.symm ne)).2 (h3.trans a.1.symm) h1, b.2, b.1⟩

theorem Rep.cos_A {b e : V} (lb : L b = .A ∨ L b = .B) (le : L e = .A) : sqCos (x b) (x e) ≠ 1 / 2 := fun h => by
  have c := R.cos b e
  rw [h] at c
  have c : TwoPrimePentagons.co (y b) (y e) = 1 / 2 := by
    have : ((TwoPrimePentagons.co (y b) (y e) : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by rw [← c]; norm_num
    exact_mod_cast this
  unfold TwoPrimePentagons.co at c
  have a5 := R.a5
  have key : ∀ n : ℕ, n % 8 = 2 → ((n : ℕ) : ℚ) = (2 * dq (y b) (y e)) ^ 2 → False := fun n hn h => by
    have : IsSquare ((n : ℕ) : ℚ) := ⟨_, h.trans (sq _)⟩
    rw [Rat.isSquare_natCast_iff] at this
    obtain ⟨m, rfl⟩ := this
    have hm : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
    rcases hm with h | h | h | h | h | h | h | h <;> rw [Nat.mul_mod, h] at hn <;> norm_num at hn
  rw [R.len, R.len, le] at c
  rcases lb with lb | lb <;> rw [lb] at c <;> simp only [val] at c
  · exact key 2 rfl (by push_cast at c ⊢; linear_combination -4 * c)
  · have a0 : (a : ℚ) ≠ 0 := by exact_mod_cast R.sqa.ne_zero
    refine key (2 * a) (by omega) ?_
    push_cast at c ⊢
    rw [mul_one] at c
    rw [div_eq_iff a0] at c; linear_combination -4 * c

/-- No base `A, A, B`. -/
theorem Rep.aab {u v w : V} (uv : ⟪x u, x v⟫_ℝ = 0) (uw : ⟪x u, x w⟫_ℝ = 0) (vw : ⟪x v, x w⟫_ℝ = 0) (lu : L u = .A) (lv : L v = .A) : L w ≠ .B := fun lw => by
  have sq := base_square (y u) (y v) (y w) ((R.orth _ _).2 uv) ((R.orth _ _).2 uw) ((R.orth _ _).2 vw)
  rw [R.len, R.len, R.len, lu, lv, lw] at sq
  have : IsSquare ((a : ℕ) : ℚ) := ⟨_, by rw [← _root_.sq, sq]; simp [val]⟩
  rw [Rat.isSquare_natCast_iff] at this
  obtain ⟨m, hm⟩ := this
  have a5 := R.a5
  have : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
  have a8 : a % 8 = 5 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> rw [hm, Nat.mul_mod, h] at a8 <;> norm_num at a8

omit R in
theorem first_pivot {b : Bool} {p q : V} {F G : Frame (orthGraph x)} (c : Chain (inc (inFrame x) (TwoForests.side L) b) Eq p q F G) : p ∈ F ∧ TwoForests.side L p = b := by
  induction c with
  | one h _ _ => exact ⟨h.2, h.1⟩
  | snoc _ _ _ _ _ ih => exact ih

/-- **The steps of a path in the `A` row** that begins at a frame with an `A` or `B` ray besides the first pivot and ends at a frame with an `A` ray besides the last: no step is 45 degrees. -/
theorem A_steps (hx : IsRays x) (Ax : Axes x) {P : ValuationSubring ℝ} (hA : ∀ v y z, TurnAt x v y z → L v = .A → sqCos (x y) (x z) ∈ P → sqCos (x y) (x z) = 1 / 2)
    {p q : V} {F G : Frame (orthGraph x)} {b : V} (bF : b ∈ F) (lb : L b = .A ∨ L b = .B) (bp : b ≠ p) (hp : L p = .A)
    (c : Chain (inc (inFrame x) (TwoForests.side L) true) Eq p q F G) : ∀ e, e ∈ G → L e = .A → e ≠ q → Chain (realSystem hx Ax).mem ((realSystem hx Ax).Rel P) p q F G := by
  induction c with
  | one h1 h2 n =>
    intro e he le ne
    refine .one h1.2 h2.2 fun r => ?_
    have t := turn_of_frames hx n h1.2 h2.2 bF he bp ne
    exact R.cos_A lb le (hA _ _ _ t hp (cos_of_rel hx Ax bF he r))
  | @snoc q v F G H c ne h1 h2 n ih =>
    intro e he le ev
    obtain ⟨lq, qG, sq⟩ := labels_along R (fun u v h s => (R.same_side h s).1) c hp
    have lv : L v = .A := (R.same_side (Frame.adj _ qG h1.2 (Ne.symm ne)).2 (sq.trans h1.1.symm)).1 lq
    refine .snoc (ih bF v h1.2 lv ne) ne h1.2 h2.2 fun r => ?_
    have t := turn_of_frames hx n h1.2 h2.2 qG he (Ne.symm ne) ev
    exact R.cos_A (Or.inl lq) le (hA _ _ _ t lv (cos_of_rel hx Ax qG he r))

theorem B_steps (hx : IsRays x) (Ax : Axes x) {P : ValuationSubring ℝ} (hB : ∀ v y z, TurnAt x v y z → L v = .B → sqCos (x y) (x z) ∉ P)
    {p q : V} {F G : Frame (orthGraph x)} (hp : L p = .B) (c : Chain (inc (inFrame x) (TwoForests.side L) false) Eq p q F G) : Chain (realSystem hx Ax).mem ((realSystem hx Ax).Rel P) p q F G := by
  induction c with
  | one h1 h2 n => exact .one h1.2 h2.2 (not_rel_of_turns hx Ax n h1.2 h2.2 fun y z t => hB _ y z t hp)
  | @snoc q v F G H c ne h1 h2 n ih =>
    obtain ⟨lq, qG, sq⟩ := labels_along R (fun u v h s => (R.same_side h s).2.1) c hp
    have lv : L v = .B := (R.same_side (Frame.adj _ qG h1.2 (Ne.symm ne)).2 (sq.trans h1.1.symm)).2.1 lq
    exact .snoc ih ne h1.2 h2.2 (not_rel_of_turns hx Ax n h1.2 h2.2 fun y z t => hB _ y z t lv)

/-- A path from a frame of `w` to a frame without `w`, in the `D, W` row: from some frame `K` of `w` on, its first pivot is a `D` ray. -/
theorem from_w {w : V} (lw : L w = .W) {p q : V} {F G : Frame (orthGraph x)} (wF : w ∈ F) (c : Chain (inc (inFrame x) (TwoForests.side L) true) Eq p q F G) :
    (∃ K d, w ∈ K ∧ d ∈ K ∧ L d = .D ∧ Chain (inc (inFrame x) (TwoForests.side L) true) Eq d q K G) ∨ q = w := by
  have sw : TwoForests.side L w = true := side_true.2 (Or.inr (Or.inr lw))
  have nb : ∀ {u : V} {F : Frame (orthGraph x)}, w ∈ F → u ∈ F → u ≠ w → TwoForests.side L u = true → L u = .D := fun h k n s => (R.same_side (Frame.adj _ h k (Ne.symm n)).2 (sw.trans s.symm)).2.2.2.2 lw
  have key : (∃ K d, w ∈ K ∧ d ∈ K ∧ L d = .D ∧ Chain (inc (inFrame x) (TwoForests.side L) true) Eq d q K G) ∨ q = w ∧ w ∈ G := by
    induction c with
    | @one F G h1 h2 n =>
      by_cases e : p = w
      · exact Or.inr ⟨e, e ▸ h2.2⟩
      · exact Or.inl ⟨F, p, wF, h1.2, nb wF h1.2 e h1.1, .one h1 h2 n⟩
    | @snoc q v F G H c ne h1 h2 n ih =>
      rcases ih wF with ⟨K, d, k1, k2, k3, k4⟩ | ⟨rfl, k⟩
      · exact Or.inl ⟨K, d, k1, k2, k3, .snoc k4 ne h1 h2 n⟩
      · exact Or.inl ⟨G, v, k, h1.2, nb k h1.2 ne h1.1, .one h1 h2 n⟩
  exact key.imp_right And.left

/-- Two rational places: a squared cosine with denominator prime to `p`. -/
theorem Rep.cos_mem {p : ℕ} (pp : p.Prime) {P : ValuationSubring ℝ} (hP : Over p P) {u v : V} (h : At p (TwoPrimePentagons.co (y u) (y v))) : sqCos (x u) (x v) ∈ P := by
  rw [R.cos]; exact (rat_mem pp hP _).2 h

/-- `m / n` is integral at a prime that does not divide `n`. -/
theorem at_frac {p : ℕ} (pp : p.Prime) {m n : ℤ} (h : ¬(p : ℤ) ∣ n) : At p ((m : ℚ) / n) := by
  have n0 : (n : ℚ) ≠ 0 := by exact_mod_cast fun e : n = 0 => h (e ▸ dvd_zero _)
  exact at_cancel pp h (by rw [mul_div_cancel₀ _ n0]; exact at_int pp m)

/-- **Turns at `C` and `W` are integral at every prime greater than three** in the configuration, and so are all turns at a prime greater than five. -/
theorem no_move (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4) {a1 a2 c1 c2 w a3 b b' d : V} (C : Config x L a1 a2 c1 c2 w a3 b b' d)
    {p : ℕ} (pp : p.Prime) (p5 : 5 < p) {P : ValuationSubring ℝ} (hP : Over p P) : ∀ v y z, TurnAt x v y z → sqCos (x y) (x z) ∈ P := by
  have hx := R.crit.1.isRays
  obtain ⟨Ax, -⟩ : ∃ A : Axes x, True := ⟨(exists_axes hx).some, trivial⟩
  have sym := fun {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) => R.symm' h
  have adj : ∀ {F : Frame (orthGraph x)} {u v}, u ∈ F → v ∈ F → u ≠ v → ⟪x u, x v⟫_ℝ = 0 := fun h k ne => (Frame.adj _ h k ne).2
  have lne : ∀ {u v : V} {l m : Lab}, L u = l → L v = m → l ≠ m → u ≠ v := fun h k n e => n (h.symm.trans ((congrArg L e).trans k))
  have p2 : p ≠ 2 := by omega
  have ndvd : ∀ n : ℕ, 0 < n → n < p → ¬(p : ℤ) ∣ n := fun n h0 h k => by
    have := Nat.le_of_dvd h0 (by exact_mod_cast k); omega
  have hqi := Nat.prime_iff_prime_int.1 pp
  have n6 : ¬(p : ℤ) ∣ 6 := fun h => by
    rcases hqi.dvd_or_dvd (show (p : ℤ) ∣ 2 * 3 from h) with h | h
    · exact ndvd 2 (by omega) (by omega) h
    · exact ndvd 3 (by omega) (by omega) h
  have n3 : ¬(p : ℤ) ∣ 3 := ndvd 3 (by omega) (by omega)
  obtain ⟨aa, s1, s2⟩ := contacts R hr h4 C.la1 C.la2 C.lc1 C.lc2 C.lw C.cc C.w1 C.w2 C.o1 C.o2 C.link12
  -- the coordinates
  have len := R.len
  have dz : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → dq (y u) (y v) = 0 := fun h => (R.orth _ _).2 h
  have half : ∀ {u v}, L u = .C → L v = .A → sqCos (x u) (x v) = 1 / 2 → dq (y u) (y v) ^ 2 = 1 := fun {u v} lu lv h => by
    have c := R.cos u v; rw [h] at c
    have c : TwoPrimePentagons.co (y u) (y v) = 1 / 2 := by
      have : ((TwoPrimePentagons.co (y u) (y v) : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by rw [← c]; norm_num
      exact_mod_cast this
    unfold TwoPrimePentagons.co at c; rw [len, len, lu, lv] at c; simp only [val] at c; push_cast at c; linarith
  have diag : ∀ {e : V}, L e = .D → ⟪x w, x e⟫_ℝ = 0 → dq (y a1) (y w) ^ 2 = 1 ∧ dq (y a2) (y w) ^ 2 = 1 ∧ (dq (y a1) (y e) ^ 2 = 1 ∨ dq (y a1) (y e) ^ 2 = 4) ∧
      (dq (y a2) (y e) ^ 2 = 1 ∨ dq (y a2) (y e) ^ 2 = 4) ∧ ∀ f, dq f f = 1 → dq f (y a1) = 0 → dq f (y a2) = 0 → dq f (y e) ^ 2 = 1 ∨ dq f (y e) ^ 2 = 4 := fun {e} le we => by
    have L1 : ∀ {u l}, L u = l → dq (y u) (y u) = (val a l : ℕ) := fun {u l} h => by rw [len, h]
    have k : ∀ {c}, L c = .C → ⟪x w, x c⟫_ℝ = 0 → dq (y e) (y c) ^ 2 = 0 ∨ dq (y e) (y c) ^ 2 = 9 := fun {c} lc wc => by
      by_cases o : ⟪x e, x c⟫_ℝ = 0
      · left; rw [dz o]; norm_num
      · right
        have t : TurnAt x w e c := ⟨we, wc, lne le lc (by decide), o⟩
        have h := (R.atW w e c t C.lw).2 (by rw [le, lc]; decide)
        have cc := R.cos e c; rw [h] at cc
        have cc : TwoPrimePentagons.co (y e) (y c) = 3 / 4 := by
          have : ((TwoPrimePentagons.co (y e) (y c) : ℚ) : ℝ) = ((3 / 4 : ℚ) : ℝ) := by rw [← cc]; norm_num
          exact_mod_cast this
        unfold TwoPrimePentagons.co at cc; rw [len, len, le, lc] at cc; simp only [val] at cc; push_cast at cc; linarith
    exact diagonal (c1 := y c1) (c2 := y c2) (by rw [L1 C.la1]; simp [val]) (by rw [L1 C.la2]; simp [val]) (dz aa) (by rw [L1 C.lc1]; simp [val]) (by rw [L1 C.lc2]; simp [val]) (by rw [L1 C.lw]; simp [val])
      (by rw [L1 le]; simp [val]) (dz C.o1) (dz C.o2) (dz C.w1) (dz C.w2) (dz we) (half C.lc1 C.la2 s1) (half C.lc2 C.la1 s2) (k C.lc1 C.w1) (k C.lc2 C.w2)
  have coA : ∀ {e f l}, L e = .A → L f = l → TwoPrimePentagons.co (y e) (y f) = dq (y e) (y f) ^ 2 / (val a l : ℕ) := fun h k => by
    unfold TwoPrimePentagons.co; rw [len, len, h, k]; simp [val]
  -- turns at `C`
  obtain ⟨cw, dw, lcw, ldw, -, wdw, -⟩ := R.baseW w C.lw
  have a1w : ∀ {e}, (e = a1 ∨ e = a2) → TwoPrimePentagons.co (y e) (y w) = ((1 : ℤ) : ℚ) / ((3 : ℤ) : ℚ) := fun {e} h => by
    have g := diag ldw wdw
    rcases h with rfl | rfl
    · rw [coA C.la1 C.lw, g.1]; simp [val]
    · rw [coA C.la2 C.lw, g.2.1]; simp [val]
  have hC : ∀ v y z, TurnAt x v y z → L v = .C → sqCos (x y) (x z) ∈ P := by
    intro v u z t lv
    by_contra h
    have t1 : TurnAt x c1 a1 w := ⟨sym C.o1, sym C.w1, lne C.la1 C.lw (by decide), fun o => by
      have := (R.types a1 w o).1 C.la1; rw [C.lw] at this; rcases this with h | h | h <;> cases h⟩
    have := (R.spread p pp p2 P hP v u z t (by rw [lv]; decide) h c1 a1 w t1 (C.lc1.trans lv.symm) (R.cos_mem pp hP (by rw [a1w (Or.inl rfl)]; exact at_frac R pp n3))).1
    rw [C.lc1] at this; cases this
  have hW : ∀ v y z, TurnAt x v y z → L v = .W → sqCos (x y) (x z) ∈ P := by
    intro v u z t lv
    have r : ∀ m : ℤ, (((m : ℚ) / ((4 : ℤ) : ℚ) : ℚ) : ℝ) ∈ P := fun m => (rat_mem pp hP _).2 (at_frac R pp (ndvd 4 (by omega) (by omega)))
    by_cases e : L u = L z
    · rw [(R.atW v u z t lv).1 e]; have := r 1; push_cast at this; exact this
    · rw [(R.atW v u z t lv).2 e]; have := r 3; push_cast at this; exact this
  -- the frames
  obtain ⟨a12, E0, e1, e2⟩ := frame_with hx aa
  obtain ⟨a3b, G, g1, g2⟩ := frame_with hx C.ab
  obtain ⟨b'd, H, h1, h2⟩ := frame_with hx C.bd
  obtain ⟨-, K0, k1, -⟩ := frame_with hx wdw
  have wH : w ∉ H := fun h => by
    have := (R.types w b' (adj h h1 (lne C.lw C.lb' (by decide)))).2.2.1 C.lw; rw [C.lb'] at this; rcases this with h | h <;> cases h
  have sA : ∀ v, L v = .A → TwoForests.side L v = true := fun v h => side_true.2 (Or.inl h)
  have sB : ∀ v, L v = .B → TwoForests.side L v = false := fun v h => side_false.2 (Or.inl h)
  have sD : ∀ v, L v = .D ∨ L v = .W → TwoForests.side L v = true := fun v h => side_true.2 (Or.inr h)
  -- the path in the `A` row
  have EG : G ≠ E0 := by
    rintro rfl
    have ab := lne C.la1 C.lb (by decide)
    have ab' := lne C.la2 C.lb (by decide)
    exact R.aab (adj e1 e2 a12) (adj e1 g2 ab) (adj e2 g2 ab') C.la1 C.la2 C.lb
  have rA : (sideGraph (inFrame x) (TwoForests.side L) true).Reachable (.inr G) (.inr E0) :=
    (adj_side (sA _ C.la3) g1).symm.reachable.trans ((C.link13.reach hx sA).symm.trans (adj_side (mem := inFrame x) (sA _ C.la1) e1).reachable)
  obtain ⟨yA, eA, cA⟩ := chain_of rA EG
  have lA : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → TwoForests.side L u = TwoForests.side L v → L u = .A → L v = .A := fun h s => (R.same_side h s).1
  have lB : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → TwoForests.side L u = TwoForests.side L v → L u = .B → L v = .B := fun h s => (R.same_side h s).2.1
  obtain ⟨yG, ys⟩ := first_pivot cA
  have lyA : L yA = .A := by
    by_cases e : a3 = yA
    · rw [← e]; exact C.la3
    · exact lA (adj g1 yG e) ((sA _ C.la3).trans ys.symm) C.la3
  obtain ⟨leA, eE, -⟩ := labels_along R (fun u v h s => lA h s) cA lyA
  obtain ⟨e', heE, le', ne'⟩ : ∃ e', e' ∈ E0 ∧ L e' = .A ∧ e' ≠ eA := by
    by_cases e : a1 = eA
    · exact ⟨a2, e2, C.la2, fun h => a12 (e.trans h.symm)⟩
    · exact ⟨a1, e1, C.la1, e⟩
  -- the path in the `B` column
  have HG : H ≠ G := by
    rintro rfl
    have := (R.types a3 d (adj g1 h2 (lne C.la3 C.ld (by decide)))).1 C.la3; rw [C.ld] at this; rcases this with h | h | h <;> cases h
  have rB : (sideGraph (inFrame x) (TwoForests.side L) false).Reachable (.inr H) (.inr G) :=
    (adj_side (sB _ C.lb') h1).symm.reachable.trans ((C.linkB.reach hx sB).symm.trans (adj_side (mem := inFrame x) (sB _ C.lb) g2).reachable)
  obtain ⟨yB, qB, cB⟩ := chain_of rB HG
  obtain ⟨yH, ys'⟩ := first_pivot cB
  have lyB : L yB = .B := by
    by_cases e : b' = yB
    · rw [← e]; exact C.lb'
    · exact lB (adj h1 yH e) ((sB _ C.lb').trans ys'.symm) C.lb'
  obtain ⟨lqB, qG, -⟩ := labels_along R (fun u v h s => lB h s) cB lyB
  -- the path in the `D, W` row
  have rD : (sideGraph (inFrame x) (TwoForests.side L) true).Reachable (.inr K0) (.inr H) :=
    (adj_side (sD _ (Or.inr C.lw)) k1).symm.reachable.trans ((C.linkD.reach hx sD).trans (adj_side (mem := inFrame x) (sD _ (Or.inl C.ld)) h2).reachable)
  obtain ⟨y0, qD, cD0⟩ := chain_of rD (fun e => wH (e ▸ k1))
  have qH : inFrame x qD H ∧ TwoForests.side L qD = true := by cases cD0 <;> exact ⟨And.right (by assumption), And.left (by assumption)⟩
  rcases from_w R C.lw k1 cD0 with ⟨K, d0, wK, dK, ld0, cD⟩ | e
  swap
  · exact absurd (e ▸ qH.1) wH
  have wd0 := adj wK dK (lne C.lw ld0 (by decide))
  have qW : L qD ≠ .W := fun h => by
    have := (R.types qD b' (adj qH.1 h1 (lne h C.lb' (by decide)))).2.2.1 h; rw [C.lb'] at this; rcases this with h | h <;> cases h
  have g := diag ld0 wd0
  -- the junction at the coordinate frame
  have sixth : ∀ {e}, e ∈ E0 → L e = .A → TwoPrimePentagons.co (y e) (y d0) = ((1 : ℤ) : ℚ) / ((6 : ℤ) : ℚ) ∨ TwoPrimePentagons.co (y e) (y d0) = ((4 : ℤ) : ℚ) / ((6 : ℤ) : ℚ) := fun {e} he le => by
    rw [coA le ld0]
    have : dq (y e) (y d0) ^ 2 = 1 ∨ dq (y e) (y d0) ^ 2 = 4 := by
      by_cases h : e = a1
      · rw [h]; exact g.2.2.1
      by_cases h' : e = a2
      · rw [h']; exact g.2.2.2.1
      exact g.2.2.2.2 (y e) (by rw [len, le]; simp [val]) (dz (adj he e1 h)) (dz (adj he e2 h'))
    rcases this with h | h <;> rw [h]
    · left; simp [val]
    · right; simp [val]
  let Y := realSystem hx Ax
  have ent : ∀ {F F' : Frame (orthGraph x)} {u v}, u ∈ F → v ∈ F' → Y.trans F F' (Y.slot F u) (Y.slot F' v) ^ 2 = sqCos (x u) (x v) := fun {F F' u v} h k => by
    change (realSystem hx Ax).trans F F' (Ax.place F u) (Ax.place F' v) ^ 2 = _
    rw [entry_ray hx Ax h k, sqCos_eq]
  have EK : Y.Rel P E0 K := by
    have m : ∀ {e u}, e ∈ E0 → u ∈ K → At p (TwoPrimePentagons.co (y e) (y u)) → Y.trans E0 K (Y.slot E0 e) (Y.slot K u) ∈ P := fun h k c => by
      rw [← sq_mem, ent h k]; exact R.cos_mem pp hP c
    have six : ∀ {e}, e ∈ E0 → L e = .A → At p (TwoPrimePentagons.co (y e) (y d0)) := fun h k => by
      rcases sixth h k with h | h <;> rw [h] <;> exact at_frac R pp n6
    exact int_of_four (Y.trans_orth E0 K) (fun k => a12 (Y.inj E0 a1 a2 e1 e2 k)) (fun k => lne C.lw ld0 (by decide) (Y.inj K w d0 wK dK k))
      (m e1 wK (by rw [a1w (Or.inl rfl)]; exact at_frac R pp n3)) (m e1 dK (six e1 C.la1)) (m e2 wK (by rw [a1w (Or.inr rfl)]; exact at_frac R pp n3)) (m e2 dK (six e2 C.la2))
  have sine : P.valuation (1 - Y.trans E0 K (Y.slot E0 eA) (Y.slot K d0) ^ 2) = 1 := by
    rw [ent eE dK, R.cos]
    have v6 := val_int pp hP n6
    have v5 := val_int pp hP (ndvd 5 (by omega) (by omega))
    have v2 := val_int pp hP (ndvd 2 (by omega) (by omega))
    push_cast at v6 v5 v2
    rcases sixth eE leA with h | h <;> rw [h]
    · rw [show (1 : ℝ) - (((1 : ℤ) : ℚ) / ((6 : ℤ) : ℚ) : ℚ) = 5 / 6 by norm_num, map_div₀, v5, v6, div_one]
    · rw [show (1 : ℝ) - (((4 : ℤ) : ℚ) / ((6 : ℤ) : ℚ) : ℚ) = 2 / 6 by norm_num, map_div₀, v2, v6, div_one]
  -- what the rows and the column do if their label moves or not
  have Eqv := Y.rel_equiv (O := P)
  have relD : (∀ v y z, TurnAt x v y z → L v = .D → sqCos (x y) (x z) ∈ P) → Y.Rel P K H := fun hD => by
    have : ∀ {p q F G}, Chain (inc (inFrame x) (TwoForests.side L) true) Eq p q F G → L p = .D → Y.Rel P F G ∧ (L q = .D ∨ L q = .W) := by
      intro p q F G c hp
      induction c with
      | one a b n => exact ⟨rel_of_turns hx Ax a.2 b.2 fun y z t => hD _ y z t hp, Or.inl hp⟩
      | @snoc q v F G H c ne a b n ih =>
        have m : inFrame x q G ∧ TwoForests.side L q = true := by cases c <;> exact ⟨And.right (by assumption), And.left (by assumption)⟩
        have ss := R.same_side (adj m.1 a.2 ne.symm) (m.2.trans a.1.symm)
        have lv : L v = .D ∨ L v = .W := ih.2.elim (fun h => Or.inr (ss.2.2.2.1 h)) fun h => Or.inl (ss.2.2.2.2 h)
        refine ⟨Eqv.trans ih.1 (rel_of_turns hx Ax a.2 b.2 fun y z t => lv.elim (hD _ y z t) (hW _ y z t)), lv⟩
    exact (this cD ld0).1
  have relA : (∀ v y z, TurnAt x v y z → L v = .A → sqCos (x y) (x z) ∈ P) → Y.Rel P G E0 := fun hA => by
    have : ∀ {p q F G}, Chain (inc (inFrame x) (TwoForests.side L) true) Eq p q F G → L p = .A → Y.Rel P F G := by
      intro p q F G c hp
      induction c with
      | one a b n => exact rel_of_turns hx Ax a.2 b.2 fun y z t => hA _ y z t hp
      | snoc c ne a b n ih =>
        obtain ⟨l1, l2, l3⟩ := labels_along R (fun u v h s => lA h s) c hp
        exact Eqv.trans ih (rel_of_turns hx Ax a.2 b.2 fun y z t => hA _ y z t (lA (adj l2 a.2 ne.symm) (l3.trans a.1.symm) l1))
    exact this cA lyA
  have relB : (∀ v y z, TurnAt x v y z → L v = .B → sqCos (x y) (x z) ∈ P) → Y.Rel P H G := fun hB => by
    have : ∀ {p q F G}, Chain (inc (inFrame x) (TwoForests.side L) false) Eq p q F G → L p = .B → Y.Rel P F G := by
      intro p q F G c hp
      induction c with
      | one a b n => exact rel_of_turns hx Ax a.2 b.2 fun y z t => hB _ y z t hp
      | snoc c ne a b n ih =>
        obtain ⟨l1, l2, l3⟩ := labels_along R (fun u v h s => lB h s) c hp
        exact Eqv.trans ih (rel_of_turns hx Ax a.2 b.2 fun y z t => hB _ y z t (lB (adj l2 a.2 ne.symm) (l3.trans a.1.symm) l1))
    exact this cB lyB
  have move : ∀ l, l ≠ .W → (∀ v y z, TurnAt x v y z → L v = l → sqCos (x y) (x z) ∈ P) ∨ ∀ v y z, TurnAt x v y z → L v = l → sqCos (x y) (x z) ∈ P → l = .A ∧ sqCos (x y) (x z) = 1 / 2 := by
    intro l lW
    by_cases h : ∀ v y z, TurnAt x v y z → L v = l → sqCos (x y) (x z) ∈ P
    · exact Or.inl h
    · right; push Not at h
      obtain ⟨v, u, z, t, lv, n⟩ := h
      intro v' u' z' t' lv' h'
      have := R.spread p pp p2 P hP v u z t (by rw [lv]; exact lW) n v' u' z' t' (lv'.trans lv.symm) h'
      rw [lv'] at this; exact this
  have runD : (∀ v y z, TurnAt x v y z → L v = .D → sqCos (x y) (x z) ∉ P) → ∀ X, Start Y P X K d0 → Large Y P X H qD := fun hD X st => by
    have k := st.alternate (L := L) ld0
      (fun u v F hu hv ne ru rv => by
        have ss := R.same_side (adj hu hv ne) ((side_true.2 ru).trans (side_true.2 rv).symm)
        exact ⟨ss.2.2.2.1, ss.2.2.2.2⟩)
      (fun v F G n hF hG lv => not_rel_of_turns hx Ax n hF hG fun y z t => hD v y z t lv)
      (fun v F G hF hG lv => rel_of_turns hx Ax hF hG fun y z t => hW v y z t lv)
      (fun u z e F G n m1 m2 m3 m4 lu lz le => by
        have t := turn_of_frames hx n m2 m3 m1 m4 (lne lu lz (by decide)) (lne le lz (by decide))
        rw [ent m1 m4, (R.atW z u e t lz).1 (lu.trans le.symm)]
        have v3 := val_int pp hP n3
        have v4 := val_int pp hP (ndvd 4 (by omega) (by omega))
        push_cast at v3 v4
        rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, map_div₀, v3, v4, div_one]) cD
    rcases k.2.2 with k | k
    · exact k.2
    · exact absurd k.1 qW
  have runA : (∀ v y z, TurnAt x v y z → L v = .A → sqCos (x y) (x z) ∈ P → sqCos (x y) (x z) = 1 / 2) → ∀ X, Start Y P X G yA → Large Y P X E0 eA := fun hA X st =>
    (st.along (A_steps R hx Ax hA g2 (Or.inr C.lb) (lne C.lb lyA (by decide)) lyA cA e' heE le' ne')).1
  have dB : qD ≠ yB := fun e => by have := qH.2; rw [e, ys'] at this; cases this
  have BA : qB ≠ yA := lne lqB lyA (by decide)
  -- the cases
  rcases move .B (by decide) with B0 | B1
  · rcases move .A (by decide) with A0 | A1
    · rcases move .D (by decide) with D0 | D1
      · intro v u z t
        cases lv : L v
        exacts [A0 v u z t lv, B0 v u z t lv, hC v u z t lv, D0 v u z t lv, hW v u z t lv]
      · exfalso
        exact (runD (fun v y z t lv h => by have := (D1 v y z t lv h).1; cases this) K (start_rel (Eqv.refl K) d0)).not_rel (Eqv.trans (Eqv.symm EK) (Eqv.trans (Eqv.symm (relA A0)) (Eqv.symm (relB B0))))
    · exfalso
      have big := runA (fun v y z t lv h => (A1 v y z t lv h).2) G (start_rel (Eqv.refl G) yA)
      rcases move .D (by decide) with D0 | D1
      · exact big.not_rel (Eqv.trans (Eqv.symm (relB B0)) (Eqv.trans (Eqv.symm (relD D0)) (Eqv.symm EK)))
      · exact (runD (fun v y z t lv h => by have := (D1 v y z t lv h).1; cases this) G (big.junction EK sine)).not_rel (Eqv.symm (relB B0))
  · exfalso
    have B2 : ∀ v y z, TurnAt x v y z → L v = .B → sqCos (x y) (x z) ∉ P := fun v y z t lv h => by have := (B1 v y z t lv h).1; cases this
    have st : Start Y P K H yB := by
      rcases move .D (by decide) with D0 | D1
      · exact start_rel (relD D0) yB
      · exact (runD (fun v y z t lv h => by have := (D1 v y z t lv h).1; cases this) K (start_rel (Eqv.refl K) d0)).start qH.1 dB
    have big := (st.along (B_steps R hx Ax B2 lyB cB)).1
    rcases move .A (by decide) with A0 | A1
    · exact big.not_rel (Eqv.trans (Eqv.symm EK) (Eqv.symm (relA A0)))
    · exact (runA (fun v y z t lv h => (A1 v y z t lv h).2) K (big.start qG BA)).not_rel (Eqv.symm EK)

end
end ConnectedUnits
