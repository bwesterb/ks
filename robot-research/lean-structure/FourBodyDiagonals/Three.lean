import FourBodyDiagonals.Tests

/-!
# Three `W` rays: the forced configuration (081k, sections 1 to 3)
-/

open scoped InnerProductSpace
open Matrix IntegralTurns SimpleGraph TriangleRules BowTies FrameRings DyadicAngles FiveLabels PrimeClearing TwoForests RankFourTable ConnectedUnits ComponentsAtThree

namespace FourBodyDiagonals

variable {V : Type} {x : V → E}

/-- Joined in the graph on `D` and `W`: the same row. -/
abbrev Row (x : V → E) (L : V → Lab) : V → V → Prop := Link x (fun v => L v = .D ∨ L v = .W)

/-- The index `l` occurs at a base `ACC`. -/
def AtAcc (x : V → E) (L : V → Lab) (idx : V → Fin 3) (l : Fin 3) : Prop := ∃ u c c', Base x u c c' ∧ L u = .A ∧ L c = .C ∧ L c' = .C ∧ idx u = l

/-- The index `l` and the sign `b` occur at a `C` neighbour of a `W` ray outside the row of `w0`. -/
def Shows (x : V → E) (L : V → Lab) (idx : V → Fin 3) (sgn : V → Bool) (w0 : V) (l : Fin 3) (b : Bool) : Prop := ∃ w c, L w = .W ∧ ¬Row x L w0 w ∧ L c = .C ∧ ⟪x w, x c⟫_ℝ = 0 ∧ idx c = l ∧ sgn c = b

section
variable {a : ℕ} {L : V → Lab} {y : V → Fin 3 → ℚ} {idx : V → Fin 3} {sgn : V → Bool} {tau : V → Fin 3 → Bool} (G : Ground x a L y idx sgn tau)
include G

theorem row_symm {u v : V} (h : Row x L u v) : Row x L v u := link_symm G.rep h

theorem row_step {w d : V} (lw : L w = .W) (ld : L d = .D) (h : ⟪x w, x d⟫_ℝ = 0) : Row x L w d := Relation.ReflTransGen.single ⟨h, Or.inr lw, Or.inl ld⟩

/-- **Section 1, last paragraph**: outside any one row at least two indices that occur at `ACC` show both signs at `C` neighbours of `W` rays. -/
theorem both_signs (w0 : V) : ∃ j k, j ≠ k ∧ ∀ l, l = j ∨ l = k → AtAcc x L idx l ∧ Shows x L idx sgn w0 l true ∧ Shows x L idx sgn w0 l false := by
  classical
  have R := G.rep; have S := G.signs
  have sym := fun {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) => R.symm' h
  by_contra no
  let good : Fin 3 → Prop := fun l => AtAcc x L idx l ∧ Shows x L idx sgn w0 l true ∧ Shows x L idx sgn w0 l false
  obtain ⟨i, hi⟩ : ∃ i, ∀ l, l ≠ i → ¬good l := by
    by_cases h : ∃ i, good i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun l n k => no ⟨i, l, n.symm, fun m hm => by rcases hm with rfl | rfl; exacts [hi, k]⟩⟩
    · exact ⟨0, fun l _ k => h ⟨l, k⟩⟩
  have ch : ∀ l, ∃ b, l ≠ i → AtAcc x L idx l → ¬Shows x L idx sgn w0 l b := fun l => by
    by_cases h : Shows x L idx sgn w0 l true
    · exact ⟨false, fun n k m => hi l n ⟨k, h, m⟩⟩
    · exact ⟨true, fun _ _ => h⟩
  choose ε hε using ch
  obtain ⟨u, b, b', d, d', B, lu, lb, lb', -, h1, h2, s1, s2⟩ := first_test G i (fun c => L c = .C ∧ idx c ≠ i ∧ AtAcc x L idx (idx c) ∧ sgn c = ε (idx c)) (fun v => Row x L w0 v)
    (fun c h => ⟨h.1, h.2.1⟩) (fun c c' h k k' => (S.cc c c' k.1 k'.1 h).2 (k.2.2.2.trans ((congrArg ε (S.cc c c' k.1 k'.1 h).1).trans k'.2.2.2.symm)))
    (fun u c c' B lu lc lc' n => by
      have e := S.ac u c lu lc B.uv
      obtain ⟨e', s⟩ := S.cc c c' lc lc' B.vw
      have A : AtAcc x L idx (idx c) := ⟨u, c, c', B, lu, lc, lc', e⟩
      by_cases h : sgn c = ε (idx c)
      · exact Or.inl ⟨lc, e ▸ n, A, h⟩
      · refine Or.inr ⟨lc', e' ▸ e ▸ n, e' ▸ A, ?_⟩
        rw [← e']; revert s h; cases sgn c <;> cases sgn c' <;> cases ε (idx c) <;> simp)
    (fun w d lw ld h => ⟨fun k => k.trans (row_step G lw ld h), fun k => k.trans (row_symm G (row_step G lw ld h))⟩)
    (fun w c lw h k => by
      by_contra n
      exact hε _ k.2.1 k.2.2.1 ⟨w, c, lw, n, k.1, h, rfl, k.2.2.2⟩)
    (fun w c d c' B lw lc ld _ n lc' h k => by
      obtain ⟨e, s⟩ := S.cd c d lc ld B.vw
      obtain ⟨e', s'⟩ := S.cd c' d lc' ld h
      have ee : idx c = idx c' := e.trans e'.symm
      have ss : sgn c = sgn c' := by revert s s'; cases sgn c <;> cases sgn c' <;> cases sgn d <;> simp
      exact n ⟨lc, ee ▸ k.2.1, ee ▸ k.2.2.1, by rw [ss, ee]; exact k.2.2.2⟩)
  exact col_once R G.rat G.four lb lb' s1.1 s2.1 B.vw h1 h2 ((row_symm G s1.2.1).trans s2.2.1)

/-- The configuration of at most three `W` rays. -/
structure Three (x : V → E) (L : V → Lab) (idx : V → Fin 3) (tau : V → Fin 3 → Bool) (w : Fin 3 → V) (star : Fin 3 → Bool) (c : Fin 3 → Fin 3 → V) : Prop where
  lw : ∀ m, L (w m) = .W
  all : ∀ v, L v = .W → ∃ m, v = w m
  tau : ∀ m l, tau (w m) l = if m = l then star l else !star l
  acc : ∀ l, AtAcc x L idx l
  row : ∀ m l, m ≠ l → ¬Row x L (w m) (w l)
  lc : ∀ m l, L (c m l) = .C
  wc : ∀ m l, ⟪x (w m), x (c m l)⟫_ℝ = 0
  ic : ∀ m l, idx (c m l) = l

omit G in
theorem cov3 : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ r, r = i ∨ r = j ∨ r = k := by decide

omit G in
theorem rest3 : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ r, r = i ∨ r = j ∨ r = k := by decide

omit G in
theorem two3 : ∀ i l o : Fin 3, i ≠ l → i ≠ o → l ≠ o → ∀ j : Fin 3, j ≠ i → j = l ∨ j = o := by decide

omit G in
theorem split3 : ∀ m l : Fin 3, ∃ n i o : Fin 3, n ≠ m ∧ (l = m ∨ l = n) ∧ i ≠ l ∧ i ≠ o ∧ l ≠ o ∧ o ≠ n ∧ o ≠ m ∧ ∀ r, r = m ∨ r = n ∨ r = o := by decide

omit G in
theorem third_ne : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide

omit G in
theorem xor_agree : ∀ (p q : Fin 3 → Bool) (e : Fin 3), (p 0 ^^ p 1 ^^ p 2) = true → (q 0 ^^ q 1 ^^ q 2) = true → (∀ l, l ≠ e → p l ≠ q l) → p e = q e := by decide

/-- **Section 2, first paragraph**: fewer than four `W` rays are exactly three, in three rows, with the sign triples that agree with a fourth triple at one place each. -/
theorem exists_three (few : ¬∃ f : Fin 4 → V, Function.Injective f ∧ ∀ i, L (f i) = .W) : ∃ w star c, Three x L idx tau w star c := by
  classical
  have R := G.rep; have S := G.signs
  obtain ⟨-, d0, -, -, ld0⟩ := R.bd
  obtain ⟨w0, -, lw0, -⟩ := R.baseD d0 ld0
  -- two `W` rays that differ in a sign are different
  have sg : ∀ {w c l b}, L w = .W → L c = .C → ⟪x w, x c⟫_ℝ = 0 → idx c = l → sgn c = b → tau w l = !b := fun {w c l b} lw lc h e s => by
    have := S.cw c w lc lw (R.symm' h); rw [e, s] at this; revert this; cases b <;> cases tau w l <;> simp
  have self : ∀ w, Row x L w w := fun _ => Relation.ReflTransGen.refl
  obtain ⟨p, hp, hpW⟩ : ∃ p : Fin 3 → V, Function.Injective p ∧ ∀ m, L (p m) = .W := by
    obtain ⟨j, _, _, h⟩ := both_signs G w0
    obtain ⟨-, ⟨w1, c1, l1, r1, k1, o1, e1, s1⟩, w2, c2, l2, r2, k2, o2, e2, s2⟩ := h j (Or.inl rfl)
    have n1 : w0 ≠ w1 := fun e => r1 (e ▸ self w0)
    have n2 : w0 ≠ w2 := fun e => r2 (e ▸ self w0)
    have n3 : w1 ≠ w2 := fun e => by have a := sg l1 k1 o1 e1 s1; have b := sg l2 k2 o2 e2 s2; rw [e, b] at a; cases a
    refine ⟨![w0, w1, w2], fun i j h => ?_, fun m => by fin_cases m; exacts [lw0, l1, l2]⟩
    fin_cases i <;> fin_cases j <;> simp at h ⊢
    exacts [n1 h, n2 h, n1 h.symm, n3 h, n2 h.symm, n3 h.symm]
  have all : ∀ v, L v = .W → ∃ m, v = p m := fun v lv => by
    by_contra n; push Not at n
    refine few ⟨Fin.cons v p, Fin.cons_injective_iff.2 ⟨fun ⟨m, hm⟩ => n m hm.symm, hp⟩, fun i => ?_⟩
    refine Fin.cases ?_ (fun m => ?_) i
    · simpa using lv
    · simpa using hpW m
  have hasC : ∀ m, ∃ e, ∀ l, l ≠ e → AtAcc x L idx l ∧ ∀ m', m' ≠ m → ¬Row x L (p m) (p m') ∧ (∃ c, L c = .C ∧ ⟪x (p m'), x c⟫_ℝ = 0 ∧ idx c = l) ∧ ∀ m'', m'' ≠ m → m'' ≠ m' → tau (p m') l ≠ tau (p m'') l := fun m => by
    obtain ⟨j, k, jk, h⟩ := both_signs G (p m)
    obtain ⟨e, ej, ek⟩ := third_ne j k
    refine ⟨e, fun l le => ?_⟩
    obtain ⟨A, ⟨w1, c1, l1, r1, k1, o1, e1, s1⟩, w2, c2, l2, r2, k2, o2, e2, s2⟩ := h l (two3 e j k ej ek jk l le)
    obtain ⟨m1, rfl⟩ := all w1 l1
    obtain ⟨m2, rfl⟩ := all w2 l2
    have t1 := sg l1 k1 o1 e1 s1; have t2 := sg l2 k2 o2 e2 s2
    have n1 : m1 ≠ m := fun e => r1 (e ▸ self _)
    have n2 : m2 ≠ m := fun e => r2 (e ▸ self _)
    have n12 : m1 ≠ m2 := fun e => by rw [e, t2] at t1; cases t1
    have cov : ∀ m m1 m2 m' : Fin 3, m1 ≠ m → m2 ≠ m → m1 ≠ m2 → m' ≠ m → m' = m1 ∨ m' = m2 := by decide
    refine ⟨A, fun m' hm' => ?_⟩
    rcases cov m m1 m2 m' n1 n2 n12 hm' with rfl | rfl
    · refine ⟨r1, ⟨c1, k1, o1, e1⟩, fun m'' h1 h2 => ?_⟩
      rcases cov m m' m2 m'' n1 n2 n12 h1 with rfl | rfl
      · exact (h2 rfl).elim
      · rw [t1, t2]; decide
    · refine ⟨r2, ⟨c2, k2, o2, e2⟩, fun m'' h1 h2 => ?_⟩
      rcases cov m m1 m' m'' n1 n2 n12 h1 with rfl | rfl
      · rw [t1, t2]; decide
      · exact (h2 rfl).elim
  choose e he using hasC
  have inj : Function.Injective e := fun m n h => by
    by_contra mn
    obtain ⟨o, om, on⟩ := third_ne m n
    obtain ⟨l, l1, l2⟩ := third_ne (e m) (e o)
    have a1 := ((he m l l1).2 n (Ne.symm mn)).2.2 o om on
    have a2 := ((he n l (h ▸ l1)).2 m mn).2.2 o on om
    have a3 := ((he o l l2).2 m (Ne.symm om)).2.2 n (Ne.symm on) (Ne.symm mn)
    revert a1 a2 a3; cases tau (p m) l <;> cases tau (p n) l <;> cases tau (p o) l <;> simp
  have bij : Function.Bijective e := Finite.injective_iff_bijective.1 inj
  let E := Equiv.ofBijective e bij
  have Ee : ∀ l, e (E.symm l) = l := fun l => E.apply_symm_apply l
  have Ene : ∀ {m l}, m ≠ l → E.symm m ≠ E.symm l := fun h k => h (E.symm.injective k)
  -- `w l` is the ray whose two companions agree at `l`
  have cc : ∀ m l, ∃ c, L c = .C ∧ ⟪x (p (E.symm m)), x c⟫_ℝ = 0 ∧ idx c = l := fun m l => by
    obtain ⟨n, n1, n2⟩ := third_ne m l
    exact ((he (E.symm n) l (by rw [Ee]; exact Ne.symm n2)).2 (E.symm m) (Ene (Ne.symm n1))).2.1
  choose c hc using cc
  refine ⟨fun m => p (E.symm m), fun l => tau (p (E.symm l)) l, c, ⟨fun m => hpW _, fun v lv => ?_, fun m l => ?_, fun l => ?_, fun m l ml => ?_, fun m l => (hc m l).1, fun m l => (hc m l).2.1, fun m l => (hc m l).2.2⟩⟩
  · obtain ⟨m, rfl⟩ := all v lv
    exact ⟨E m, by rw [E.symm_apply_apply]⟩
  · split_ifs with h
    · rw [h]
    · obtain ⟨n, n1, n2⟩ := third_ne m l
      have := ((he (E.symm n) l (by rw [Ee]; exact Ne.symm n2)).2 (E.symm m) (Ene (Ne.symm n1))).2.2 (E.symm l) (Ene (Ne.symm n2)) (Ene (Ne.symm h))
      revert this; cases tau (p (E.symm m)) l <;> cases tau (p (E.symm l)) l <;> simp
  · obtain ⟨n, n1, -⟩ := third_ne l l
    exact (he (E.symm n) l (by rw [Ee]; exact Ne.symm n1)).1
  · obtain ⟨n, n1, -⟩ := third_ne (e (E.symm m)) (e (E.symm m))
    exact ((he (E.symm m) n n1).2 (E.symm l) (Ene (Ne.symm ml))).1

variable {w : Fin 3 → V} {star : Fin 3 → Bool} {c : Fin 3 → Fin 3 → V} (T : Three x L idx tau w star c)
include T

theorem Three.rowW {m n : Fin 3} (h : Row x L (w m) (w n)) : m = n := by_contra fun k => T.row m n k h

theorem c_sgn (m l : Fin 3) : sgn (c m l) = if m = l then !star l else star l := by
  have := G.signs.cw _ _ (T.lc m l) (T.lw m) (G.rep.symm' (T.wc m l))
  rw [T.ic, T.tau] at this
  split_ifs at this ⊢ <;> revert this <;> cases sgn (c m l) <;> cases star l <;> simp

/-- **Section 2, second paragraph**: each of these `C` rays is in a base `ACC` or at a right angle to a second `W` ray. -/
theorem acc_or_two (m l : Fin 3) : (∃ u c', Base x u (c m l) c' ∧ L u = .A ∧ L c' = .C) ∨ ∃ n, n ≠ m ∧ ⟪x (w n), x (c m l)⟫_ℝ = 0 := by
  classical
  have R := G.rep; have S := G.signs
  have sym := fun {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) => R.symm' h
  by_contra no
  push Not at no
  obtain ⟨no1, no2⟩ := no
  obtain ⟨n, i, o, nm, ln, il, io, lo, on, om, cov⟩ : ∃ n i o : Fin 3, n ≠ m ∧ (l = m ∨ l = n) ∧ i ≠ l ∧ i ≠ o ∧ l ≠ o ∧ o ≠ n ∧ o ≠ m ∧ ∀ r, r = m ∨ r = n ∨ r = o := split3 m l
  have cov' : ∀ j : Fin 3, j ≠ i → j = l ∨ j = o := two3 i l o il io lo
  have tl : tau (w m) l ≠ tau (w n) l := by
    rw [T.tau, T.tau]; rcases ln with rfl | rfl
    · rw [if_pos rfl, if_neg nm]; cases star l <;> simp
    · rw [if_neg (Ne.symm nm), if_pos rfl]; cases star l <;> simp
  have tno : tau (w n) o = tau (w m) o := by rw [T.tau, T.tau, if_neg (Ne.symm on), if_neg (Ne.symm om)]
  let K : V → Prop := fun v => L v = .C ∧ v ≠ c m l ∧ ((idx v = l ∧ sgn v = sgn (c m l)) ∨ (idx v = o ∧ sgn v = tau (w m) o))
  have Ksame : ∀ {v v'}, K v → K v' → idx v = idx v' → sgn v = sgn v' := fun {v v'} k k' e => by
    rcases k.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases k'.2.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    exacts [h2.trans h4.symm, (lo (h1.symm.trans (e.trans h3))).elim, (lo (h3.symm.trans (e.symm.trans h1))).elim, h2.trans h4.symm]
  have tog : ∀ {p q r : Bool}, p ≠ q → p ≠ r → q = r := fun {p q r} => by cases p <;> cases q <;> cases r <;> simp
  obtain ⟨u, b, b', d, d', B, lu, lb, lb', -, h1, h2, s1, s2⟩ := first_test G i K (fun v => Row x L (w o) v)
    (fun v k => ⟨k.1, by rcases k.2.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exacts [Ne.symm il, Ne.symm io]⟩)
    (fun v v' h k k' => by obtain ⟨e, s⟩ := S.cc v v' k.1 k'.1 h; exact s (Ksame k k' e))
    (fun u v v' B lu lv lv' ni => by
      have e := S.ac u v lu lv B.uv
      obtain ⟨e', s⟩ := S.cc v v' lv lv' B.vw
      have v1 : v ≠ c m l := fun k => no1 u v' (k ▸ B) lu lv'
      have v2 : v' ≠ c m l := fun k => no1 u v (k ▸ ⟨B.uw, B.uv, sym B.vw⟩) lu lv
      rcases cov' _ ni with h | h
      · by_cases t : sgn v = sgn (c m l)
        · exact Or.inl ⟨lv, v1, Or.inl ⟨e.symm.trans h, t⟩⟩
        · exact Or.inr ⟨lv', v2, Or.inl ⟨e'.symm.trans (e.symm.trans h), tog s t⟩⟩
      · by_cases t : sgn v = tau (w m) o
        · exact Or.inl ⟨lv, v1, Or.inr ⟨e.symm.trans h, t⟩⟩
        · exact Or.inr ⟨lv', v2, Or.inr ⟨e'.symm.trans (e.symm.trans h), tog s t⟩⟩)
    (fun w d lw ld h => ⟨fun k => k.trans (row_step G lw ld h), fun k => k.trans (row_symm G (row_step G lw ld h))⟩)
    (fun w' v lw' h k => by
      obtain ⟨r, rfl⟩ := T.all w' lw'
      have cw := S.cw v _ k.1 lw' (sym h)
      have cw' := S.cw _ _ (T.lc m l) (T.lw m) (sym (T.wc m l))
      rw [T.ic] at cw'
      rcases cov r with rfl | rfl | rfl
      · rcases k.2.2 with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact (k.2.1 (S.oneC _ _ _ lw' k.1 (T.lc _ _) h (T.wc _ _) (h1.trans (T.ic _ _).symm))).elim
        · rw [h1, h2] at cw; exact (cw rfl).elim
      · rcases k.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at cw; exact (tl (tog cw' cw)).elim
        · rw [h1, h2, tno] at cw; exact (cw rfl).elim
      · exact Relation.ReflTransGen.refl)
    (fun w' v d v' B lw' lv ld ac n lv' h k => by
      obtain ⟨e, s⟩ := S.cd v d lv ld B.vw
      obtain ⟨e', s'⟩ := S.cd v' d lv' ld h
      have ee : idx v = idx v' := e.trans e'.symm
      have ss : sgn v = sgn v' := tog (Ne.symm s) (Ne.symm s')
      have v0 : v = c m l := by_contra fun q => n ⟨lv, q, by rw [ee, ss]; exact k.2.2⟩
      obtain ⟨r, rfl⟩ := T.all w' lw'
      have ro : o = r := T.rowW G (ac.trans (row_symm G (row_step G lw' ld B.uw)))
      exact no2 r (ro ▸ om) (v0 ▸ B.uv))
  exact col_once R G.rat G.four lb lb' s1.1 s2.1 B.vw h1 h2 ((row_symm G s1.2.1).trans s2.2.1)

/-- **Section 2, formula (1)**: for different `i, j, k` there is a base `ABB` with `A` of index `j` whose `B` rays are at right angles to the `D` neighbour of index `i` of `w k`, and to the one of
index `k` of `w i`. -/
theorem blocked {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : ∃ u b b' d d', Base x u b b' ∧ L u = .A ∧ L b = .B ∧ L b' = .B ∧ L d = .D ∧ L d' = .D ∧ idx u = j ∧
    ⟪x b, x d⟫_ℝ = 0 ∧ ⟪x b', x d'⟫_ℝ = 0 ∧ ⟪x (w k), x d⟫_ℝ = 0 ∧ idx d = i ∧ ⟪x (w i), x d'⟫_ℝ = 0 ∧ idx d' = k := by
  have R := G.rep; have S := G.signs
  have sym := fun {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) => R.symm' h
  have tog : ∀ {p q r : Bool}, p ≠ q → p ≠ r → q = r := fun {p q r} => by cases p <;> cases q <;> cases r <;> simp
  have cov : ∀ r, r = i ∨ r = j ∨ r = k := cov3 i j k ij ik jk
  let K : V → Prop := fun v => L v = .C ∧ idx v ≠ i ∧ sgn v = tau (w j) (idx v)
  let Act : V → Prop := fun v => Row x L (w i) v ∨ Row x L (w k) v
  obtain ⟨u, b, b', e, e', B, lu, lb, lb', ui, h1, h2, s1, s2⟩ := first_test G i K Act (fun v k => ⟨k.1, k.2.1⟩)
    (fun v v' h k k' => by obtain ⟨e, s⟩ := S.cc v v' k.1 k'.1 h; exact s (k.2.2.trans ((congrArg _ e).trans k'.2.2.symm)))
    (fun u v v' B lu lv lv' ni => by
      have e := S.ac u v lu lv B.uv
      obtain ⟨e', s⟩ := S.cc v v' lv lv' B.vw
      by_cases t : sgn v = tau (w j) (idx v)
      · exact Or.inl ⟨lv, e ▸ ni, t⟩
      · exact Or.inr ⟨lv', e' ▸ e ▸ ni, by rw [← e']; exact tog s t⟩)
    (fun w d lw ld h => ⟨fun k => k.imp (fun k => k.trans (row_step G lw ld h)) fun k => k.trans (row_step G lw ld h),
      fun k => k.imp (fun k => k.trans (row_symm G (row_step G lw ld h))) fun k => k.trans (row_symm G (row_step G lw ld h))⟩)
    (fun w' v lw' h k => by
      obtain ⟨r, rfl⟩ := T.all w' lw'
      rcases cov r with rfl | rfl | rfl
      · exact Or.inl Relation.ReflTransGen.refl
      · exact (S.cw v _ k.1 lw' (sym h) k.2.2).elim
      · exact Or.inr Relation.ReflTransGen.refl)
    (fun w' v d v' B lw' lv ld ac n lv' h k => by
      obtain ⟨e, s⟩ := S.cd v d lv ld B.vw
      obtain ⟨e', s'⟩ := S.cd v' d lv' ld h
      have ee : idx v = idx v' := e.trans e'.symm
      have ss : sgn v = sgn v' := tog (Ne.symm s) (Ne.symm s')
      exact n ⟨lv, ee ▸ k.2.1, by rw [ss, ee]; exact k.2.2⟩)
  -- what a selected `D` ray looks like
  have look : ∀ {e}, Sel x L K Act e → ∃ r, (r = i ∨ r = k) ∧ ⟪x (w r), x e⟫_ℝ = 0 ∧ Row x L (w r) e ∧ (idx e = i ∨ (idx e = k ∧ r = i)) := fun {e} ⟨le, ac, w', v, B, lw', lv, n⟩ => by
    obtain ⟨r, rfl⟩ := T.all w' lw'
    have st := row_step G lw' le B.uw
    have hr : r = i ∨ r = k := ac.imp (fun h => (T.rowW G (h.trans (row_symm G st))).symm) fun h => (T.rowW G (h.trans (row_symm G st))).symm
    refine ⟨r, hr, B.uw, st, ?_⟩
    have ev := (S.cd v e lv le B.vw).1
    by_cases h : idx e = i
    · exact Or.inl h
    have cw := S.cw v _ lv lw' (sym B.uv)
    have nk : sgn v ≠ tau (w j) (idx v) := fun t => n ⟨lv, ev ▸ h, t⟩
    have ti : tau (w r) (idx v) = tau (w j) (idx v) := tog cw nk
    rw [T.tau, T.tau] at ti
    rcases cov (idx v) with q | q | q
    · exact (h (ev.symm.trans q)).elim
    · rw [q, if_pos rfl, if_neg (by rcases hr with rfl | rfl; exacts [ij, Ne.symm jk])] at ti
      revert ti; cases star j <;> simp
    · right; refine ⟨ev.symm.trans q, hr.resolve_right fun rk => ?_⟩
      rw [q, rk, if_pos rfl, if_neg jk] at ti
      revert ti; cases star k <;> simp
  have bb := S.ab b b' (Or.inr lb) (Or.inr lb') B.vw
  rw [S.bd b e lb s1.1 h1, S.bd b' e' lb' s2.1 h2] at bb
  have uu : ∀ {e}, idx e = k → (idx u ≠ idx e) → idx u = j := fun {e} h n => ((cov (idx u)).resolve_left ui).resolve_right (h ▸ n)
  have ub := S.ab u b (Or.inl lu) (Or.inr lb) B.uv
  have ub' := S.ab u b' (Or.inl lu) (Or.inr lb') B.uw
  rw [S.bd b e lb s1.1 h1] at ub; rw [S.bd b' e' lb' s2.1 h2] at ub'
  obtain ⟨r, hr, o1, t1, z1⟩ := look s1
  obtain ⟨r', hr', o2, t2, z2⟩ := look s2
  have rr : r ≠ r' := fun q => by
    subst q; exact col_once R G.rat G.four lb lb' s1.1 s2.1 B.vw h1 h2 ((row_symm G t1).trans t2)
  rcases z1 with z1 | ⟨z1, r1⟩
  · rcases z2 with z2 | ⟨z2, r2⟩
    · exact (bb (z1.trans z2.symm)).elim
    · have r1 : r = k := hr.resolve_left fun q => rr (q.trans r2.symm)
      subst r1; subst r2
      exact ⟨u, b, b', e, e', B, lu, lb, lb', s1.1, s2.1, uu z2 ub', h1, h2, o1, z1, o2, z2⟩
  · rcases z2 with z2 | ⟨z2, r2⟩
    · have r2 : r' = k := hr'.resolve_left fun q => rr (r1.trans q.symm)
      subst r1; subst r2
      exact ⟨u, b', b, e', e, ⟨B.uw, B.uv, sym B.vw⟩, lu, lb', lb, s2.1, s1.1, uu z1 ub, h2, h1, o2, z2, o1, z1⟩
    · exact (bb (z1.trans z2.symm)).elim

omit G T in
/-- Three edges of a bipartite graph with prescribed products of signs: solvable unless two parallel edges disagree. -/
theorem signs_exist {α : Type} (P Q : Fin 3 → α) (r : Fin 3 → Bool) (h : ∀ a b, P a = P b → Q a = Q b → r a = r b) : ∃ f g : α → Bool, ∀ a, (f (P a) ^^ g (Q a)) = r a := by
  classical
  -- one side without equal ends, or with one end on its own
  have half : ∀ (P Q : Fin 3 → α), (∀ a b, P a = P b → Q a = Q b → r a = r b) → (∃ t, ∀ s, s ≠ t → P s ≠ P t) → ∃ f g : α → Bool, ∀ a, (f (P a) ^^ g (Q a)) = r a := fun P Q h ⟨t, ht⟩ => by
    obtain ⟨a, b, ta, tb, ab, cov⟩ := rest3 t
    by_cases e : P a = P b
    · let g : α → Bool := fun v => if v = Q a then r a else r b
      refine ⟨fun v => if v = P t then r t ^^ g (Q t) else false, g, fun s => ?_⟩
      have ga : g (Q a) = r a := if_pos rfl
      have gb : g (Q b) = r b := by
        by_cases q : Q b = Q a
        · rw [q, ga, h a b e q.symm]
        · exact if_neg q
      rcases cov s with rfl | rfl | rfl
      · beta_reduce; rw [if_pos rfl]; cases r s <;> cases g (Q s) <;> rfl
      · beta_reduce; rw [if_neg (ht _ (Ne.symm ta)), ga]; simp
      · beta_reduce; rw [if_neg (ht _ (Ne.symm tb)), gb]; simp
    · have inj : Function.Injective P := fun u v uv => by
        rcases cov u with rfl | rfl | rfl <;> rcases cov v with rfl | rfl | rfl
        exacts [rfl, (ht _ (Ne.symm ta) uv.symm).elim, (ht _ (Ne.symm tb) uv.symm).elim, (ht _ (Ne.symm ta) uv).elim, rfl, (e uv).elim, (ht _ (Ne.symm tb) uv).elim, (e uv.symm).elim, rfl]
      exact ⟨Function.extend P r fun _ => false, fun _ => false, fun a => by rw [inj.extend_apply]; simp⟩
  by_cases h1 : ∃ t, ∀ s, s ≠ t → P s ≠ P t
  · exact half P Q h h1
  by_cases h2 : ∃ t, ∀ s, s ≠ t → Q s ≠ Q t
  · obtain ⟨f, g, k⟩ := half Q P (fun a b p q => h a b q p) h2
    exact ⟨g, f, fun a => by rw [Bool.xor_comm]; exact k a⟩
  -- otherwise all ends are equal
  have const : ∀ P : Fin 3 → α, (¬∃ t, ∀ s, s ≠ t → P s ≠ P t) → ∀ a, P a = P 0 := fun P n => by
    push Not at n
    have c3 : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide
    have h1 : P 1 = P 0 := by
      by_contra k
      obtain ⟨s, sn, e⟩ := n 1
      rcases c3 s with rfl | rfl | rfl
      · exact k e.symm
      · exact sn rfl
      · obtain ⟨t, tn, e'⟩ := n 0
        rcases c3 t with rfl | rfl | rfl
        exacts [tn rfl, k e', k (e.symm.trans e')]
    have h2 : P 2 = P 0 := by
      obtain ⟨s, sn, e⟩ := n 2
      rcases c3 s with rfl | rfl | rfl
      exacts [e.symm, e.symm.trans h1, (sn rfl).elim]
    intro a
    rcases c3 a with rfl | rfl | rfl
    exacts [rfl, h1, h2]
  exact ⟨fun _ => false, fun _ => r 0, fun a => by simp [h a 0 (const P h1 a) (const Q h2 a)]⟩

/-- **Section 3**: each `w i` shares a `C` neighbour with another `w l`, at the third index. -/
theorem shared (i : Fin 3) : ∃ l, l ≠ i ∧ ∀ t, t ≠ i → t ≠ l → c i t = c l t := by
  classical
  have R := G.rep; have S := G.signs
  have hx := R.crit.1.isRays
  have sym := fun {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) => R.symm' h
  have ne : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → u ≠ v := fun {u v} h => (frame_with hx h).1
  have tog : ∀ {p q r : Bool}, p ≠ q → p ≠ r → q = r := fun {p q r} => by cases p <;> cases q <;> cases r <;> simp
  obtain ⟨j, k, ij, ik, jk, cov⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ r, r = i ∨ r = j ∨ r = k := rest3 i
  let C : V → V → Prop := Link x (fun v => L v = .C)
  have Cs : ∀ {u v}, C u v → C v u := fun h => link_symm R h
  have Ci : ∀ {u v}, C u v → idx u = idx v := fun h => by
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (S.cc _ _ h.2.1 h.2.2 h.1).1
  by_cases par : ∃ l, l ≠ i ∧ C (c i j) (c l j) ∧ C (c i k) (c l k)
  · obtain ⟨l, li, h1, h2⟩ := par
    refine ⟨l, li, fun t ti tl => ?_⟩
    have h : C (c i t) (c l t) := by rcases cov t with rfl | rfl | rfl; exacts [(ti rfl).elim, h1, h2]
    by_contra n
    have s1 := c_sgn G T i t; have s2 := c_sgn G T l t
    rw [if_neg (Ne.symm ti)] at s1; rw [if_neg (Ne.symm tl)] at s2
    have three : ∀ r : Fin 3, r = i ∨ r = l ∨ r = t := cov3 i l t (Ne.symm li) (Ne.symm ti) (Ne.symm tl)
    -- each of the two touches one `W` only
    have sole : ∀ {m m'}, (m = i ∧ m' = l ∨ m = l ∧ m' = i) → c m t ≠ c m' t → ∀ r, ⟪x (w r), x (c m t)⟫_ℝ = 0 → r = m := fun {m m'} hm nn r o => by
      have sm : sgn (c m t) = star t := by rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [s1, s2]
      have cw := S.cw _ _ (T.lc m t) (T.lw r) (sym o)
      rw [T.ic, sm, T.tau] at cw
      have rt : r ≠ t := fun e => by rw [if_pos e] at cw; exact cw rfl
      have rm' : r ≠ m' := fun e => nn (S.oneC _ _ _ (T.lw r) (T.lc _ _) (T.lc _ _) o (by rw [e]; exact T.wc _ _) (by rw [T.ic, T.ic]))
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases three r with e | e | e
      exacts [e, (rm' e).elim, (rt e).elim, (rm' e).elim, e, (rt e).elim]
    obtain ⟨u, v, B, lu, lv⟩ := (acc_or_two G T i t).resolve_right fun ⟨r, r1, r2⟩ => r1 (sole (Or.inl ⟨rfl, rfl⟩) n r r2)
    obtain ⟨u', v', B', lu', lv'⟩ := (acc_or_two G T l t).resolve_right fun ⟨r, r1, r2⟩ => r1 (sole (Or.inr ⟨rfl, rfl⟩) (Ne.symm n) r r2)
    obtain ⟨q, hq, qa, q5, TT⟩ := R.turns G.rat G.four
    obtain ⟨O, hO⟩ := exists_over Nat.prime_three
    obtain ⟨P, hP⟩ := exists_over hq
    have SS := (TT O P hO hP).sides hx
    obtain ⟨F, f1, f2, f3⟩ := frame_of_triangle (x := x) ⟨ne B.uv, B.uv⟩ ⟨ne B.uw, B.uw⟩ ⟨ne B.vw, B.vw⟩
    obtain ⟨F', g1, g2, g3⟩ := frame_of_triangle (x := x) ⟨ne B'.uv, B'.uv⟩ ⟨ne B'.uw, B'.uw⟩ ⟨ne B'.vw, B'.vw⟩
    have sA : ∀ v, L v = .A → TwoForests.side L v = true := fun v h => side_true.2 (Or.inl h)
    have sC : ∀ v, L v = .C → TwoForests.side L v = false := fun v h => side_false.2 (Or.inr h)
    have e := SS.one F F' ((adj_side (sA _ lu) f1).symm.reachable.trans (((G.con _ _ lu lu').reach hx sA).trans (adj_side (mem := inFrame x) (sA _ lu') g1).reachable))
      ((adj_side (sC _ (T.lc i t)) f2).symm.reachable.trans ((h.reach hx sC).trans (adj_side (mem := inFrame x) (sC _ (T.lc l t)) g2).reachable))
    subst e
    have o : ⟪x (c i t), x (c l t)⟫_ℝ = 0 := (Frame.adj _ f2 g2 n).2
    exact (S.cc _ _ (T.lc _ _) (T.lc _ _) o).2 (s1.trans s2.symm)
  · exfalso
    push Not at par
    let st : Setoid V := ⟨C, fun _ => Relation.ReflTransGen.refl, Cs, fun h k => h.trans k⟩
    obtain ⟨f, g, fg⟩ := signs_exist (fun r => (Quotient.mk st (c r j))) (fun r => (Quotient.mk st (c r k))) (fun r => !tau (w r) i) fun r s h1 h2 => by
      have h1 : C (c r j) (c s j) := Quotient.exact h1
      have h2 : C (c r k) (c s k) := Quotient.exact h2
      by_cases rs : r = s
      · rw [rs]
      by_cases ri : r = i
      · subst ri; exact (par s (Ne.symm rs) h1 h2).elim
      by_cases si : s = i
      · subst si; exact (par r rs (Cs h1) (Cs h2)).elim
      rw [T.tau, T.tau, if_neg ri, if_neg si]
    let χ : V → Bool := fun v => if idx v = j then f (Quotient.mk st v) else g (Quotient.mk st v)
    have χC : ∀ {u v}, C u v → χ u = χ v := fun {u v} h => by
      have : Quotient.mk st u = Quotient.mk st v := Quotient.sound h
      change (if idx u = j then f (Quotient.mk st u) else g (Quotient.mk st u)) = if idx v = j then f (Quotient.mk st v) else g (Quotient.mk st v)
      rw [this, Ci h]
    have prod : ∀ r, (tau (w r) j ^^ tau (w r) k) = !tau (w r) i := fun r => by
      have := S.prod (w r) (T.lw r)
      have all : ∀ (q : Fin 3 → Bool) (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k → (q 0 ^^ q 1 ^^ q 2) = true → (q j ^^ q k) = !q i := by decide
      exact all _ i j k ij ik jk this
    have key : ∀ r, (sgn (c r j) = χ (c r j) ↔ sgn (c r k) = χ (c r k)) := fun r => by
      have a := S.cw _ _ (T.lc r j) (T.lw r) (sym (T.wc r j))
      have b := S.cw _ _ (T.lc r k) (T.lw r) (sym (T.wc r k))
      have e1 : χ (c r j) = f (Quotient.mk st (c r j)) := if_pos (T.ic r j)
      have e2 : χ (c r k) = g (Quotient.mk st (c r k)) := if_neg (by rw [T.ic]; exact Ne.symm jk)
      have p := prod r; have q := fg r
      rw [T.ic] at a b
      rw [e1, e2]
      beta_reduce at q
      rw [← p] at q
      revert a b q; generalize f _ = f0; generalize g _ = g0
      cases sgn (c r j) <;> cases sgn (c r k) <;> cases tau (w r) j <;> cases tau (w r) k <;> cases f0 <;> cases g0 <;> simp
    have isC : ∀ {r v}, L v = .C → ⟪x (w r), x v⟫_ℝ = 0 → idx v ≠ i → v = c r j ∨ v = c r k := fun {r v} lv o n => by
      rcases cov (idx v) with e | e | e
      · exact (n e).elim
      · exact Or.inl (S.oneC _ _ _ (T.lw r) lv (T.lc _ _) o (T.wc _ _) (e.trans (T.ic _ _).symm))
      · exact Or.inr (S.oneC _ _ _ (T.lw r) lv (T.lc _ _) o (T.wc _ _) (e.trans (T.ic _ _).symm))
    refine second_test G i (fun v => L v = .C ∧ idx v ≠ i ∧ sgn v = χ v) (fun v k => ⟨k.1, k.2.1⟩) (fun v v' h k k' => ?_) (fun u v v' B lu lv lv' n => ?_) (fun d w1 w2 ld l1 l2 o1 o2 => ?_)
      fun w1 v v' l1 lv lv' o o' n n' k => ⟨lv', n', ?_⟩
    · have e := χC (Relation.ReflTransGen.single ⟨h, k.1, k'.1⟩ : C v v')
      exact (S.cc v v' k.1 k'.1 h).2 (k.2.2.trans (e.trans k'.2.2.symm))
    · have e := χC (Relation.ReflTransGen.single ⟨B.vw, lv, lv'⟩ : C v v')
      have i1 := S.ac u v lu lv B.uv
      obtain ⟨i2, s⟩ := S.cc v v' lv lv' B.vw
      by_cases t : sgn v = χ v
      · exact Or.inl ⟨lv, i1 ▸ n, t⟩
      · exact Or.inr ⟨lv', i2 ▸ i1 ▸ n, by rw [← e]; exact tog s t⟩
    · obtain ⟨r, rfl⟩ := T.all w1 l1
      obtain ⟨s, rfl⟩ := T.all w2 l2
      rw [T.rowW G ((row_step G l1 ld o1).trans (row_symm G (row_step G l2 ld o2)))]
    · obtain ⟨r, rfl⟩ := T.all w1 l1
      have k := k.2.2
      rcases isC lv o n with rfl | rfl <;> rcases isC lv' o' n' with rfl | rfl
      exacts [k, (key r).1 k, (key r).2 k, k]

/-- **The three `W` rays are in one component of `C, W`.** -/
theorem one_component (m n : Fin 3) : Link x (fun v => L v = .C ∨ L v = .W) (w m) (w n) := by
  have R := G.rep
  have sym := fun {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) => R.symm' h
  let C := Link x (fun v => L v = .C ∨ L v = .W)
  have st : ∀ i, ∃ l, l ≠ i ∧ C (w i) (w l) := fun i => by
    obtain ⟨l, li, h⟩ := shared G T i
    obtain ⟨t, t1, t2⟩ := third_ne i l
    have o := T.wc l t
    rw [← h t t1 t2] at o
    exact ⟨l, li, (Relation.ReflTransGen.single ⟨T.wc i t, Or.inr (T.lw i), Or.inl (T.lc i t)⟩).tail ⟨sym o, Or.inl (T.lc i t), Or.inr (T.lw l)⟩⟩
  have Cs : ∀ {u v}, C u v → C v u := fun h => link_symm R h
  by_cases mn : m = n
  · rw [mn]; exact Relation.ReflTransGen.refl
  obtain ⟨o, om, on⟩ := third_ne m n
  have cov : ∀ r, r = m ∨ r = n ∨ r = o := cov3 m n o mn (Ne.symm om) (Ne.symm on)
  obtain ⟨l1, h1, k1⟩ := st m
  rcases cov l1 with e | e | e
  · exact (h1 e).elim
  · rw [← e]; exact k1
  · obtain ⟨l2, h2, k2⟩ := st n
    rw [e] at k1
    rcases cov l2 with e' | e' | e'
    · rw [← e']; exact Cs k2
    · exact (h2 e').elim
    · rw [e'] at k2; exact k1.trans (Cs k2)

end
end FourBodyDiagonals
