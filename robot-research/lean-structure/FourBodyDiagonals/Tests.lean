import FourBodyDiagonals.Signs

/-!
# Two labelling tests (081k, sections 1 and 3)
-/

open scoped InnerProductSpace
open Matrix IntegralTurns SimpleGraph TriangleRules BowTies FrameRings DyadicAngles FiveLabels PrimeClearing TwoForests RankFourTable ConnectedUnits ComponentsAtThree

namespace FourBodyDiagonals

variable {V : Type} {x : V → E}

/-- Three rays of a base. -/
structure Base (x : V → E) (u v w : V) : Prop where
  uv : ⟪x u, x v⟫_ℝ = 0
  uw : ⟪x u, x w⟫_ℝ = 0
  vw : ⟪x v, x w⟫_ℝ = 0

section
variable {a : ℕ} {L : V → Lab} {y : V → Fin 3 → ℚ} (R : Rep x a L y)
include R

theorem bbb {u v w : V} (B : Base x u v w) (lu : L u = .B) (lv : L v = .B) (lw : L w = .B) : False := by
  have sq := base_square (y u) (y v) (y w) ((R.orth _ _).2 B.uv) ((R.orth _ _).2 B.uw) ((R.orth _ _).2 B.vw)
  rw [R.len, R.len, R.len, lu, lv, lw] at sq
  simp only [val] at sq
  have a0 : (a : ℚ) ≠ 0 := by exact_mod_cast R.sqa.ne_zero
  obtain ⟨D, sq⟩ : ∃ D : ℚ, D ^ 2 = _ := ⟨_, sq⟩
  have : IsSquare ((a : ℕ) : ℚ) := ⟨D / a, by rw [div_mul_div_comm, eq_div_iff (mul_ne_zero a0 a0), ← _root_.sq D, sq]; ring⟩
  rw [Rat.isSquare_natCast_iff] at this
  obtain ⟨m, hm⟩ := this
  have a5 := R.a5
  have : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
  have a8 : a % 8 = 5 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> rw [hm, Nat.mul_mod, h] at a8 <;> norm_num at a8

theorem ccc {u v w : V} (B : Base x u v w) (lu : L u = .C) (lv : L v = .C) (lw : L w = .C) : False := by
  have hx := R.crit.1.isRays
  have ne : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → u ≠ v := fun {u v} h => (frame_with hx h).1
  obtain ⟨F, hu, hv, hw⟩ := frame_of_triangle (x := x) ⟨ne B.uv, B.uv⟩ ⟨ne B.uw, B.uw⟩ ⟨ne B.vw, B.vw⟩
  exact two_cw R hx hu hv hw (ne B.uv) (ne B.uw) (ne B.vw) (cw_iff.2 (Or.inl lu)) (cw_iff.2 (Or.inl lv)) (cw_iff.2 (Or.inl lw))

/-- **The base types** `AAA`, `ABB`, `ACC`, `WCD`: enough to check these. -/
theorem bases_ok {g : V → Prop} (aaa : ∀ u v w, Base x u v w → L u = .A → L v = .A → L w = .A → g u ∨ g v ∨ g w) (abb : ∀ u v w, Base x u v w → L u = .A → L v = .B → L w = .B → g u ∨ g v ∨ g w)
    (acc : ∀ u v w, Base x u v w → L u = .A → L v = .C → L w = .C → g u ∨ g v ∨ g w) (wcd : ∀ u v w, Base x u v w → L u = .W → L v = .C → L w = .D → g u ∨ g v ∨ g w) {u v w : V} (B : Base x u v w) : g u ∨ g v ∨ g w := by
  have sym := fun {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) => R.symm' h
  have uv := B.uv; have uw := B.uw; have vw := B.vw
  have t1 := R.types u v uv; have t2 := R.types u w uw; have t3 := R.types v w vw
  have B1 : Base x v u w := ⟨sym uv, vw, uw⟩
  have B2 : Base x v w u := ⟨vw, sym uv, sym uw⟩
  have B3 : Base x w u v := ⟨sym uw, sym vw, uv⟩
  have B4 : Base x w v u := ⟨sym vw, sym uw, sym uv⟩
  have B5 : Base x u w v := ⟨uw, uv, sym vw⟩
  have r1 : g v ∨ g u ∨ g w → g u ∨ g v ∨ g w := fun h => by rcases h with h | h | h <;> simp only [h, true_or, or_true]
  have r2 : g v ∨ g w ∨ g u → g u ∨ g v ∨ g w := fun h => by rcases h with h | h | h <;> simp only [h, true_or, or_true]
  have r3 : g w ∨ g u ∨ g v → g u ∨ g v ∨ g w := fun h => by rcases h with h | h | h <;> simp only [h, true_or, or_true]
  have r4 : g w ∨ g v ∨ g u → g u ∨ g v ∨ g w := fun h => by rcases h with h | h | h <;> simp only [h, true_or, or_true]
  have r5 : g u ∨ g w ∨ g v → g u ∨ g v ∨ g w := fun h => by rcases h with h | h | h <;> simp only [h, true_or, or_true]
  have W : ∀ {u v w}, Base x u v w → L u = .W → g u ∨ g v ∨ g w := fun {u v w} B l => by
    rcases R.base_W B.uv B.uw B.vw l with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact wcd _ _ _ B l h h'
    · have := wcd _ _ _ ⟨B.uw, B.uv, sym B.vw⟩ l h' h; rcases this with h | h | h <;> simp only [h, true_or, or_true]
  have D : ∀ {u v w}, Base x u v w → L u = .D → g u ∨ g v ∨ g w := fun {u v w} B l => by
    rcases R.base_D B.uv B.uw B.vw l with ⟨h, h'⟩ | ⟨h, h'⟩
    · have := W ⟨sym B.uv, B.vw, B.uw⟩ h; rcases this with h | h | h <;> simp only [h, true_or, or_true]
    · have := W ⟨sym B.uw, sym B.vw, B.uv⟩ h'; rcases this with h | h | h <;> simp only [h, true_or, or_true]
  cases lu : L u <;> cases lv : L v <;> cases lw : L w
  all_goals first
    | exact W B lu
    | exact r1 (W B1 lv)
    | exact r3 (W B3 lw)
    | exact D B lu
    | exact r1 (D B1 lv)
    | exact r3 (D B3 lw)
    | exact aaa _ _ _ B lu lv lw
    | exact abb _ _ _ B lu lv lw
    | exact r1 (abb _ _ _ B1 lv lu lw)
    | exact r3 (abb _ _ _ B3 lw lu lv)
    | exact acc _ _ _ B lu lv lw
    | exact r1 (acc _ _ _ B1 lv lu lw)
    | exact r3 (acc _ _ _ B3 lw lu lv)
    | exact (bbb R B lu lv lw).elim
    | exact (ccc R B lu lv lw).elim
    | exact (R.aac u v w uv uw vw lu lv lw).elim
    | exact (R.aac u w v uw uv (sym vw) lu lw lv).elim
    | exact (R.aac v w u vw (sym uv) (sym uw) lv lw lu).elim
    | exact (R.aab uv uw vw lu lv lw).elim
    | exact (R.aab uw uv (sym vw) lu lw lv).elim
    | exact (R.aab vw (sym uv) (sym uw) lv lw lu).elim
    | (simp [lu, lv, lw] at t1 t2 t3)

/-- The pairs of labels at a right angle. -/
theorem pairs_ok {g : V → Prop} (aa : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → L u = .A → L v = .A → g u → g v → False) (ab : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → L u = .A → L v = .B → g u → g v → False)
    (bb : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → L u = .B → L v = .B → g u → g v → False) (ac : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → L u = .A → L v = .C → g u → g v → False)
    (cc : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → L u = .C → L v = .C → g u → g v → False) (bd : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → L u = .B → L v = .D → g u → g v → False)
    (cd : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → L u = .C → L v = .D → g u → g v → False) (cw : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → L u = .C → L v = .W → g u → g v → False)
    (dw : ∀ u v, ⟪x u, x v⟫_ℝ = 0 → L u = .D → L v = .W → g u → g v → False) (u v : V) (h : ⟪x u, x v⟫_ℝ = 0) : ¬(g u ∧ g v) := by
  rintro ⟨k, l⟩
  have h' := R.symm' h
  have t1 := R.types u v h; have t2 := R.types v u h'
  cases lu : L u <;> cases lv : L v
  all_goals first
    | exact aa _ _ h lu lv k l | exact ab _ _ h lu lv k l | exact ab _ _ h' lv lu l k | exact bb _ _ h lu lv k l | exact ac _ _ h lu lv k l | exact ac _ _ h' lv lu l k
    | exact cc _ _ h lu lv k l | exact bd _ _ h lu lv k l | exact bd _ _ h' lv lu l k | exact cd _ _ h lu lv k l | exact cd _ _ h' lv lu l k | exact cw _ _ h lu lv k l
    | exact cw _ _ h' lv lu l k | exact dw _ _ h lu lv k l | exact dw _ _ h' lv lu l k
    | (simp [lu, lv] at t1 t2)

/-- **The `B` columns are disjoint pairs, each in one base `ABB`** (by 081h, `A` connected): the base of `b`, and its `A` and `B` neighbours are in this base. -/
theorem column (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4) (con : ∀ u v, L u = .A → L v = .A → Link x (fun v => L v = .A) u v) {b : V} (lb : L b = .B) :
    ∃ u m, Base x u b m ∧ L u = .A ∧ L m = .B ∧ (∀ v, L v = .A → ⟪x b, x v⟫_ℝ = 0 → v = u) ∧ ∀ v, L v = .B → ⟪x b, x v⟫_ℝ = 0 → v = m := by
  have hx := R.crit.1.isRays
  have sym := fun {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) => R.symm' h
  have ne : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → u ≠ v := fun {u v} h => (frame_with hx h).1
  have adj : ∀ {F : Frame (orthGraph x)} {u v}, u ∈ F → v ∈ F → u ≠ v → ⟪x u, x v⟫_ℝ = 0 := fun h k ne => (Frame.adj _ h k ne).2
  obtain ⟨q, hq, qa, q5, T⟩ := R.turns hr h4
  obtain ⟨O, hO⟩ := exists_over Nat.prime_three
  obtain ⟨P, hP⟩ := exists_over hq
  have S := (T O P hO hP).sides hx
  have base : ∀ {b}, L b = .B → ∃ u m, Base x u b m ∧ L u = .A ∧ L m = .B := fun {b} lb => by
    obtain ⟨s, t, h1, h2, h3⟩ := R.crit.tight.base b
    have B : Base x b s t := ⟨h1, h2, h3⟩
    have t1 := R.types b s h1; have t1' := R.types s b (sym h1); have t2 := R.types b t h2; have t2' := R.types t b (sym h2)
    have nW : ∀ {s}, ⟪x b, x s⟫_ℝ = 0 → L s ≠ .W := fun {s} h l => by have := (R.types s b (sym h)).2.2.1 l; rw [lb] at this; simp at this
    have nC : ∀ {s}, ⟪x b, x s⟫_ℝ = 0 → L s ≠ .C := fun {s} h => (R.types b s h).2.2.2.1 lb
    have nD : ∀ {s t}, Base x b s t → L s ≠ .D := fun {s t} B l => by
      rcases R.base_D (sym B.uv) B.vw B.uw l with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [lb] at h <;> cases h
    have B' : Base x b t s := ⟨h2, h1, sym h3⟩
    cases ls : L s with
    | C => exact (nC h1 ls).elim
    | W => exact (nW h1 ls).elim
    | D => exact (nD B ls).elim
    | A => cases lt : L t with
      | C => exact (nC h2 lt).elim
      | W => exact (nW h2 lt).elim
      | D => exact (nD B' lt).elim
      | A => exact (R.aab h3 (sym h1) (sym h2) ls lt lb).elim
      | B => exact ⟨s, t, ⟨sym h1, h3, h2⟩, ls, lt⟩
    | B => cases lt : L t with
      | C => exact (nC h2 lt).elim
      | W => exact (nW h2 lt).elim
      | D => exact (nD B' lt).elim
      | A => exact ⟨t, s, ⟨sym h2, sym h3, h1⟩, lt, ls⟩
      | B => exact (bbb R B lb ls lt).elim
  have sA : ∀ v, L v = .A → TwoForests.side L v = true := fun v h => side_true.2 (Or.inl h)
  have sB : ∀ v, L v = .B → TwoForests.side L v = false := fun v h => side_false.2 (Or.inl h)
  have row : ∀ {u v} {F G : Frame (orthGraph x)}, L u = .A → L v = .A → u ∈ F → v ∈ G → (sideGraph (inFrame x) (TwoForests.side L) true).Reachable (.inr F) (.inr G) := fun {u v F G} lu lv h k =>
    (adj_side (sA _ lu) h).symm.reachable.trans (((con _ _ lu lv).reach hx sA).trans (adj_side (mem := inFrame x) (sA _ lv) k).reachable)
  have col : ∀ {u v} {F G : Frame (orthGraph x)}, L u = .B → L v = .B → (u = v ∨ ⟪x u, x v⟫_ℝ = 0) → u ∈ F → v ∈ G → (sideGraph (inFrame x) (TwoForests.side L) false).Reachable (.inr F) (.inr G) := fun {u v F G} lu lv e h k => by
    have l : Link x (fun v => L v = .B) u v := by
      rcases e with rfl | e
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨e, lu, lv⟩
    exact (adj_side (sB _ lu) h).symm.reachable.trans ((l.reach hx sB).trans (adj_side (mem := inFrame x) (sB _ lv) k).reachable)
  obtain ⟨u, m, B, lu, lm⟩ := base lb
  obtain ⟨F, hu, hb, hm⟩ := frame_of_triangle (x := x) ⟨ne B.uv, B.uv⟩ ⟨ne B.uw, B.uw⟩ ⟨ne B.vw, B.vw⟩
  refine ⟨u, m, B, lu, lm, fun v lv bv => ?_, fun v lv bv => ?_⟩
  · obtain ⟨-, G, g1, g2⟩ := frame_with hx bv
    have e := S.one F G (row lu lv hu g2) (col lb lb (Or.inl rfl) hb g1)
    subst e
    by_contra n
    exact R.aab (adj g2 hu n) (sym bv) B.uv lv lu lb
  · obtain ⟨u', m', B', lu', lm'⟩ := base lv
    obtain ⟨G, g1, g2, -⟩ := frame_of_triangle (x := x) ⟨ne B'.uv, B'.uv⟩ ⟨ne B'.uw, B'.uw⟩ ⟨ne B'.vw, B'.vw⟩
    have e := S.one F G (row lu lu' hu g1) (col lb lv (Or.inr bv) hb g2)
    subst e
    by_contra n
    have uv : u ≠ v := fun e => by rw [e, lv] at lu; cases lu
    exact bbb R ⟨bv, B.vw, adj g2 hm n⟩ lb lv lm

/-- **A row of `D, W` meets a `B` column at most once.** -/
theorem col_once (hr : FiveClasses.RationalSquaredCosines x) (h4 : FiveClasses.turnRank x = 4) {b b' d d' : V} (lb : L b = .B) (lb' : L b' = .B) (ld : L d = .D) (ld' : L d' = .D) (bb : ⟪x b, x b'⟫_ℝ = 0)
    (bd : ⟪x b, x d⟫_ℝ = 0) (bd' : ⟪x b', x d'⟫_ℝ = 0) (lk : Link x (fun v => L v = .D ∨ L v = .W) d d') : False := by
  have hx := R.crit.1.isRays
  have sym := fun {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) => R.symm' h
  have ne : ∀ {u v}, ⟪x u, x v⟫_ℝ = 0 → u ≠ v := fun {u v} h => (frame_with hx h).1
  have adj : ∀ {F : Frame (orthGraph x)} {u v}, u ∈ F → v ∈ F → u ≠ v → ⟪x u, x v⟫_ℝ = 0 := fun h k ne => (Frame.adj _ h k ne).2
  obtain ⟨q, hq, qa, q5, T⟩ := R.turns hr h4
  obtain ⟨O, hO⟩ := exists_over Nat.prime_three
  obtain ⟨P, hP⟩ := exists_over hq
  have S := (T O P hO hP).sides hx
  have sB : ∀ v, L v = .B → TwoForests.side L v = false := fun v h => side_false.2 (Or.inl h)
  have sD : ∀ v, L v = .D ∨ L v = .W → TwoForests.side L v = true := fun v h => side_true.2 (Or.inr h)
  obtain ⟨-, F, f1, f2⟩ := frame_with hx bd
  obtain ⟨-, G, g1, g2⟩ := frame_with hx bd'
  have l : Link x (fun v => L v = .B) b b' := Relation.ReflTransGen.single ⟨bb, lb, lb'⟩
  have e := S.one F G ((adj_side (sD _ (Or.inl ld)) f2).symm.reachable.trans ((lk.reach hx sD).trans (adj_side (mem := inFrame x) (sD _ (Or.inl ld')) g2).reachable))
    ((adj_side (sB _ lb) f1).symm.reachable.trans ((l.reach hx sB).trans (adj_side (mem := inFrame x) (sB _ lb') g1).reachable))
  subst e
  rcases R.base_D (sym bd) (adj f2 g1 fun e => by rw [e, lb'] at ld; cases ld) bb ld with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [lb] at h <;> cases h

end

/-- What the tests use. -/
structure Ground (x : V → E) (a : ℕ) (L : V → Lab) (y : V → Fin 3 → ℚ) (idx : V → Fin 3) (sgn : V → Bool) (tau : V → Fin 3 → Bool) : Prop where
  rep : Rep x a L y
  rat : FiveClasses.RationalSquaredCosines x
  four : FiveClasses.turnRank x = 4
  con : ∀ u v, L u = .A → L v = .A → Link x (fun v => L v = .A) u v
  signs : Signs x L y idx sgn tau

section
variable {a : ℕ} {L : V → Lab} {y : V → Fin 3 → ℚ} {idx : V → Fin 3} {sgn : V → Bool} {tau : V → Fin 3 → Bool} (G : Ground x a L y idx sgn tau)
include G

omit G in
theorem three_idx : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → i = l ∨ j = l ∨ k = l := by decide

/-- A selected `D` ray of an active row: the `C` ray of one of its bases `WCD` is not selected. -/
def Sel (x : V → E) (L : V → Lab) (K Act : V → Prop) (d : V) : Prop := L d = .D ∧ Act d ∧ ∃ w c, Base x w c d ∧ L w = .W ∧ L c = .C ∧ ¬K c

/-- **The first test** (section 1): `A` of index `i`; a choice `K` of `C` rays; active rows `Act` of `D, W`.  Then two selected `D` rays block a base `ABB` with unselected `A`. -/
theorem first_test (i : Fin 3) (K Act : V → Prop) (K0 : ∀ c, K c → L c = .C ∧ idx c ≠ i) (Kcc : ∀ c c', ⟪x c, x c'⟫_ℝ = 0 → K c → K c' → False)
    (acc : ∀ u c c', Base x u c c' → L u = .A → L c = .C → L c' = .C → idx u ≠ i → K c ∨ K c') (row : ∀ w d, L w = .W → L d = .D → ⟪x w, x d⟫_ℝ = 0 → (Act w ↔ Act d))
    (actW : ∀ w c, L w = .W → ⟪x w, x c⟫_ℝ = 0 → K c → Act w) (actD : ∀ w c d c', Base x w c d → L w = .W → L c = .C → L d = .D → Act d → ¬K c → L c' = .C → ⟪x c', x d⟫_ℝ = 0 → ¬K c') :
    ∃ u b b' d d', Base x u b b' ∧ L u = .A ∧ L b = .B ∧ L b' = .B ∧ idx u ≠ i ∧ ⟪x b, x d⟫_ℝ = 0 ∧ ⟪x b', x d'⟫_ℝ = 0 ∧ Sel x L K Act d ∧ Sel x L K Act d' := by
  have R := G.rep; have S := G.signs
  have sym := fun {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) => R.symm' h
  by_contra no
  let blk : V → Prop := fun b => ∃ d, Sel x L K Act d ∧ ⟪x b, x d⟫_ℝ = 0
  have nb : ∀ {u b b'}, Base x u b b' → L u = .A → L b = .B → L b' = .B → idx u ≠ i → blk b → blk b' → False := fun {u b b'} B lu lb lb' h ⟨d, h1, h2⟩ ⟨d', k1, k2⟩ =>
    no ⟨u, b, b', d, d', B, lu, lb, lb', h, h2, k2, h1, k1⟩
  let g : V → Prop := fun v => (L v = .A ∧ idx v = i) ∨ (L v = .B ∧ (∃ u, L u = .A ∧ ⟪x v, x u⟫_ℝ = 0 ∧ idx u ≠ i) ∧ ¬blk v ∧ ((∃ m, L m = .B ∧ ⟪x v, x m⟫_ℝ = 0 ∧ blk m) ∨ ∀ m, L m = .B → ⟪x v, x m⟫_ℝ = 0 → idx v < idx m)) ∨
    K v ∨ Sel x L K Act v ∨ (L v = .W ∧ ¬Act v)
  have gA : ∀ {v}, L v = .A → (g v ↔ idx v = i) := fun {v} l => by
    refine ⟨fun h => ?_, fun h => Or.inl ⟨l, h⟩⟩
    rcases h with h | h | h | h | h
    exacts [h.2, absurd h.1 (by rw [l]; decide), absurd (K0 _ h).1 (by rw [l]; decide), absurd h.1 (by rw [l]; decide), absurd h.1 (by rw [l]; decide)]
  have gB : ∀ {v}, L v = .B → (g v ↔ (∃ u, L u = .A ∧ ⟪x v, x u⟫_ℝ = 0 ∧ idx u ≠ i) ∧ ¬blk v ∧ ((∃ m, L m = .B ∧ ⟪x v, x m⟫_ℝ = 0 ∧ blk m) ∨ ∀ m, L m = .B → ⟪x v, x m⟫_ℝ = 0 → idx v < idx m)) := fun {v} l => by
    refine ⟨fun h => ?_, fun h => Or.inr (Or.inl ⟨l, h⟩)⟩
    rcases h with h | h | h | h | h
    exacts [absurd h.1 (by rw [l]; decide), h.2, absurd (K0 _ h).1 (by rw [l]; decide), absurd h.1 (by rw [l]; decide), absurd h.1 (by rw [l]; decide)]
  have gC : ∀ {v}, L v = .C → (g v ↔ K v) := fun {v} l => by
    refine ⟨fun h => ?_, fun h => Or.inr (Or.inr (Or.inl h))⟩
    rcases h with h | h | h | h | h
    exacts [absurd h.1 (by rw [l]; decide), absurd h.1 (by rw [l]; decide), h, absurd h.1 (by rw [l]; decide), absurd h.1 (by rw [l]; decide)]
  have gD : ∀ {v}, L v = .D → (g v ↔ Sel x L K Act v) := fun {v} l => by
    refine ⟨fun h => ?_, fun h => Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    rcases h with h | h | h | h | h
    exacts [absurd h.1 (by rw [l]; decide), absurd h.1 (by rw [l]; decide), absurd (K0 _ h).1 (by rw [l]; decide), h, absurd h.1 (by rw [l]; decide)]
  have gW : ∀ {v}, L v = .W → (g v ↔ ¬Act v) := fun {v} l => by
    refine ⟨fun h => ?_, fun h => Or.inr (Or.inr (Or.inr (Or.inr ⟨l, h⟩)))⟩
    rcases h with h | h | h | h | h
    exacts [absurd h.1 (by rw [l]; decide), absurd h.1 (by rw [l]; decide), absurd (K0 _ h).1 (by rw [l]; decide), absurd h.1 (by rw [l]; decide), h.2]
  refine no_labelling R.crit g (pairs_ok R ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) fun u v w uv uw vw => bases_ok R ?_ ?_ ?_ ?_ ⟨uv, uw, vw⟩
  · intro u v h lu lv k l
    exact S.ab u v (Or.inl lu) (Or.inl lv) h (((gA lu).1 k).trans ((gA lv).1 l).symm)
  · intro u v h lu lv k l
    obtain ⟨⟨u', lu', h', n⟩, -⟩ := (gB lv).1 l
    obtain ⟨u0, m, -, -, -, one, -⟩ := column R G.rat G.four G.con lv
    exact n (((one u' lu' h').trans (one u lu (sym h)).symm) ▸ (gA lu).1 k)
  · intro u v h lu lv k l
    obtain ⟨-, n1, k⟩ := (gB lu).1 k
    obtain ⟨-, n2, l⟩ := (gB lv).1 l
    obtain ⟨-, m, -, -, -, -, one⟩ := column R G.rat G.four G.con lu
    obtain ⟨-, m', -, -, -, -, one'⟩ := column R G.rat G.four G.con lv
    have k := k.resolve_left fun ⟨m1, l1, o1, b1⟩ => n2 (((one m1 l1 o1).trans (one v lv h).symm) ▸ b1)
    have l := l.resolve_left fun ⟨m1, l1, o1, b1⟩ => n1 (((one' m1 l1 o1).trans (one' u lu (sym h)).symm) ▸ b1)
    exact lt_asymm (k v lv h) (l u lu (sym h))
  · intro u v h lu lv k l
    exact (K0 v ((gC lv).1 l)).2 ((S.ac u v lu lv h).symm.trans ((gA lu).1 k))
  · intro u v h lu lv k l
    exact Kcc u v h ((gC lu).1 k) ((gC lv).1 l)
  · intro u v h lu lv k l
    exact ((gB lu).1 k).2.1 ⟨v, (gD lv).1 l, h⟩
  · intro u v h lu lv k l
    obtain ⟨-, ac, w, c, B, lw, lc, nc⟩ := (gD lv).1 l
    exact actD w c v u B lw lc lv ac nc lu h ((gC lu).1 k)
  · intro u v h lu lv k l
    exact (gW lv).1 l (actW v u lv (sym h) ((gC lu).1 k))
  · intro u v h lu lv k l
    exact (gW lv).1 l ((row v u lv lu (sym h)).2 ((gD lu).1 k).2.1)
  · intro u v w B lu lv lw
    rw [gA lu, gA lv, gA lw]
    exact three_idx _ _ _ i (S.ab u v (Or.inl lu) (Or.inl lv) B.uv) (S.ab u w (Or.inl lu) (Or.inl lw) B.uw) (S.ab v w (Or.inl lv) (Or.inl lw) B.vw)
  · intro u b m B lu lb lm
    by_cases h : idx u = i
    · exact Or.inl ((gA lu).2 h)
    right; rw [gB lb, gB lm]
    have e1 : ∃ u, L u = .A ∧ ⟪x b, x u⟫_ℝ = 0 ∧ idx u ≠ i := ⟨u, lu, sym B.uv, h⟩
    have e2 : ∃ u, L u = .A ∧ ⟪x m, x u⟫_ℝ = 0 ∧ idx u ≠ i := ⟨u, lu, sym B.uw, h⟩
    obtain ⟨-, m', -, -, -, -, one⟩ := column R G.rat G.four G.con lb
    obtain ⟨-, b', -, -, -, -, one'⟩ := column R G.rat G.four G.con lm
    by_cases b1 : blk b
    · exact Or.inr ⟨e2, fun k => nb B lu lb lm h b1 k, Or.inl ⟨b, lb, sym B.vw, b1⟩⟩
    by_cases b2 : blk m
    · exact Or.inl ⟨e1, b1, Or.inl ⟨m, lm, B.vw, b2⟩⟩
    rcases lt_or_gt_of_ne (S.ab b m (Or.inr lb) (Or.inr lm) B.vw) with k | k
    · exact Or.inl ⟨e1, b1, Or.inr fun m1 l1 o1 => ((one m1 l1 o1).trans (one m lm B.vw).symm) ▸ k⟩
    · exact Or.inr ⟨e2, b2, Or.inr fun m1 l1 o1 => ((one' m1 l1 o1).trans (one' b lb (sym B.vw)).symm) ▸ k⟩
  · intro u c c' B lu lc lc'
    by_cases h : idx u = i
    · exact Or.inl ((gA lu).2 h)
    · rw [gC lc, gC lc']; exact Or.inr (acc u c c' B lu lc lc' h)
  · intro w c d B lw lc ld
    rw [gW lw, gC lc, gD ld]
    by_cases h : Act w
    · by_cases k : K c
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr ⟨ld, (row w d lw ld B.uw).1 h, w, c, B, lw, lc, k⟩)
    · exact Or.inl h

/-- **The second test** (section 3): `A` of index `i`, only `D` of index `i`, and a choice `K` of `C` rays of the other indices that is the same at the `C` neighbours of each `W`. -/
theorem second_test (i : Fin 3) (K : V → Prop) (K0 : ∀ c, K c → L c = .C ∧ idx c ≠ i) (Kcc : ∀ c c', ⟪x c, x c'⟫_ℝ = 0 → K c → K c' → False)
    (acc : ∀ u c c', Base x u c c' → L u = .A → L c = .C → L c' = .C → idx u ≠ i → K c ∨ K c') (sole : ∀ d w w', L d = .D → L w = .W → L w' = .W → ⟪x w, x d⟫_ℝ = 0 → ⟪x w', x d⟫_ℝ = 0 → w = w')
    (same : ∀ w c c', L w = .W → L c = .C → L c' = .C → ⟪x w, x c⟫_ℝ = 0 → ⟪x w, x c'⟫_ℝ = 0 → idx c ≠ i → idx c' ≠ i → K c → K c') : False := by
  have R := G.rep; have S := G.signs
  have sym := fun {u v : V} (h : ⟪x u, x v⟫_ℝ = 0) => R.symm' h
  let off : V → Prop := fun w => ∃ c, K c ∧ ⟪x w, x c⟫_ℝ = 0
  let g : V → Prop := fun v => match L v with
    | .A => idx v = i
    | .B => idx v ≠ i ∧ ∃ u, L u = .A ∧ ⟪x v, x u⟫_ℝ = 0 ∧ idx u ≠ i
    | .C => K v
    | .D => idx v = i ∧ ∃ w, L w = .W ∧ ⟪x w, x v⟫_ℝ = 0 ∧ off w
    | .W => ¬off v
  have gA : ∀ {v}, L v = .A → (g v ↔ idx v = i) := fun {v} l => by simp only [g, l]
  have gB : ∀ {v}, L v = .B → (g v ↔ idx v ≠ i ∧ ∃ u, L u = .A ∧ ⟪x v, x u⟫_ℝ = 0 ∧ idx u ≠ i) := fun {v} l => by simp only [g, l]
  have gC : ∀ {v}, L v = .C → (g v ↔ K v) := fun {v} l => by simp only [g, l]
  have gD : ∀ {v}, L v = .D → (g v ↔ idx v = i ∧ ∃ w, L w = .W ∧ ⟪x w, x v⟫_ℝ = 0 ∧ off w) := fun {v} l => by simp only [g, l]
  have gW : ∀ {v}, L v = .W → (g v ↔ ¬off v) := fun {v} l => by simp only [g, l]
  refine no_labelling R.crit g (pairs_ok R ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) fun u v w uv uw vw => bases_ok R ?_ ?_ ?_ ?_ ⟨uv, uw, vw⟩
  · intro u v h lu lv k l
    exact S.ab u v (Or.inl lu) (Or.inl lv) h (((gA lu).1 k).trans ((gA lv).1 l).symm)
  · intro u v h lu lv k l
    obtain ⟨-, u', lu', h', n⟩ := (gB lv).1 l
    obtain ⟨u0, m, -, -, -, one, -⟩ := column R G.rat G.four G.con lv
    exact n (((one u' lu' h').trans (one u lu (sym h)).symm) ▸ (gA lu).1 k)
  · intro u v h lu lv k l
    obtain ⟨n1, u1, lu1, h1, n1'⟩ := (gB lu).1 k
    have n2 := ((gB lv).1 l).1
    obtain ⟨u0, m, B, lu0, lm, one, two⟩ := column R G.rat G.four G.con lu
    have e := two v lv h; have e' := one u1 lu1 h1
    subst e; subst e'
    rcases three_idx _ _ _ i (S.ab _ _ (Or.inl lu1) (Or.inr lu) B.uv) (S.ab _ _ (Or.inl lu1) (Or.inr lv) B.uw) (S.ab _ _ (Or.inr lu) (Or.inr lv) h) with e | e | e
    exacts [n1' e, n1 e, n2 e]
  · intro u v h lu lv k l
    exact (K0 v ((gC lv).1 l)).2 ((S.ac u v lu lv h).symm.trans ((gA lu).1 k))
  · intro u v h lu lv k l
    exact Kcc u v h ((gC lu).1 k) ((gC lv).1 l)
  · intro u v h lu lv k l
    exact ((gB lu).1 k).1 ((S.bd u v lu lv h).trans ((gD lv).1 l).1)
  · intro u v h lu lv k l
    exact (K0 u ((gC lu).1 k)).2 ((S.cd u v lu lv h).1.trans ((gD lv).1 l).1)
  · intro u v h lu lv k l
    exact (gW lv).1 l ⟨u, (gC lu).1 k, sym h⟩
  · intro u v h lu lv k l
    obtain ⟨-, w, lw, o, k⟩ := (gD lu).1 k
    exact (gW lv).1 l (sole u w v lu lw lv o (sym h) ▸ k)
  · intro u v w B lu lv lw
    rw [gA lu, gA lv, gA lw]
    exact three_idx _ _ _ i (S.ab u v (Or.inl lu) (Or.inl lv) B.uv) (S.ab u w (Or.inl lu) (Or.inl lw) B.uw) (S.ab v w (Or.inl lv) (Or.inl lw) B.vw)
  · intro u b m B lu lb lm
    by_cases h : idx u = i
    · exact Or.inl ((gA lu).2 h)
    right; rw [gB lb, gB lm]
    by_cases k : idx b = i
    · exact Or.inr ⟨fun e => S.ab b m (Or.inr lb) (Or.inr lm) B.vw (k.trans e.symm), u, lu, sym B.uw, h⟩
    · exact Or.inl ⟨k, u, lu, sym B.uv, h⟩
  · intro u c c' B lu lc lc'
    by_cases h : idx u = i
    · exact Or.inl ((gA lu).2 h)
    · rw [gC lc, gC lc']; exact Or.inr (acc u c c' B lu lc lc' h)
  · intro w c d B lw lc ld
    rw [gW lw, gC lc, gD ld]
    by_cases h : off w
    · by_cases e : idx d = i
      · exact Or.inr (Or.inr ⟨e, w, lw, B.uw, h⟩)
      · obtain ⟨c', k, o⟩ := h
        exact Or.inr (Or.inl (same w c' c lw (K0 c' k).1 lc o B.uv (K0 c' k).2 (fun m => e ((S.cd c d lc ld B.vw).1.symm.trans m)) k))
    · exact Or.inl h

end
end FourBodyDiagonals
