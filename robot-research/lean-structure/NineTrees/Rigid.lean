import NineTrees.Lines

/-! # Two of the 78 cases of the hypothesis `NineNormals`: the graphs 19 and 47

Real rays with one of these graphs are, up to an orthogonal map and scaling, integer vectors in the ordinary scalar product (`rigid19`, `rigid47`), and their common normals are those of the table
(`normals_of_19`, `normals_of_47`).  Nothing is assumed.  The normal form with two unknowns `x, y > 0` is `ThirtyContacts.normal_form`; two right angles give `x = 1`, `y = 1 / 2`.  Written by `tmp/rigid.py`. -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree ThirtyContacts CaseTrees

namespace NineTrees

/-- The scalar product of integer vectors. -/
def dotI (p q : ℤ × ℤ × ℤ) : ℤ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

/-- `v` has the integer coordinates `p`, up to a factor. -/
def AtI (X Y Z v : E) (p : ℤ × ℤ × ℤ) : Prop := At X Y Z v (p.1 : ℤ) (p.2.1 : ℤ) (p.2.2 : ℤ)

/-- The rays have the integer coordinates `L` along three orthogonal axes of the same length. -/
def Rigid {V : Type} (x : V → E) (q : Fin 27 → V) (L : List (ℤ × ℤ × ℤ)) : Prop := ∃ X Y Z C, Axes X Y Z 1 (1 / 2) C ∧ ∀ i : Fin 27, AtI X Y Z (x (q i)) (L.getD i (0, 0, 0))

section
variable {X Y Z : E} {C : ℝ}

theorem dot_zero (A : Axes X Y Z 1 (1 / 2) C) (p q : ℤ × ℤ × ℤ) : ⟪pt X Y Z p.1 p.2.1 p.2.2, pt X Y Z q.1 q.2.1 q.2.2⟫_ℝ = 0 ↔ dotI p q = 0 := by
  rw [A.dot, mul_eq_zero, or_iff_right A.Cpos.ne', ← Int.cast_eq_zero (α := ℝ)]
  unfold dotI; push_cast
  constructor <;> intro h <;> linear_combination h

theorem ne_coord {p : ℤ × ℤ × ℤ} (h : p ≠ (0, 0, 0)) : (p.1 : ℝ) ≠ 0 ∨ (p.2.1 : ℝ) ≠ 0 ∨ (p.2.2 : ℝ) ≠ 0 := by
  by_contra n
  simp only [not_or, not_not, Int.cast_eq_zero] at n
  exact h (Prod.ext n.1 (Prod.ext n.2.1 n.2.2))

/-- One construction step with integers. -/
theorem stepI (A : Axes X Y Z 1 (1 / 2) C) {u v w : E} {p q r : ℤ × ℤ × ℤ} (hv : AtI X Y Z v p) (hw : AtI X Y Z w q) (u0 : u ≠ 0) (vw : LinearIndependent ℝ ![v, w]) (uv : ⟪u, v⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0)
    (n : r ≠ (0, 0, 0)) (e1 : dotI r p = 0) (e2 : dotI r q = 0) : AtI X Y Z u r := by
  have c : ∀ p : ℤ × ℤ × ℤ, dotI r p = 0 → 1 * (1 / 2) * (1 + 1) * (r.1 : ℝ) * p.1 + 1 * r.2.1 * p.2.1 + r.2.2 * p.2.2 = 0 := fun p h => by
    have : ((dotI r p : ℤ) : ℝ) = 0 := by rw [h]; simp
    unfold dotI at this; push_cast at this; linear_combination this
  exact A.step _ _ _ hv hw u0 vw uv uw (ne_coord n) (c p e1) (c q e2)
end

/-- `f p k`, … for the members of a list, up to the first failure. -/
def allT (f : ℤ × ℤ × ℤ → ℕ → Bool) : List (ℤ × ℤ × ℤ) → ℕ → Bool
  | [], _ => true
  | p :: l, k => f p k && allT f l (k + 1)
theorem allT_good {f : ℤ × ℤ × ℤ → ℕ → Bool} : ∀ {l : List (ℤ × ℤ × ℤ)} {k : ℕ}, allT f l k = true → ∀ i < l.length, f (l.getD i (0, 0, 0)) (k + i) = true
  | [], _, _, i, hi => by simp at hi
  | p :: l, k, h, i, hi => by
    simp only [allT, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      have := allT_good h.2 i (by simpa using hi)
      rw [show k + 1 + i = k + (i + 1) by omega] at this; simpa using this

/-- The integer vectors `R` have the graph `m`, and `L` are their common normals with the table `T`. -/
structure Checked (m : Fin 78) (R L : List (ℤ × ℤ × ℤ)) (T : List (ℕ × ℕ)) : Prop where
  len : R.length = 27 ∧ L.length = T.length
  old : allT (fun p k => !decide (p = (0, 0, 0)) && allT (fun r i => decide (dotI p r = 0) == (T.getD k (0, 0)).1.testBit i) R 0) L 0 = true
  known : allT (fun p k => allT (fun r i => decide (dotI p r = 0) == (T.getD k (0, 0)).2.testBit i) L 0) L 0 = true
  graph : ∀ i j : Fin 27, dotI (R.getD i (0, 0, 0)) (R.getD j (0, 0, 0)) = 0 ↔ ExtremeEights.joined m i j = true
  /-- strict Cauchy-Schwarz: the lines are different -/
  different : ∀ i j : Fin 27, i ≠ j → dotI (R.getD i (0, 0, 0)) (R.getD j (0, 0, 0)) ^ 2 ≠ dotI (R.getD i (0, 0, 0)) (R.getD i (0, 0, 0)) * dotI (R.getD j (0, 0, 0)) (R.getD j (0, 0, 0))

theorem Rigid.normals {V : Type} {x : V → E} {q : Fin 27 → V} {m : Fin 78} {R L : List (ℤ × ℤ × ℤ)} {T : List (ℕ × ℕ)} (h : Rigid x q R) (K : Checked m R L T) : ∃ N, Normals x q T N := by
  obtain ⟨X, Y, Z, C, A, h⟩ := h
  refine ⟨fun k => pt X Y Z (L.getD k (0, 0, 0)).1 (L.getD k (0, 0, 0)).2.1 (L.getD k (0, 0, 0)).2.2, fun k hk => ?_⟩
  rw [← K.len.2] at hk
  have a := allT_good K.old k hk
  have b := allT_good K.known k hk
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.zero_add] at a
  rw [Nat.zero_add] at b
  refine ⟨A.ne (ne_coord a.1), fun i => ?_, fun l hl => ?_⟩
  · have t := eq_of_beq (allT_good a.2 i (by rw [K.len.1]; exact i.2))
    rw [Nat.zero_add] at t
    obtain ⟨r, r0, hr⟩ := h i
    rw [hr, real_inner_smul_right, mul_eq_zero, or_iff_right r0, dot_zero A, ← t, decide_eq_true_iff]
  · have t := eq_of_beq (allT_good b l (by rw [K.len.2]; exact hl))
    rw [Nat.zero_add] at t
    rw [dot_zero A, ← t, decide_eq_true_iff]

/-! ### Graph 19 -/

/-- Coordinates of the 27 rays of the graph 19. -/
def rays19 : List (ℤ × ℤ × ℤ) := [(2, 1, -1), (2, 1, -5), (4, -5, -1), (2, -1, -1), (2, 5, 1), (2, 3, -1), (4, -1, 5), (1, 0, 1), (1, 1, 0), (1, -1, 0), (1, 0, -1), (1, 0, -2), (1, 1, 1), (1, -1, 1), (2, 1, 3), (0, 1, -5), (0, 5, 1), (0, 0, 1), (0, 1, 0), (2, 1, 1), (2, -1, 1), (1, -2, 0), (1, 0, 0), (0, 1, -1), (0, 1, 1), (1, 1, -1), (1, -1, -1)]
/-- Coordinates of its 126 common normals, in the order of the table. -/
def lines19 : List (ℤ × ℤ × ℤ) := [(3, 1, 7), (1, 0, 2), (3, -2, 4), (2, -7, -3), (1, -3, -1), (1, 1, 3), (2, -3, 1), (2, -5, -1), (3, -1, 5), (2, 1, 5), (2, -1, 3), (13, 9, 7), (3, 4, 2), (13, -6, 4), (7, -4, 2), (1, -7, -1), (5, -5, 1), (5, 5, 3), (1, 3, 1), (6, -7, 1), (4, 7, 3), (13, -1, 5), (5, 0, 2), (3, -1, 1), (4, -3, 1), (4, 1, 11), (13, 12, -8), (1, -1, 9), (5, 3, 5), (10, 7, 5), (4, 5, -9), (6, 5, -1), (13, 10, 2), (5, 4, 0), (1, 0, 4), (2, 3, -7), (3, 2, 2), (4, 3, 1), (1, -1, 3), (3, 7, -1), (1, 3, -1), (2, 3, 1), (1, 4, -2), (3, 5, 1), (2, -1, 5), (1, 2, 0), (13, -3, -11), (5, -1, -5), (1, 1, -7), (5, -3, 5), (4, -1, -3), (6, -1, -7), (7, -2, -4), (13, -5, -1), (5, -2, 0), (2, 1, -9), (3, -1, -1), (4, -3, 7), (1, 1, 5), (3, -1, 3), (4, -3, -1), (2, -3, -5), (5, -4, -2), (7, -5, -1), (3, -2, 0), (1, -2, -4), (2, 1, 7), (0, 1, 3), (5, 5, -3), (1, 9, 1), (2, 13, 1), (6, -1, -5), (4, 1, -3), (13, 2, -10), (1, 4, 0), (5, 0, -4), (10, 5, -7), (3, 2, -2), (4, -9, -5), (1, -5, -1), (5, 1, -5), (2, 1, -2), (1, -2, -1), (1, 2, -1), (2, -2, 1), (1, -1, -2), (3, -3, -1), (5, -5, -1), (1, -1, 5), (1, -1, -3), (1, -1, 2), (2, 2, 1), (1, 1, -2), (5, 5, 1), (1, 1, -5), (1, 1, -3), (1, 1, 2), (1, -2, 1), (1, 2, 1), (1, -5, 1), (1, 5, 1), (5, -1, 5), (1, -3, 1), (2, 1, 2), (2, -7, 1), (10, -1, 5), (2, 0, 1), (2, -5, 1), (6, -5, -1), (4, 1, -5), (2, 1, -3), (4, 5, 1), (6, 1, -5), (2, -1, -3), (7, 1, -5), (3, 0, -2), (6, 3, -5), (0, 3, -1), (2, 5, -3), (3, -5, -1), (10, 5, 1), (6, 5, 1), (3, 1, -5), (6, -1, 5), (2, 1, 0), (2, -3, -1)]

theorem checked19 : Checked 19 rays19 lines19 (normals.getD ((19 : Fin 78) : ℕ) []) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The graph 19 is rigid**: up to an orthogonal map and scaling its rays are `rays19`. -/
theorem rigid19 {V : Type} {x : V → E} {q : Fin 27 → V} (hx : RealRays x) (g : ExtremeEights.IsGraph x 19 q) : Rigid x q rays19 := by
  have e : ∀ i j, ExtremeEights.joined 19 i j = true → ⟪x (q i), x (q j)⟫_ℝ = 0 := fun i j => (g.angle i j).2
  have no : ∀ i j, ExtremeEights.joined 19 i j = false → ⟪x (q i), x (q j)⟫_ℝ ≠ 0 := fun i j h z => by rw [(g.angle i j).1 z] at h; cases h
  have n0 : ∀ i, x (q i) ≠ 0 := fun i => hx.1 _
  have li : ∀ i j, i ≠ j → LinearIndependent ℝ ![x (q i), x (q j)] := fun i j h => indep hx.1 hx.2 fun k => h (g.inj k)
  generalize hR : (fun i => x (q i)) = R at *
  have hR : ∀ i, x (q i) = R i := fun i => congrFun hR i
  simp only [hR] at e no n0 li
  obtain ⟨X, Y, Z, x, y, C, A, h22, h18, h17, h24, h25, h20⟩ := normal_form (n0 18) (n0 22) (n0 17) (e 22 18 (by decide +kernel)) (e 22 17 (by decide +kernel)) (e 18 17 (by decide +kernel)) (e 24 25 (by decide +kernel)) (e 24 20 (by decide +kernel)) (e 25 20 (by decide +kernel)) (e 22 24 (by decide +kernel))
    (no 24 18 (by decide +kernel)) (no 24 17 (by decide +kernel)) (no 25 22 (by decide +kernel)) (no 25 18 (by decide +kernel)) (no 20 22 (by decide +kernel))
  have xp := A.xpos; have yp := A.ypos
  have h23 : At X Y Z (R 23) 0 ((-1)) ((1)*x) := A.step 0 ((-1)) ((1)*x) h22 h24 (n0 _) (li 22 24 (by decide)) (e 23 22 (by decide +kernel)) (e 23 24 (by decide +kernel)) (Or.inr (Or.inl (show (((-1)) : ℝ) ≠ 0 from by have k : (0 : ℝ) < ((1)) := (by positivity); exact fun h => k.ne (by linear_combination h)))) (by ring) (by ring)
  have h9 : At X Y Z (R 9) ((-1)) ((1)*y + (1)*x*y) 0 := A.step ((-1)) ((1)*y + (1)*x*y) 0 h17 h25 (n0 _) (li 17 25 (by decide)) (e 9 17 (by decide +kernel)) (e 9 25 (by decide +kernel)) (Or.inl (show (((-1)) : ℝ) ≠ 0 from by have k : (0 : ℝ) < ((1)) := (by positivity); exact fun h => k.ne (by linear_combination h))) (by ring) (by ring)
  have h12 : At X Y Z (R 12) ((-1)) ((-1)) ((-1)) := A.step ((-1)) ((-1)) ((-1)) h23 h9 (n0 _) (li 23 9 (by decide)) (e 12 23 (by decide +kernel)) (e 12 9 (by decide +kernel)) (Or.inl (show (((-1)) : ℝ) ≠ 0 from by have k : (0 : ℝ) < ((1)) := (by positivity); exact fun h => k.ne (by linear_combination h))) (by ring) (by ring)
  have h7 : At X Y Z (R 7) ((-1)) 0 ((-1)*y + (-1)*x*y) := A.step ((-1)) 0 ((-1)*y + (-1)*x*y) h18 h25 (n0 _) (li 18 25 (by decide)) (e 7 18 (by decide +kernel)) (e 7 25 (by decide +kernel)) (Or.inl (show (((-1)) : ℝ) ≠ 0 from by have k : (0 : ℝ) < ((1)) := (by positivity); exact fun h => k.ne (by linear_combination h))) (by ring) (by ring)
  have h10 : At X Y Z (R 10) ((-1)) 0 ((1)*x) := A.step ((-1)) 0 ((1)*x) h18 h7 (n0 _) (li 18 7 (by decide)) (e 10 18 (by decide +kernel)) (e 10 7 (by decide +kernel)) (Or.inl (show (((-1)) : ℝ) ≠ 0 from by have k : (0 : ℝ) < ((1)) := (by positivity); exact fun h => k.ne (by linear_combination h))) (by ring) (by ring)
  have h8 : At X Y Z (R 8) ((-1)) ((-1)) 0 := A.step ((-1)) ((-1)) 0 h17 h9 (n0 _) (li 17 9 (by decide)) (e 8 17 (by decide +kernel)) (e 8 9 (by decide +kernel)) (Or.inl (show (((-1)) : ℝ) ≠ 0 from by have k : (0 : ℝ) < ((1)) := (by positivity); exact fun h => k.ne (by linear_combination h))) (by ring) (by ring)
  have h13 : At X Y Z (R 13) ((1)) ((-1)*y + (-1)*x*y) ((1)*x*y + (1)*x*x*y) := A.step ((1)) ((-1)*y + (-1)*x*y) ((1)*x*y + (1)*x*x*y) h24 h8 (n0 _) (li 24 8 (by decide)) (e 13 24 (by decide +kernel)) (e 13 8 (by decide +kernel)) (Or.inl (show (((1)) : ℝ) ≠ 0 from by positivity)) (by ring) (by ring)
  have za := A.zero h12 h10 (e 12 10 (by decide +kernel))
  have zb := A.zero h13 h10 (e 13 10 (by decide +kernel))
  have x1 : x = 1 := by
    have : (x * y * (x + 1)) * (x - 1) = 0 := by linear_combination (1) * zb
    have := (mul_eq_zero.1 this).resolve_left (by positivity); linarith
  subst x1
  have y1 : y = 1 / 2 := by linear_combination (1) / 2 * za
  subst y1
  have r22 : AtI X Y Z (R 22) (1, 0, 0) := by unfold AtI; push_cast; exact h22
  have r18 : AtI X Y Z (R 18) (0, 1, 0) := by unfold AtI; push_cast; exact h18
  have r17 : AtI X Y Z (R 17) (0, 0, 1) := by unfold AtI; push_cast; exact h17
  have r24 : AtI X Y Z (R 24) (0, 1, 1) := by unfold AtI; push_cast; exact h24
  have r25 : AtI X Y Z (R 25) (1, 1, -1) := by unfold AtI; push_cast; exact h25
  have r7 : AtI X Y Z (R 7) (1, 0, 1) := stepI A r18 r25 (n0 _) (li 18 25 (by decide)) (e 7 18 (by decide +kernel)) (e 7 25 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r9 : AtI X Y Z (R 9) (1, -1, 0) := stepI A r17 r25 (n0 _) (li 17 25 (by decide)) (e 9 17 (by decide +kernel)) (e 9 25 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r8 : AtI X Y Z (R 8) (1, 1, 0) := stepI A r9 r17 (n0 _) (li 9 17 (by decide)) (e 8 9 (by decide +kernel)) (e 8 17 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r10 : AtI X Y Z (R 10) (1, 0, -1) := stepI A r7 r18 (n0 _) (li 7 18 (by decide)) (e 10 7 (by decide +kernel)) (e 10 18 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r12 : AtI X Y Z (R 12) (1, 1, 1) := stepI A r9 r10 (n0 _) (li 9 10 (by decide)) (e 12 9 (by decide +kernel)) (e 12 10 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r13 : AtI X Y Z (R 13) (1, -1, 1) := stepI A r8 r10 (n0 _) (li 8 10 (by decide)) (e 13 8 (by decide +kernel)) (e 13 10 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r0 : AtI X Y Z (R 0) (2, 1, -1) := stepI A r13 r24 (n0 _) (li 13 24 (by decide)) (e 0 13 (by decide +kernel)) (e 0 24 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r20 : AtI X Y Z (R 20) (2, -1, 1) := stepI A r24 r25 (n0 _) (li 24 25 (by decide)) (e 20 24 (by decide +kernel)) (e 20 25 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r11 : AtI X Y Z (R 11) (1, 0, -2) := stepI A r18 r20 (n0 _) (li 18 20 (by decide)) (e 11 18 (by decide +kernel)) (e 11 20 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r4 : AtI X Y Z (R 4) (2, 5, 1) := stepI A r11 r20 (n0 _) (li 11 20 (by decide)) (e 4 11 (by decide +kernel)) (e 4 20 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r15 : AtI X Y Z (R 15) (0, 1, -5) := stepI A r4 r22 (n0 _) (li 4 22 (by decide)) (e 15 4 (by decide +kernel)) (e 15 22 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r2 : AtI X Y Z (R 2) (4, -5, -1) := stepI A r15 r25 (n0 _) (li 15 25 (by decide)) (e 2 15 (by decide +kernel)) (e 2 25 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r14 : AtI X Y Z (R 14) (2, 1, 3) := stepI A r2 r25 (n0 _) (li 2 25 (by decide)) (e 14 2 (by decide +kernel)) (e 14 25 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r3 : AtI X Y Z (R 3) (2, -1, -1) := stepI A r12 r14 (n0 _) (li 12 14 (by decide)) (e 3 12 (by decide +kernel)) (e 3 14 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r16 : AtI X Y Z (R 16) (0, 5, 1) := stepI A r15 r22 (n0 _) (li 15 22 (by decide)) (e 16 15 (by decide +kernel)) (e 16 22 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r21 : AtI X Y Z (R 21) (1, -2, 0) := stepI A r0 r14 (n0 _) (li 0 14 (by decide)) (e 21 0 (by decide +kernel)) (e 21 14 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r1 : AtI X Y Z (R 1) (2, 1, -5) := stepI A r16 r21 (n0 _) (li 16 21 (by decide)) (e 1 16 (by decide +kernel)) (e 1 21 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r19 : AtI X Y Z (R 19) (2, 1, 1) := stepI A r1 r11 (n0 _) (li 1 11 (by decide)) (e 19 1 (by decide +kernel)) (e 19 11 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r23 : AtI X Y Z (R 23) (0, 1, -1) := stepI A r3 r12 (n0 _) (li 3 12 (by decide)) (e 23 3 (by decide +kernel)) (e 23 12 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r26 : AtI X Y Z (R 26) (1, -1, -1) := stepI A r7 r8 (n0 _) (li 7 8 (by decide)) (e 26 7 (by decide +kernel)) (e 26 8 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r5 : AtI X Y Z (R 5) (2, 3, -1) := stepI A r20 r26 (n0 _) (li 20 26 (by decide)) (e 5 20 (by decide +kernel)) (e 5 26 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r6 : AtI X Y Z (R 6) (4, -1, 5) := stepI A r5 r16 (n0 _) (li 5 16 (by decide)) (e 6 5 (by decide +kernel)) (e 6 16 (by decide +kernel)) (by decide) (by decide) (by decide)
  refine ⟨X, Y, Z, C, A, fun i => ?_⟩
  rw [hR]
  fin_cases i
  exacts [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26]

/-- **The table of common normals is right for the graph 19.** -/
theorem normals_of_19 : NormalsOf 19 := fun _ _ _ hx g => (rigid19 hx g).normals checked19

/-! ### Graph 47 -/

/-- Coordinates of the 27 rays of the graph 47. -/
def rays47 : List (ℤ × ℤ × ℤ) := [(6, 3, 5), (2, 5, 1), (2, 1, 3), (0, 5, 1), (4, 1, -5), (4, -5, -1), (1, -1, 0), (2, 1, 1), (2, 1, -1), (1, 0, 1), (1, 0, -1), (1, -1, 1), (1, -1, -1), (1, 1, 0), (2, -3, 1), (0, 1, -5), (2, 1, -3), (0, 1, -1), (0, 0, 1), (0, 1, 0), (2, -1, 1), (1, 0, -2), (0, 1, 1), (1, 0, 0), (1, 1, 1), (1, 1, -1), (1, -2, 0)]
/-- Coordinates of its 136 common normals, in the order of the table. -/
def lines47 : List (ℤ × ℤ × ℤ) := [(11, -2, -12), (11, 3, -15), (10, -25, 3), (11, 13, -21), (5, 5, -9), (3, -1, -3), (3, -11, 3), (8, -1, -9), (2, 11, -9), (5, -5, -3), (9, 2, -12), (10, -15, -3), (4, -3, -3), (5, 0, -6), (6, -17, 3), (1, 3, -3), (0, 5, -3), (8, -11, -3), (7, -2, -4), (13, -7, 9), (1, 1, -7), (3, -2, 4), (5, -1, -5), (5, -3, 5), (6, -1, -7), (4, -3, 7), (1, -1, 3), (13, -5, -1), (3, -1, -1), (5, -2, 0), (4, -1, -3), (2, 1, -9), (7, 1, -5), (4, -11, 1), (1, -5, 1), (4, 1, -3), (2, 5, -3), (3, -3, -1), (5, 2, -4), (2, -1, -1), (3, 0, -2), (2, -7, 1), (0, 3, -1), (6, 3, -5), (13, -2, 10), (1, 1, -5), (2, 1, -5), (3, -1, 5), (5, 1, -5), (5, -1, 5), (6, 1, -5), (4, -1, 5), (1, -1, 5), (8, -1, 5), (3, 1, -5), (10, -1, 5), (6, -1, 5), (13, 8, 12), (3, -7, 1), (1, -9, -1), (4, 9, 5), (6, 1, 5), (5, -5, 3), (1, -4, 0), (5, 0, 4), (2, 7, 3), (3, -2, 2), (4, -1, 3), (10, 5, 9), (2, 3, -7), (3, 1, 7), (5, 3, 5), (6, 5, -1), (4, 3, 1), (1, -1, 9), (13, 10, 2), (8, 5, 7), (3, 2, 2), (5, 4, 0), (1, 0, 4), (10, 7, 5), (4, 5, -9), (1, 1, -3), (1, 1, 3), (5, 5, 1), (2, 2, 1), (1, 1, -2), (1, 1, 2), (1, -3, 1), (2, -1, -3), (3, -5, -1), (2, -5, 1), (2, -3, -1), (1, -3, -1), (2, -1, 3), (1, 2, 4), (2, -5, -1), (1, 0, 2), (2, 1, 5), (1, 2, -1), (3, 1, -3), (1, -5, -1), (1, -2, -1), (2, 1, -2), (1, 2, 1), (1, 5, 1), (1, 3, 1), (1, -2, 1), (2, 1, 2), (1, -1, -2), (4, 5, 1), (2, 5, 3), (2, 3, 1), (1, -1, 2), (6, 5, 1), (4, 1, 3), (2, 3, -1), (1, -1, -5), (5, -5, -1), (3, -3, 1), (1, -1, -3), (2, -2, 1), (7, 5, 1), (3, 2, 0), (6, 5, 3), (0, 1, 3), (2, 3, 5), (6, -5, -1), (10, 5, 1), (3, 0, 2), (1, 4, 2), (0, 3, 1), (4, -5, 1), (1, 2, 0), (2, 1, 0), (2, 0, 1)]

theorem checked47 : Checked 47 rays47 lines47 (normals.getD ((47 : Fin 78) : ℕ) []) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The graph 47 is rigid**: up to an orthogonal map and scaling its rays are `rays47`. -/
theorem rigid47 {V : Type} {x : V → E} {q : Fin 27 → V} (hx : RealRays x) (g : ExtremeEights.IsGraph x 47 q) : Rigid x q rays47 := by
  have e : ∀ i j, ExtremeEights.joined 47 i j = true → ⟪x (q i), x (q j)⟫_ℝ = 0 := fun i j => (g.angle i j).2
  have no : ∀ i j, ExtremeEights.joined 47 i j = false → ⟪x (q i), x (q j)⟫_ℝ ≠ 0 := fun i j h z => by rw [(g.angle i j).1 z] at h; cases h
  have n0 : ∀ i, x (q i) ≠ 0 := fun i => hx.1 _
  have li : ∀ i j, i ≠ j → LinearIndependent ℝ ![x (q i), x (q j)] := fun i j h => indep hx.1 hx.2 fun k => h (g.inj k)
  generalize hR : (fun i => x (q i)) = R at *
  have hR : ∀ i, x (q i) = R i := fun i => congrFun hR i
  simp only [hR] at e no n0 li
  obtain ⟨X, Y, Z, x, y, C, A, h23, h19, h18, h22, h25, h20⟩ := normal_form (n0 19) (n0 23) (n0 18) (e 23 19 (by decide +kernel)) (e 23 18 (by decide +kernel)) (e 19 18 (by decide +kernel)) (e 22 25 (by decide +kernel)) (e 22 20 (by decide +kernel)) (e 25 20 (by decide +kernel)) (e 23 22 (by decide +kernel))
    (no 22 19 (by decide +kernel)) (no 22 18 (by decide +kernel)) (no 25 23 (by decide +kernel)) (no 25 19 (by decide +kernel)) (no 20 23 (by decide +kernel))
  have xp := A.xpos; have yp := A.ypos
  have h9 : At X Y Z (R 9) ((-1)) 0 ((-1)*y + (-1)*x*y) := A.step ((-1)) 0 ((-1)*y + (-1)*x*y) h19 h25 (n0 _) (li 19 25 (by decide)) (e 9 19 (by decide +kernel)) (e 9 25 (by decide +kernel)) (Or.inl (show (((-1)) : ℝ) ≠ 0 from by have k : (0 : ℝ) < ((1)) := (by positivity); exact fun h => k.ne (by linear_combination h))) (by ring) (by ring)
  have h10 : At X Y Z (R 10) ((-1)) 0 ((1)*x) := A.step ((-1)) 0 ((1)*x) h19 h9 (n0 _) (li 19 9 (by decide)) (e 10 19 (by decide +kernel)) (e 10 9 (by decide +kernel)) (Or.inl (show (((-1)) : ℝ) ≠ 0 from by have k : (0 : ℝ) < ((1)) := (by positivity); exact fun h => k.ne (by linear_combination h))) (by ring) (by ring)
  have h11 : At X Y Z (R 11) ((1)*x) ((-1)*y + (-1)*x*y) ((1)*x*y + (1)*x*x*y) := A.step ((1)*x) ((-1)*y + (-1)*x*y) ((1)*x*y + (1)*x*x*y) h22 h10 (n0 _) (li 22 10 (by decide)) (e 11 22 (by decide +kernel)) (e 11 10 (by decide +kernel)) (Or.inl (show (((1)*x) : ℝ) ≠ 0 from by positivity)) (by ring) (by ring)
  have h6 : At X Y Z (R 6) ((-1)) ((1)*y + (1)*x*y) 0 := A.step ((-1)) ((1)*y + (1)*x*y) 0 h18 h25 (n0 _) (li 18 25 (by decide)) (e 6 18 (by decide +kernel)) (e 6 25 (by decide +kernel)) (Or.inl (show (((-1)) : ℝ) ≠ 0 from by have k : (0 : ℝ) < ((1)) := (by positivity); exact fun h => k.ne (by linear_combination h))) (by ring) (by ring)
  have h13 : At X Y Z (R 13) ((-1)) ((-1)) 0 := A.step ((-1)) ((-1)) 0 h18 h6 (n0 _) (li 18 6 (by decide)) (e 13 18 (by decide +kernel)) (e 13 6 (by decide +kernel)) (Or.inl (show (((-1)) : ℝ) ≠ 0 from by have k : (0 : ℝ) < ((1)) := (by positivity); exact fun h => k.ne (by linear_combination h))) (by ring) (by ring)
  have h17 : At X Y Z (R 17) 0 ((1)) ((-1)*x) := A.step 0 ((1)) ((-1)*x) h22 h23 (n0 _) (li 22 23 (by decide)) (e 17 22 (by decide +kernel)) (e 17 23 (by decide +kernel)) (Or.inr (Or.inl (show (((1)) : ℝ) ≠ 0 from by positivity))) (by ring) (by ring)
  have h24 : At X Y Z (R 24) ((1)) ((1)) ((1)) := A.step ((1)) ((1)) ((1)) h17 h6 (n0 _) (li 17 6 (by decide)) (e 24 17 (by decide +kernel)) (e 24 6 (by decide +kernel)) (Or.inl (show (((1)) : ℝ) ≠ 0 from by positivity)) (by ring) (by ring)
  have za := A.zero h24 h10 (e 24 10 (by decide +kernel))
  have zb := A.zero h11 h13 (e 11 13 (by decide +kernel))
  have x1 : x = 1 := by
    have : (x * y * (x + 1)) * (x - 1) = 0 := by linear_combination (-1) * zb
    have := (mul_eq_zero.1 this).resolve_left (by positivity); linarith
  subst x1
  have y1 : y = 1 / 2 := by linear_combination (-1) / 2 * za
  subst y1
  have r23 : AtI X Y Z (R 23) (1, 0, 0) := by unfold AtI; push_cast; exact h23
  have r19 : AtI X Y Z (R 19) (0, 1, 0) := by unfold AtI; push_cast; exact h19
  have r18 : AtI X Y Z (R 18) (0, 0, 1) := by unfold AtI; push_cast; exact h18
  have r22 : AtI X Y Z (R 22) (0, 1, 1) := by unfold AtI; push_cast; exact h22
  have r25 : AtI X Y Z (R 25) (1, 1, -1) := by unfold AtI; push_cast; exact h25
  have r6 : AtI X Y Z (R 6) (1, -1, 0) := stepI A r18 r25 (n0 _) (li 18 25 (by decide)) (e 6 18 (by decide +kernel)) (e 6 25 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r9 : AtI X Y Z (R 9) (1, 0, 1) := stepI A r19 r25 (n0 _) (li 19 25 (by decide)) (e 9 19 (by decide +kernel)) (e 9 25 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r10 : AtI X Y Z (R 10) (1, 0, -1) := stepI A r9 r19 (n0 _) (li 9 19 (by decide)) (e 10 9 (by decide +kernel)) (e 10 19 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r11 : AtI X Y Z (R 11) (1, -1, 1) := stepI A r10 r22 (n0 _) (li 10 22 (by decide)) (e 11 10 (by decide +kernel)) (e 11 22 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r8 : AtI X Y Z (R 8) (2, 1, -1) := stepI A r11 r22 (n0 _) (li 11 22 (by decide)) (e 8 11 (by decide +kernel)) (e 8 22 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r13 : AtI X Y Z (R 13) (1, 1, 0) := stepI A r6 r11 (n0 _) (li 6 11 (by decide)) (e 13 6 (by decide +kernel)) (e 13 11 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r12 : AtI X Y Z (R 12) (1, -1, -1) := stepI A r9 r13 (n0 _) (li 9 13 (by decide)) (e 12 9 (by decide +kernel)) (e 12 13 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r17 : AtI X Y Z (R 17) (0, 1, -1) := stepI A r12 r22 (n0 _) (li 12 22 (by decide)) (e 17 12 (by decide +kernel)) (e 17 22 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r7 : AtI X Y Z (R 7) (2, 1, 1) := stepI A r12 r17 (n0 _) (li 12 17 (by decide)) (e 7 12 (by decide +kernel)) (e 7 17 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r20 : AtI X Y Z (R 20) (2, -1, 1) := stepI A r22 r25 (n0 _) (li 22 25 (by decide)) (e 20 22 (by decide +kernel)) (e 20 25 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r21 : AtI X Y Z (R 21) (1, 0, -2) := stepI A r7 r19 (n0 _) (li 7 19 (by decide)) (e 21 7 (by decide +kernel)) (e 21 19 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r1 : AtI X Y Z (R 1) (2, 5, 1) := stepI A r20 r21 (n0 _) (li 20 21 (by decide)) (e 1 20 (by decide +kernel)) (e 1 21 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r14 : AtI X Y Z (R 14) (2, -3, 1) := stepI A r8 r21 (n0 _) (li 8 21 (by decide)) (e 14 8 (by decide +kernel)) (e 14 21 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r15 : AtI X Y Z (R 15) (0, 1, -5) := stepI A r1 r23 (n0 _) (li 1 23 (by decide)) (e 15 1 (by decide +kernel)) (e 15 23 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r3 : AtI X Y Z (R 3) (0, 5, 1) := stepI A r15 r23 (n0 _) (li 15 23 (by decide)) (e 3 15 (by decide +kernel)) (e 3 23 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r4 : AtI X Y Z (R 4) (4, 1, -5) := stepI A r3 r14 (n0 _) (li 3 14 (by decide)) (e 4 3 (by decide +kernel)) (e 4 14 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r5 : AtI X Y Z (R 5) (4, -5, -1) := stepI A r15 r25 (n0 _) (li 15 25 (by decide)) (e 5 15 (by decide +kernel)) (e 5 25 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r2 : AtI X Y Z (R 2) (2, 1, 3) := stepI A r5 r25 (n0 _) (li 5 25 (by decide)) (e 2 5 (by decide +kernel)) (e 2 25 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r24 : AtI X Y Z (R 24) (1, 1, 1) := stepI A r4 r6 (n0 _) (li 4 6 (by decide)) (e 24 4 (by decide +kernel)) (e 24 6 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r16 : AtI X Y Z (R 16) (2, 1, -3) := stepI A r20 r24 (n0 _) (li 20 24 (by decide)) (e 16 20 (by decide +kernel)) (e 16 24 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r26 : AtI X Y Z (R 26) (1, -2, 0) := stepI A r2 r7 (n0 _) (li 2 7 (by decide)) (e 26 2 (by decide +kernel)) (e 26 7 (by decide +kernel)) (by decide) (by decide) (by decide)
  have r0 : AtI X Y Z (R 0) (6, 3, 5) := stepI A r16 r26 (n0 _) (li 16 26 (by decide)) (e 0 16 (by decide +kernel)) (e 0 26 (by decide +kernel)) (by decide) (by decide) (by decide)
  refine ⟨X, Y, Z, C, A, fun i => ?_⟩
  rw [hR]
  fin_cases i
  exacts [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26]

/-- **The table of common normals is right for the graph 47.** -/
theorem normals_of_47 : NormalsOf 47 := fun _ _ _ hx g => (rigid47 hx g).normals checked47

end NineTrees
