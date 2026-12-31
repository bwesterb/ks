import SixNeighbours.Contacts

/-! Section 1: the mirror image; the heights decrease in the order `A 1 > A 2 > A 3 > A 0`; consecutive outer rays are perpendicular or `s`
has one more pair. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches FifthNeighbour

set_option linter.unusedSectionVars false

namespace SixNeighbours

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}
variable {h h' k k' s I : V} {X Y O : ZMod 4 → V} {A : ZMod 4 → ℝ} {D : ℝ}

/-- **An extra pair at `s`**: `z` is a neighbour of `s`, and `s` has a pair `y`, `w`, `y` in the direction of `z`, `y ⟂ z'`. -/
structure Extra (x : V → E) (p a b : E) (s z z' y w : V) : Prop where
  sz : Orth x s z
  pair : Pair x p ∅ s y w
  same : 0 < dot (slope p a b (x y)) (slope p a b (x z))
  meet : Orth x z' y

/-- The slope of `y` is a positive multiple of that of `z`. -/
theorem Extra.multiple (hx : IsRays x) (hp : p ≠ 0) (ax : Axes p a b) {z z' y w : V} (e : Extra x p a b s z z' y w) (az : Active x p z)
    (az' : Active x p z') : ∃ r : ℝ, 0 < r ∧ slope p a b (x y) = r • slope p a b (x z) ∧
      r * dot (slope p a b (x z')) (slope p a b (x z)) = -1 := by
  have fn := flat_ne hx hp ax e.pair.hor
  obtain ⟨r, hr⟩ := on_normal fn ((flat_iff hp ax e.pair.hor e.pair.au).1 e.pair.gu)
  obtain ⟨r', hr'⟩ := on_normal fn ((flat_iff hp ax e.pair.hor az).1 e.sz)
  have n := e.same
  have r0 : r' ≠ 0 := by
    rintro rfl
    rw [hr', zero_smul, dot_comm] at n
    simp [dot] at n
  have key : slope p a b (x y) = (r / r') • slope p a b (x z) := by rw [hr, hr', smul_smul, div_mul_cancel₀ _ r0]
  have m := (orth_iff hp ax az' e.pair.au).1 e.meet
  rw [key, dot_smul'] at m
  rw [key, dot_smul] at n
  have : 0 ≤ dot (slope p a b (x z)) (slope p a b (x z)) := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  exact ⟨r / r', by by_contra! c; nlinarith [mul_nonneg (neg_nonneg.2 c) this], key, m⟩

/-- A line through a ray. -/
theorem line_of (hp : p ≠ 0) (ax : Axes p a b) {g y : V} (hg : Horizontal x p g) (ay : Active x p y) (o : Orth x g y) {r : ℝ} {e : ℝ × ℝ}
    (hr : r ≠ 0) (e1 : slope p a b (x y) = r • e) : dot (flat a b (x g)) e = 0 := by
  have q := (flat_iff hp ax hg ay).1 o
  rw [e1, dot_smul'] at q
  exact (mul_eq_zero.1 q).resolve_left hr

namespace Fig

theorem pick (F : Fig x T p a b h h' k k' s X Y O I A D) : Pick5 x p h h' k k' s := ⟨F.hor, F.hs, F.mate, F.cross, F.alone, F.only⟩

theorem pick' (F : Fig x T p a b h h' k k' s X Y O I A D) : Pick5 x p h' h k' k s := by
  obtain ⟨c1, c2, c3, c4⟩ := F.cross
  exact ⟨⟨F.hor.2.1, F.hor.1, F.hor.2.2.2, F.hor.2.2.1⟩, F.hs, ⟨osymm F.mate.1, osymm F.mate.2⟩, ⟨c4, c3, c2, c1⟩, F.alone,
    fun g hg => by rcases F.only g hg with e | e | e | e | e <;> simp [e]⟩

theorem pick_mixed (F : Fig x T p a b h h' k k' s X Y O I A D) : Pick5 x p h h' k' k s := by
  obtain ⟨c1, c2, c3, c4⟩ := F.cross
  exact ⟨⟨F.hor.1, F.hor.2.1, F.hor.2.2.2, F.hor.2.2.1⟩, F.hs, ⟨F.mate.1, osymm F.mate.2⟩, ⟨c2, c1, c4, c3⟩, F.alone,
    fun g hg => by rcases F.only g hg with e | e | e | e | e <;> simp [e]⟩

/-- All slopes. -/
theorem slopes (F : Fig x T p a b h h' k k' s X Y O I A D) :
    (slope p a b (x (X 0)) = (1 / A 0, 0) ∧ slope p a b (x (X 1)) = (0, 1 / A 1) ∧ slope p a b (x (X 2)) = (-(1 / A 2), 0) ∧
      slope p a b (x (X 3)) = (0, -(1 / A 3))) ∧
    (slope p a b (x (Y 0)) = (A 3 * D, A 3) ∧ slope p a b (x (Y 1)) = (-A 0, A 0 * D) ∧ slope p a b (x (Y 2)) = (-(A 1 * D), -A 1) ∧
      slope p a b (x (Y 3)) = (A 2, -(A 2 * D))) ∧
    slope p a b (x (O 0)) = (-A 0, -((A 0 + 1 / A 0) / D)) ∧ slope p a b (x (O 1)) = ((A 1 + 1 / A 1) / D, -A 1) ∧
      slope p a b (x (O 2)) = (A 2, (A 2 + 1 / A 2) / D) ∧ slope p a b (x (O 3)) = (-((A 3 + 1 / A 3) / D), A 3) := by
  have y3 := F.sY 3
  have y0 := F.sY 0
  have y1 := F.sY 1
  have y2 := F.sY 2
  rw [show (3 + 1 : ZMod 4) = 0 from rfl, rot0] at y3
  rw [show (0 + 1 : ZMod 4) = 1 from rfl, rot1] at y0
  rw [show (1 + 1 : ZMod 4) = 2 from rfl, rot2] at y1
  rw [show (2 + 1 : ZMod 4) = 3 from rfl, rot3] at y2
  refine ⟨⟨F.sX 0, ?_, ?_, ?_⟩, ⟨y3, y0, y1, y2⟩, F.sO 0, ?_, ?_, ?_⟩
  · rw [F.sX, rot1]; simp
  · rw [F.sX, rot2]; simp
  · rw [F.sX, rot3]
  · rw [F.sO, rot1]; simp
  · rw [F.sO, rot2]; simp
  · rw [F.sO, rot3]; simp

/-- The four primary lines. -/
theorem lines (F : Fig x T p a b h h' k k' s X Y O I A D) (hp : p ≠ 0) : (∀ c, dot (flat a b (x h)) (c, 0) = 0) ∧
    (∀ c, dot (flat a b (x h')) (0, c) = 0) ∧ (∀ c, dot (flat a b (x k)) (c * D, c) = 0) ∧
    ∀ c, dot (flat a b (x k')) (-c, c * D) = 0 := by
  obtain ⟨⟨x0, x1, -, -⟩, ⟨y0, y1, -, -⟩, -⟩ := F.slopes
  have a0 := F.A0 0; have a1 := F.A0 1; have a3 := F.A0 3
  have l1 := line_of hp F.ax F.hor.1 (F.acX 0) F.footX.1 (r := 1 / A 0) (e := (1, 0)) (by positivity) (by rw [x0]; simp)
  have l2 := line_of hp F.ax F.hor.2.1 (F.acX 1) F.footX.2.2.1 (r := 1 / A 1) (e := (0, 1)) (by positivity) (by rw [x1]; simp)
  have l3 := line_of hp F.ax F.hor.2.2.1 (F.acY 0) F.footY.1 (r := A 3) (e := (D, 1)) a3.ne' (by rw [y0]; simp)
  have l4 := line_of hp F.ax F.hor.2.2.2 (F.acY 1) F.footY.2.2.1 (r := A 0) (e := (-1, D)) a0.ne' (by rw [y1]; simp)
  simp only [dot] at *
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · linear_combination c * l1
  · linear_combination c * l2
  · linear_combination c * l3
  · linear_combination c * l4

/-- The product of consecutive outer slopes. -/
theorem outer_dot (F : Fig x T p a b h h' k k' s X Y O I A D) (i : ZMod 4) :
    dot (slope p a b (x (O i))) (slope p a b (x (O (i + 1)))) = (A (i + 1) / A i - A i / A (i + 1)) / D := by
  have D0 := F.D0; have a0 := F.A0 i; have a1 := F.A0 (i + 1)
  rw [F.sO, F.sO, rot_dot, rot1]
  simp only [dot]
  field_simp
  ring

/-- **The contact of two consecutive outer rays**: they are perpendicular, or one of them is a neighbour of `s` and `s` has an extra pair. -/
theorem contact (F : Fig x T p a b h h' k k' s X Y O I A D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    {i : ZMod 4} (hi : i ≠ 0) : Orth x (O i) (O (i + 1)) ∨ ∃ y w, Extra x p a b s (O i) (O (i + 1)) y w ∨ Extra x p a b s (O (i + 1)) (O i) y w := by
  by_contra! con
  obtain ⟨n, con⟩ := con
  obtain ⟨⟨x0, x1, x2, x3⟩, ⟨y0, y1, y2, y3⟩, o0, o1, o2, o3⟩ := F.slopes
  have D0 := F.D0
  have a0 := F.A0 0; have a1 := F.A0 1; have a2 := F.A0 2; have a3 := F.A0 3
  have b0 : 0 < 1 / A 0 := by positivity
  have b1 : 0 < 1 / A 1 := by positivity
  have b2 : 0 < 1 / A 2 := by positivity
  have h0 : 0 < (A 0 + 1 / A 0) / D := by positivity
  have h1 : 0 < (A 1 + 1 / A 1) / D := by positivity
  have h2 : 0 < (A 2 + 1 / A 2) / D := by positivity
  have h3 : 0 < (A 3 + 1 / A 3) / D := by positivity
  have e0 : (A 0 + 1 / A 0) / D * D = A 0 + 1 / A 0 := by field_simp
  have e1 : (A 1 + 1 / A 1) / D * D = A 1 + 1 / A 1 := by field_simp
  have e2 : (A 2 + 1 / A 2) / D * D = A 2 + 1 / A 2 := by field_simp
  have e3 : (A 3 + 1 / A 3) / D * D = A 3 + 1 / A 3 := by field_simp
  have b3 : 0 < 1 / A 3 := by positivity
  have ln := F.lines hp
  have ft := F.footX
  have ft' := F.footY
  have self : ∀ s, ¬Orth x s s := fun s o => orth_ne hx o rfl
  have emp : ∀ {S : Set V} {y w}, Pair x p S s y w → Pair x p ∅ s y w := fun F => ⟨F.hor, by simp, F.au, F.aw, F.gu, F.gw, F.uw⟩
  -- a ray `u` on the side of `z` is not met by the extra pair
  have far : ∀ {u z y w}, Active x p u → Active x p z → Orth x s z → Pair x p ∅ s y w → 0 < dot (slope p a b (x y)) (slope p a b (x z)) →
      Orth x u y → dot (slope p a b (x u)) (slope p a b (x z)) < 0 := by
    intro u z y w au az oz P q o
    obtain ⟨r, r0, -, e⟩ := Extra.multiple hx hp F.ax ⟨oz, P, q, o⟩ az au
    by_contra! c
    have := mul_nonneg r0.le c
    linarith
  have pos : ∀ z : ℝ × ℝ, 0 ≤ dot z z := fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rcases four i with rfl | rfl | rfl | rfl
  · exact hi rfl
  · -- `O₁`, `O₂`
    rw [show (1 + 1 : ZMod 4) = 2 from rfl] at *
    rcases sweep F.pick hx hT hp hB F.ax (1, 0) (1 * D, 1) (by simp) (by simp) (ln.1 _) (ln.2.2.1 _) (by simp only [dot]; linarith) {O 1, O 2}
      (by
        rintro u (rfl | rfl)
        · exact ⟨F.acO _, F.freeO _, by rw [o1]; simp only [dot]; linarith, by rw [o1]; simp only [dot]; linarith⟩
        · exact ⟨F.acO _, F.freeO _, by rw [o2]; simp only [dot]; linarith, by rw [o2]; simp only [dot]; have := mul_pos a2 D0; linarith⟩)
      (by rintro u (rfl | rfl) w (rfl | rfl) o; exacts [self _ o, n o, n (osymm o), self _ o]) with ⟨t, ht, hm⟩ | ⟨z, hz, oz, y, w, P, q, u, hu, o⟩
    · rcases F.bases t ht with rfl | rfl | rfl | rfl | rfl
      · exact (hm (X 0) (by simp)).2.1 (F.acX _) ft.1 (by rw [x0]; simp only [dot]; linarith)
      · exact (hm (X 0) (by simp)).2.1 (F.acX _) ft.1 (by rw [x0]; simp only [dot]; linarith)
      · exact (hm (O 1) (by simp)).1 (by simp)
      · exact (hm (O 2) (by simp)).1 (by simp)
      · exact (hm (Y 0) (by simp)).2.2 (F.acY _) ft'.1 (by rw [y0]; simp only [dot]; have := mul_pos (mul_pos a3 D0) D0; linarith)
    · have P := emp P
      rcases hz with rfl | rfl <;> rcases hu with rfl | rfl
      · exact (far (F.acO _) (F.acO _) oz P q o).not_ge (pos _)
      · exact (con y w).1 ⟨oz, P, q, o⟩
      · exact (con y w).2 ⟨oz, P, q, o⟩
      · exact (far (F.acO _) (F.acO _) oz P q o).not_ge (pos _)
  · -- `O₂`, `O₃`
    rw [show (2 + 1 : ZMod 4) = 3 from rfl] at *
    have q0 := mul_pos D0 (add_pos a0 b0)
    have i2 : 0 ≤ dot (slope p a b (x I)) (slope p a b (x (O 2))) := by
      rw [F.sI, o2]; simp only [dot]
      have : D * (A 0 + 1 / A 0) * ((A 2 + 1 / A 2) / D) = (A 0 + 1 / A 0) * (A 2 + 1 / A 2) := by field_simp
      have := mul_pos a0 b2; have := mul_pos b0 a2; have := mul_pos b0 b2
      nlinarith
    have i3 : 0 ≤ dot (slope p a b (x I)) (slope p a b (x (O 3))) := by
      rw [F.sI, o3]; simp only [dot]
      have := mul_pos a0 h3; have := mul_pos q0 a3
      nlinarith
    have no : ∀ {u w}, Active x p u → Active x p w → 0 ≤ dot (slope p a b (x u)) (slope p a b (x w)) → ¬Orth x u w := by
      intro u w au aw c o
      have := (orth_iff hp F.ax au aw).1 o
      linarith
    have n2 := no F.acI (F.acO _) i2
    have n3 := no F.acI (F.acO _) i3
    rcases sweep F.pick' hx hT hp hB F.ax (0, 1) (-1, 1 * D) (by simp) (by simp) (ln.2.1 1) (ln.2.2.2 1) (by simp only [dot]; linarith) {I, O 2, O 3}
      (by
        rintro u (rfl | rfl | rfl)
        · exact ⟨F.acI, F.freeI, by rw [F.sI]; simp only [dot]; linarith, by rw [F.sI]; simp only [dot]; have := mul_pos q0 D0; linarith⟩
        · exact ⟨F.acO _, F.freeO _, by rw [o2]; simp only [dot]; linarith, by rw [o2]; simp only [dot]; linarith⟩
        · exact ⟨F.acO _, F.freeO _, by rw [o3]; simp only [dot]; linarith, by rw [o3]; simp only [dot]; have := mul_pos a3 D0; linarith⟩)
      (by
        rintro u (rfl | rfl | rfl) w (rfl | rfl | rfl) o
        exacts [self _ o, n2 o, n3 o, n2 (osymm o), self _ o, n o, n3 (osymm o), n (osymm o), self _ o])
      with ⟨t, ht, hm⟩ | ⟨z, hz, oz, y, w, P, q, u, hu, o⟩
    · rcases F.bases t ht with rfl | rfl | rfl | rfl | rfl
      · exact (hm I (by simp)).1 (by simp)
      · exact (hm (Y 1) (by simp)).2.2 (F.acY _) ft'.2.2.1 (by rw [y1]; simp only [dot]; have := mul_pos (mul_pos a0 D0) D0; linarith)
      · exact (hm (X 1) (by simp)).2.1 (F.acX _) ft.2.2.1 (by rw [x1]; simp only [dot]; linarith)
      · exact (hm (O 2) (by simp)).1 (by simp)
      · exact (hm (O 3) (by simp)).1 (by simp)
    · have P := emp P
      rcases hz with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl
      · exact (far F.acI F.acI oz P q o).not_ge (pos _)
      · exact (far (F.acO _) F.acI oz P q o).not_ge (by rw [dot_comm]; exact i2)
      · exact (far (F.acO _) F.acI oz P q o).not_ge (by rw [dot_comm]; exact i3)
      · exact (far F.acI (F.acO _) oz P q o).not_ge i2
      · exact (far (F.acO _) (F.acO _) oz P q o).not_ge (pos _)
      · exact (con y w).1 ⟨oz, P, q, o⟩
      · exact (far F.acI (F.acO _) oz P q o).not_ge i3
      · exact (con y w).2 ⟨oz, P, q, o⟩
      · exact (far (F.acO _) (F.acO _) oz P q o).not_ge (pos _)
  · -- `O₃`, `O₀`
    rw [show (3 + 1 : ZMod 4) = 0 from rfl] at *
    rcases sweep F.pick hx hT hp hB F.ax (-1, 0) (-1 * D, -1) (by simp) (by simp) (ln.1 _) (ln.2.2.1 _) (by simp only [dot]; linarith) {O 3, O 0}
      (by
        rintro u (rfl | rfl)
        · exact ⟨F.acO _, F.freeO _, by rw [o3]; simp only [dot]; linarith, by rw [o3]; simp only [dot]; linarith⟩
        · exact ⟨F.acO _, F.freeO _, by rw [o0]; simp only [dot]; linarith, by rw [o0]; simp only [dot]; have := mul_pos a0 D0; linarith⟩)
      (by rintro u (rfl | rfl) w (rfl | rfl) o; exacts [self _ o, n o, n (osymm o), self _ o]) with ⟨t, ht, hm⟩ | ⟨z, hz, oz, y, w, P, q, u, hu, o⟩
    · have y2' : 0 < dot (slope p a b (x (Y 2))) (-1 * D, -1) := by
        rw [y2]; simp only [dot]; have := mul_pos (mul_pos a1 D0) D0; linarith
      rcases F.bases t ht with rfl | rfl | rfl | rfl | rfl
      · exact (hm (Y 2) (by simp)).2.2 (F.acY _) ft'.2.1 y2'
      · exact (hm (O 0) (by simp)).1 (by simp)
      · exact (hm (Y 2) (by simp)).2.2 (F.acY _) ft'.2.1 y2'
      · exact (hm (X 2) (by simp)).2.1 (F.acX _) ft.2.1 (by rw [x2]; simp only [dot]; linarith)
      · exact (hm (O 3) (by simp)).1 (by simp)
    · have P := emp P
      rcases hz with rfl | rfl <;> rcases hu with rfl | rfl
      · exact (far (F.acO _) (F.acO _) oz P q o).not_ge (pos _)
      · exact (con y w).1 ⟨oz, P, q, o⟩
      · exact (con y w).2 ⟨oz, P, q, o⟩
      · exact (far (F.acO _) (F.acO _) oz P q o).not_ge (pos _)

/-- **The heights decrease**: `A 1 > A 2 > A 3 > A 0`. -/
theorem order (F : Fig x T p a b h h' k k' s X Y O I A D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    {i : ZMod 4} (hi : i ≠ 0) : A (i + 1) < A i := by
  have key : dot (slope p a b (x (O i))) (slope p a b (x (O (i + 1)))) < 0 := by
    rcases F.contact hx hT hp hB hi with o | ⟨y, w, e | e⟩
    · rw [(orth_iff hp F.ax (F.acO _) (F.acO _)).1 o]; norm_num
    · obtain ⟨r, r0, -, e⟩ := e.multiple hx hp F.ax (F.acO _) (F.acO _)
      rw [dot_comm] at e
      by_contra! c
      have := mul_nonneg r0.le c
      linarith
    · obtain ⟨r, r0, -, e⟩ := e.multiple hx hp F.ax (F.acO _) (F.acO _)
      by_contra! c
      have := mul_nonneg r0.le c
      linarith
  rw [F.outer_dot] at key
  have D0 := F.D0; have a0 := F.A0 i; have a1 := F.A0 (i + 1)
  by_contra! c
  have q1 : 1 ≤ A (i + 1) / A i := (one_le_div a0).2 c
  have q2 : A i / A (i + 1) ≤ 1 := (div_le_one a1).2 c
  have := div_nonneg (sub_nonneg.2 (q2.trans q1)) D0.le
  linarith

/-- **Formula (3) of 051p**: a right angle gives a quadratic equation for the ratio of the heights. -/
theorem ratio_eq (F : Fig x T p a b h h' k k' s X Y O I A D) (hp : p ≠ 0) {i : ZMod 4} (o : Orth x (O i) (O (i + 1))) :
    A i / A (i + 1) - A (i + 1) / A i = D := by
  have e := (orth_iff hp F.ax (F.acO _) (F.acO _)).1 o
  rw [F.outer_dot, div_eq_iff F.D0.ne'] at e
  linarith

/-- **The mirror image**: the two groups change places, `X' i = Y (2-i)`, `Y' j = X (2-j)`, `O' i = O (1-i)`. -/
theorem mirror (F : Fig x T p a b h h' k k' s X Y O I A D) : ∃ a' b' A', Fig x T p a' b' k k' h h' s (fun i => Y (2 - i)) (fun j => X (2 - j))
    (fun i => O (1 - i)) I A' D := by
  have D0 := F.D0
  obtain ⟨σ, σ0, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ * σ * (1 + D ^ 2) = 1 := by
    refine ⟨1 / √(1 + D ^ 2), by positivity, ?_⟩
    have := Real.mul_self_sqrt (show 0 ≤ 1 + D ^ 2 by positivity)
    field_simp
    nlinarith
  have aa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, F.ax.norm_a]; norm_num
  have bb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, F.ax.norm_b]; norm_num
  have ab := F.ax.ab
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.ax.ab
  have unit : ∀ z : E, ⟪z, z⟫_ℝ = 1 → ‖z‖ = 1 := fun z h => by
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  set a' := (-(σ * D)) • a + (-σ) • b with ha'
  set b' := (-σ) • a + (σ * D) • b with hb'
  have ax' : Axes p a' b' := by
    refine ⟨unit _ ?_, unit _ ?_, ?_, ?_, ?_⟩
    · simp only [ha', inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, aa, bb, ba, ab]; linarith
    · simp only [hb', inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, aa, bb, ba, ab]; linarith
    · simp only [ha', hb', inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, aa, bb, ba, ab]; ring
    · simp only [ha', inner_add_right, real_inner_smul_right, F.ax.pa, F.ax.pb]; ring
    · simp only [hb', inner_add_right, real_inner_smul_right, F.ax.pa, F.ax.pb]; ring
  have sl : ∀ y, slope p a' b' y = (-(σ * D) * (slope p a b y).1 + -σ * (slope p a b y).2, -σ * (slope p a b y).1 + σ * D * (slope p a b y).2) := by
    intro y
    unfold slope
    simp only [ha', hb', inner_add_right, real_inner_smul_right]
    ext <;> simp only <;> ring
  obtain ⟨⟨x0, x1, x2, x3⟩, ⟨y0, y1, y2, y3⟩, o0, o1, o2, o3⟩ := F.slopes
  have a0 := F.A0 0; have a1 := F.A0 1; have a2 := F.A0 2; have a3 := F.A0 3
  have top := F.top
  have z : (2 - 0 : ZMod 4) = 2 ∧ (2 - 1 : ZMod 4) = 1 ∧ (2 - 2 : ZMod 4) = 0 ∧ (2 - 3 : ZMod 4) = 3 ∧ (1 - 0 : ZMod 4) = 1 ∧ (1 - 1 : ZMod 4) = 0 ∧
    (1 - 2 : ZMod 4) = 3 ∧ (1 - 3 : ZMod 4) = 2 ∧ (0 + 1 : ZMod 4) = 1 ∧ (1 + 1 : ZMod 4) = 2 ∧ (2 + 1 : ZMod 4) = 3 ∧ (3 + 1 : ZMod 4) = 0 := by decide
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12⟩ := z
  have nsq : ∀ r : ℝ, r / σ = r * σ * (1 + D ^ 2) := by intro r; rw [div_eq_iff σ0.ne']; linear_combination -r * hσ
  refine ⟨a', b', fun i => σ / A (1 - i), ax', ⟨F.hor.2.2.1, F.hor.2.2.2, F.hor.1, F.hor.2.1⟩, F.hs, ⟨F.mate.2, F.mate.1⟩,
    ⟨fun o => F.cross.1 (osymm o), fun o => F.cross.2.2.1 (osymm o), fun o => F.cross.2.1 (osymm o), fun o => F.cross.2.2.2 (osymm o)⟩, F.alone,
    fun g hg => by rcases F.only g hg with e | e | e | e | e <;> simp [e], ?_, ?_, D0, fun i => div_pos σ0 (F.A0 _), ?_, fun i => F.acY _, fun i => F.acX _,
    fun i => F.acO _, F.acI, ?_, ?_, ?_, ?_, fun i => F.freeO _, F.freeI, ?_, ?_, ?_⟩
  · rw [z1, z2, z3, z4]; exact ⟨F.footY.2.1, F.footY.1, F.footY.2.2.1, F.footY.2.2.2⟩
  · rw [z1, z2, z3, z4]; exact ⟨F.footX.2.1, F.footX.1, F.footX.2.2.1, F.footX.2.2.2⟩
  · rw [z5, z6, ← top]; field_simp
  · intro i
    rw [sl, one_div_div]
    rcases four i with rfl | rfl | rfl | rfl
    · rw [z1, z5, y2, rot0, nsq]; ext <;> simp only <;> ring
    · rw [z2, z6, y1, rot1, nsq]; ext <;> simp only <;> ring
    · rw [z3, z7, y0, rot2, nsq]; ext <;> simp only <;> ring
    · rw [z4, z8, y3, rot3, nsq]; ext <;> simp only <;> ring
  · intro i
    rw [sl]
    rcases four i with rfl | rfl | rfl | rfl
    · rw [z9, z2, z5, x1, rot1]; ext <;> simp only <;> ring
    · rw [z10, z3, z6, x0, rot2]; ext <;> simp only <;> ring
    · rw [z11, z4, z7, x3, rot3]; ext <;> simp only <;> ring
    · rw [z12, z1, z8, x2, rot0]; ext <;> simp only <;> ring
  · intro i
    have inv : ∀ α : ℝ, 0 < α → (σ / α + 1 / (σ / α)) / D = σ * (D * α + (α + 1 / α) / D) := by
      intro α α0
      rw [one_div_div, nsq]; field_simp; ring
    have fst : ∀ α : ℝ, 0 < α → σ * α - σ * D * ((α + 1 / α) / D) = -(σ / α) := by intro α α0; field_simp; ring
    rw [sl]
    rcases four i with rfl | rfl | rfl | rfl
    · rw [z5, o1, rot0, inv _ a1]; ext <;> simp only
      · linear_combination fst _ a1
      · ring
    · rw [z6, o0, rot1, inv _ a0]; ext <;> simp only
      · ring
      · linear_combination fst _ a0
    · rw [z7, o3, rot2, inv _ a3]; ext <;> simp only
      · linear_combination -fst _ a3
      · ring
    · rw [z8, o2, rot3, inv _ a2]; ext <;> simp only
      · ring
      · linear_combination -fst _ a2
  · rw [sl, F.sI, z5, one_div_div, nsq, ← top]
    ext <;> simp only <;> field_simp <;> ring
  · intro t ht
    rw [z1, z2, z3, z4, z5, z6, z7, z8]
    have sw : ∀ u v w : V, ({u, v, w} : Finset V) = {v, u, w} := fun u v w => Finset.insert_comm u v _
    rcases F.bases t ht with e | e | e | e | e <;> rw [e]
    · exact Or.inl (sw _ _ _)
    · exact Or.inr (Or.inr (Or.inl (sw _ _ _)))
    · exact Or.inr (Or.inl (sw _ _ _))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (sw _ _ _))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (sw _ _ _))))
  · have := F.memI
    rw [Finset.insert_comm] at this
    rw [z1, z3]; exact this
  · intro i
    have := F.memO (1 - i)
    rw [Finset.insert_comm, show 1 - i + 1 = 2 - i by ring] at this
    rw [show 2 - (i + 1) = 1 - i by ring]; exact this

end Fig

end SixNeighbours
