import ExceptionalProducts.CK31
/-!
# The Conway-Kochen system is rigid even if coincidences are allowed, so sections 3 and 4 apply to it in every frame

`ck_rigid`: any 31 nonzero vectors with the 71 right angles are the Conway-Kochen system in some orthonormal frame.  (For *different* rays this is
known: Trandafir and Cabello, and math-model 035.)  So no map that keeps the right angles puts two rays on one line: the system is stiff
(`ck_stiff`), although nobody knows whether 31 is the minimum.
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

/-- `v` is on axis `i`. -/
def OnAx (v : R3) (i : Fin 3) : Prop := ∃ t : ℝ, t ≠ 0 ∧ ∀ l, v l = t * (if l = i then 1 else 0)

variable {y : Fin 31 → R3}

theorem ax_zero (ho : ∀ k l, ckd k l = 0 → dot (y k) (y l) = 0) {v w : Fin 31} {i : Fin 3} (h : ckd v w = 0) (a : OnAx (y w) i) : y v i = 0 := by
  obtain ⟨t, t0, ht⟩ := a
  have := ho v w h
  unfold dot at this; rw [ht, ht, ht] at this
  fin_cases i <;> simpa [t0] using this

theorem ax_step (ho : ∀ k l, ckd k l = 0 → dot (y k) (y l) = 0) (hn : ∀ k, y k ≠ 0) {v w u : Fin 31} {i j k : Fin 3} (h1 : ckd v w = 0)
    (h2 : ckd v u = 0) (d : i ≠ j ∧ i ≠ k ∧ j ≠ k) (a : OnAx (y w) i) (a' : OnAx (y u) j) : OnAx (y v) k := by
  have z1 := ax_zero ho h1 a; have z2 := ax_zero ho h2 a'
  have d : D i j k := d
  have all : ∀ l, y v l = y v k * (if l = k then 1 else 0) := by
    intro l
    rcases d.cov l with rfl | rfl | rfl
    · rw [z1, ite_eq_right d.2.1, mul_zero]
    · rw [z2, ite_eq_right d.2.2, mul_zero]
    · simp
  exact ⟨y v k, fun h => hn v (funext fun l => by rw [all, h, zero_mul]; rfl), all⟩

/-- Ray 8 has no coordinate 0, or is on axis 2. -/
theorem eight (hn : ∀ k, y k ≠ 0) (ho : ∀ k l, ckd k l = 0 → dot (y k) (y l) = 0) (a15 : OnAx (y 15) 0) (a3 : OnAx (y 3) 1) (a0 : OnAx (y 0) 2) :
    (∀ i, y 8 i ≠ 0) ∨ OnAx (y 8) 2 := by
  have cp := common hn ho
  have no0 : ¬OnAx (y 8) 0 := by
    intro a8
    have a20 := ax_step ho hn (v := 20) (w := 0) (u := 8) (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) a0 a8
    have a30 := ax_step ho hn (v := 30) (w := 3) (u := 8) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) a3 a8
    have a10 := ax_step ho hn (v := 10) (w := 0) (u := 20) (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide) a0 a20
    have a11 := ax_step ho hn (v := 11) (w := 8) (u := 20) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) a8 a20
    have a13 := ax_step ho hn (v := 13) (w := 3) (u := 30) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) a3 a30
    have a14 := ax_step ho hn (v := 14) (w := 3) (u := 11) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) a3 a11
    have a16 := ax_step ho hn (v := 16) (w := 3) (u := 14) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) a3 a14
    have a18 := ax_step ho hn (v := 18) (w := 10) (u := 30) (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) a10 a30
    have a19 := ax_step ho hn (v := 19) (w := 10) (u := 16) (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) a10 a16
    have a21 := ax_step ho hn (v := 21) (w := 10) (u := 18) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) a10 a18
    have a22 := ax_step ho hn (v := 22) (w := 10) (u := 19) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) a10 a19
    have a25 := ax_step ho hn (v := 25) (w := 11) (u := 14) (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) a11 a14
    have a27 := ax_step ho hn (v := 27) (w := 0) (u := 25) (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide) a0 a25
    have a28 := ax_step ho hn (v := 28) (w := 13) (u := 19) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) a13 a19
    have a29 := ax_step ho hn (v := 29) (w := 3) (u := 22) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) a3 a22
    have a1 := ax_step ho hn (v := 1) (w := 15) (u := 25) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) a15 a25
    have a2 := ax_step ho hn (v := 2) (w := 15) (u := 21) (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) a15 a21
    have a4 := ax_step ho hn (v := 4) (w := 2) (u := 11) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) a2 a11
    have a6 := ax_step ho hn (v := 6) (w := 8) (u := 22) (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) a8 a22
    have a7 := ax_step ho hn (v := 7) (w := 1) (u := 15) (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) a1 a15
    have a9 := ax_step ho hn (v := 9) (w := 2) (u := 16) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) a2 a16
    have a12 := ax_step ho hn (v := 12) (w := 7) (u := 9) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) a7 a9
    obtain ⟨t, t0, ht⟩ := a15
    have := ax_zero ho (v := 15) (w := 4) (i := 0) (by decide) a4
    rw [ht] at this; simp [t0] at this
  have no1 : ¬OnAx (y 8) 1 := by
    intro a8
    have a6 := ax_step ho hn (v := 6) (w := 8) (u := 15) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) a8 a15
    have a20 := ax_step ho hn (v := 20) (w := 0) (u := 8) (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide) a0 a8
    have a5 := ax_step ho hn (v := 5) (w := 6) (u := 15) (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) a6 a15
    have a10 := ax_step ho hn (v := 10) (w := 0) (u := 20) (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) a0 a20
    have a11 := ax_step ho hn (v := 11) (w := 8) (u := 20) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) a8 a20
    have a14 := ax_step ho hn (v := 14) (w := 3) (u := 11) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) a3 a11
    have a16 := ax_step ho hn (v := 16) (w := 3) (u := 14) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) a3 a14
    have a19 := ax_step ho hn (v := 19) (w := 10) (u := 16) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) a10 a16
    have a21 := ax_step ho hn (v := 21) (w := 10) (u := 14) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) a10 a14
    have a22 := ax_step ho hn (v := 22) (w := 6) (u := 10) (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide) a6 a10
    have a23 := ax_step ho hn (v := 23) (w := 5) (u := 16) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) a5 a16
    have a25 := ax_step ho hn (v := 25) (w := 11) (u := 14) (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) a11 a14
    have a27 := ax_step ho hn (v := 27) (w := 0) (u := 23) (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) a0 a23
    have a29 := ax_step ho hn (v := 29) (w := 3) (u := 22) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) a3 a22
    have a1 := ax_step ho hn (v := 1) (w := 15) (u := 25) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) a15 a25
    have a2 := ax_step ho hn (v := 2) (w := 15) (u := 21) (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) a15 a21
    have a4 := ax_step ho hn (v := 4) (w := 2) (u := 11) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) a2 a11
    have a7 := ax_step ho hn (v := 7) (w := 1) (u := 15) (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) a1 a15
    have a9 := ax_step ho hn (v := 9) (w := 2) (u := 16) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) a2 a16
    have a12 := ax_step ho hn (v := 12) (w := 7) (u := 9) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) a7 a9
    obtain ⟨t, t0, ht⟩ := a15
    have := ax_zero ho (v := 15) (w := 4) (i := 0) (by decide) a4
    rw [ht] at this; simp [t0] at this
  obtain ⟨p, hp⟩ : ∃ p, y 8 0 = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, y 8 1 = q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, y 8 2 = r := ⟨_, rfl⟩
  have y8 : ∀ l, y 8 l = 1 * (![p, q, r] : R3) l := by
    intro l; fin_cases l <;> simp [hp, hq, hr]
  have ax : ∀ {k i} {v : R3} {a c : ℝ}, a ≠ 0 → c ≠ 0 → (∀ l, y k l = a * v l) → (∀ l, v l = c * if l = i then 1 else 0) → OnAx (y k) i :=
    fun h h' e e' => ⟨_, mul_ne_zero h h', fun l => by rw [e, e', mul_assoc]⟩
  -- the ends of the two last right angles on one axis
  have bad : ∀ {k l i}, ckd k l = 0 → OnAx (y k) i → OnAx (y l) i → False := by
    intro k l i h ⟨t, t0, ht⟩ a'
    have := ax_zero ho h a'; rw [ht] at this; simp [t0] at this
  by_cases p0 : p = 0 <;> by_cases q0 : q = 0 <;> by_cases r0 : r = 0
  · exact absurd (funext fun l => by rw [y8]; fin_cases l <;> simp [p0, q0, r0]) (hn 8)
  · right; exact ⟨r, r0, fun l => by rw [y8]; fin_cases l <;> simp [p0, q0]⟩
  · exact absurd ⟨q, q0, fun l => by rw [y8]; fin_cases l <;> simp [p0, r0]⟩ no1
  · -- `(0, q, r)`
    exfalso
    obtain ⟨c15, d15, y15⟩ := a15; obtain ⟨c3, d3, y3⟩ := a3; obtain ⟨c0, d0, y0⟩ := a0
    subst p0
    obtain ⟨c6, d6, y6⟩ := cp 6 8 15 _ _ ![0, r, -q] _ _ (by decide) (by decide) one_ne_zero d15 y8 y15 (by simp) (by simp) (by simp) (by simp [r0])
    obtain ⟨c20, d20, y20⟩ := cp 20 0 8 _ _ ![-q, 0, 0] _ _ (by decide) (by decide) d0 one_ne_zero y0 y8 (by simp) (by simp) (by simp) (by simp [q0])
    obtain ⟨c10, d10, y10⟩ := cp 10 20 0 _ _ ![0, q, 0] _ _ (by decide) (by decide) d20 d0 y20 y0 (by simp) (by simp) (by simp) (by simp [q0])
    obtain ⟨c11, d11, y11⟩ := cp 11 8 20 _ _ ![0, -(r * q), q ^ 2] _ _ (by decide) (by decide) one_ne_zero d20 y8 y20
      (by simp) (by simp) (by simp; ring) (by simp [q0])
    obtain ⟨c4, d4, y4⟩ := cp 4 11 15 _ _ ![0, q ^ 2, r * q] _ _ (by decide) (by decide) d11 d15 y11 y15 (by simp) (by simp) (by simp) (by simp [q0])
    obtain ⟨c22, d22, y22⟩ := cp 22 6 10 _ _ ![q ^ 2, 0, 0] _ _ (by decide) (by decide) d6 d10 y6 y10 (by simp; ring) (by simp) (by simp) (by simp [q0])
    obtain ⟨c19, d19, y19⟩ := cp 19 4 10 _ _ ![-(r * q ^ 2), 0, 0] _ _ (by decide) (by decide) d4 d10 y4 y10 (by simp; ring) (by simp) (by simp) (by simp [q0, r0])
    exact bad (k := 19) (l := 22) (i := 0) (by decide) (ax d19 (c := -(r * q ^ 2)) (by simp [q0, r0]) y19 fun l => by fin_cases l <;> simp)
      (ax d22 (c := q ^ 2) (by simp [q0]) y22 fun l => by fin_cases l <;> simp)
  · exact absurd ⟨p, p0, fun l => by rw [y8]; fin_cases l <;> simp [q0, r0]⟩ no0
  · -- `(p, 0, r)`
    exfalso
    obtain ⟨c15, d15, y15⟩ := a15; obtain ⟨c3, d3, y3⟩ := a3; obtain ⟨c0, d0, y0⟩ := a0
    subst q0
    obtain ⟨c20, d20, y20⟩ := cp 20 0 8 _ _ ![0, p, 0] _ _ (by decide) (by decide) d0 one_ne_zero y0 y8 (by simp) (by simp) (by simp) (by simp [p0])
    obtain ⟨c10, d10, y10⟩ := cp 10 20 0 _ _ ![p, 0, 0] _ _ (by decide) (by decide) d20 d0 y20 y0 (by simp) (by simp) (by simp) (by simp [p0])
    obtain ⟨c11, d11, y11⟩ := cp 11 8 20 _ _ ![-(r * p), 0, p ^ 2] _ _ (by decide) (by decide) one_ne_zero d20 y8 y20
      (by simp) (by simp) (by simp; ring) (by simp [p0])
    obtain ⟨c4, d4, y4⟩ := cp 4 11 15 _ _ ![0, p ^ 2, 0] _ _ (by decide) (by decide) d11 d15 y11 y15 (by simp) (by simp) (by simp) (by simp [p0])
    obtain ⟨c14, d14, y14⟩ := cp 14 3 11 _ _ ![p ^ 2, 0, r * p] _ _ (by decide) (by decide) d3 d11 y3 y11 (by simp) (by simp) (by simp) (by simp [p0])
    obtain ⟨c16, d16, y16⟩ := cp 16 3 14 _ _ ![r * p, 0, -p ^ 2] _ _ (by decide) (by decide) d3 d14 y3 y14 (by simp) (by simp) (by simp) (by simp [p0])
    have a19 : OnAx (y 19) 2 := ax_step ho hn (v := 19) (w := 4) (u := 10) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
      (ax d4 (c := p ^ 2) (by simp [p0]) y4 fun l => by fin_cases l <;> simp) (ax d10 (c := p) p0 y10 fun l => by fin_cases l <;> simp)
    have := ax_zero ho (v := 16) (w := 19) (i := 2) (by decide) a19
    rw [y16] at this; simp [d16, p0] at this
  · -- `(p, q, 0)`
    exfalso
    have b15 := a15; have b3 := a3
    obtain ⟨c15, d15, y15⟩ := a15; obtain ⟨c3, d3, y3⟩ := a3; obtain ⟨c0, d0, y0⟩ := a0
    subst r0
    obtain ⟨c20, d20, y20⟩ := cp 20 0 8 _ _ ![-q, p, 0] _ _ (by decide) (by decide) d0 one_ne_zero y0 y8 (by simp) (by simp) (by simp) (by simp [p0])
    obtain ⟨c10, d10, y10⟩ := cp 10 20 0 _ _ ![p, q, 0] _ _ (by decide) (by decide) d20 d0 y20 y0 (by simp) (by simp) (by simp) (by simp [p0])
    have Z0 : p ^ 2 + q ^ 2 ≠ 0 := by positivity
    obtain ⟨c11, d11, y11⟩ := cp 11 8 20 _ _ ![0, 0, p ^ 2 + q ^ 2] _ _ (by decide) (by decide) one_ne_zero d20 y8 y20
      (by simp) (by simp) (by simp; ring) (by simp [Z0])
    have a11 : OnAx (y 11) 2 := ax d11 (c := p ^ 2 + q ^ 2) Z0 y11 fun l => by fin_cases l <;> simp
    have a4 : OnAx (y 4) 1 := ax_step ho hn (v := 4) (w := 11) (u := 15) (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) a11 b15
    have a14 : OnAx (y 14) 0 := ax_step ho hn (v := 14) (w := 3) (u := 11) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) b3 a11
    have a16 : OnAx (y 16) 2 := ax_step ho hn (v := 16) (w := 3) (u := 14) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) b3 a14
    obtain ⟨c4, d4, y4⟩ := a4
    obtain ⟨c19, d19, y19⟩ := cp 19 4 10 _ _ ![0, 0, -p] _ _ (by decide) (by decide) d4 d10 y4 y10 (by simp) (by simp) (by simp) (by simp [p0])
    exact bad (k := 19) (l := 16) (i := 2) (by decide) (ax d19 (c := -p) (by simp [p0]) y19 fun l => by fin_cases l <;> simp) a16
  · left
    intro i; fin_cases i
    · exact fun h => p0 (hp ▸ h)
    · exact fun h => q0 (hq ▸ h)
    · exact fun h => r0 (hr ▸ h)

/-- The reflection in the coordinate plane 2 permutes the 31 rays: ray `flip k`. -/
def flip : Fin 31 → Fin 31 := ![0, 5, 4, 3, 2, 1, 7, 6, 12, 11, 10, 9, 8, 17, 16, 15, 14, 13, 22, 21, 20, 19, 18, 25, 24, 23, 28, 27, 26, 30, 29]

theorem flip_ok : (∀ k l, ckd k l = 0 → ckd (flip k) (flip l) = 0) ∧ (∀ k, flip (flip k) = k) ∧ flip 15 = 15 ∧ flip 3 = 3 ∧ flip 0 = 0 ∧ flip 12 = 8 ∧ flip 8 = 12 := by
  decide +kernel

/-- In the plane: `a ⊥ u ⊥ c ⊥ d`, and `w = (0, s, t)` orthogonal to `a` and `d`, then `s = 0`. -/
theorem plane_chain {a u c d w : R3} (a2 : a 2 = 0) (u2 : u 2 = 0) (c2 : c 2 = 0) (d2 : d 2 = 0) (w0 : w 0 = 0) (na : a ≠ 0) (nu : u ≠ 0)
    (nc : c ≠ 0) (nd : d ≠ 0) (h1 : dot a u = 0) (h2 : dot u c = 0) (h3 : dot c d = 0) (h4 : dot w a = 0) (h5 : dot w d = 0) : w 1 = 0 := by
  by_contra s
  unfold dot at *
  rw [w0, a2] at h4; rw [w0, d2] at h5; rw [a2] at h1; rw [u2] at h2; rw [c2] at h3
  have a1 : a 1 = 0 := by simpa [s] using h4
  have d1 : d 1 = 0 := by simpa [s] using h5
  have ext0 : ∀ v : R3, v 0 = 0 → v 1 = 0 → v 2 = 0 → v = 0 := fun v h h' h'' => by funext l; fin_cases l <;> assumption
  have a0 : a 0 ≠ 0 := fun h => na (ext0 _ h a1 a2)
  have d0 : d 0 ≠ 0 := fun h => nd (ext0 _ h d1 d2)
  have u0 : u 0 = 0 := by rw [a1] at h1; simpa [a0] using h1
  have c0 : c 0 = 0 := by rw [d1] at h3; simpa [d0] using h3
  have u1 : u 1 ≠ 0 := fun h => nu (ext0 _ u0 h u2)
  have c1 : c 1 ≠ 0 := fun h => nc (ext0 _ c0 h c2)
  rw [u0, c0] at h2; simp [u1, c1] at h2

/-- Rays 8 and 12 are not both on axis 2. -/
theorem not_both (hn : ∀ k, y k ≠ 0) (ho : ∀ k l, ckd k l = 0 → dot (y k) (y l) = 0) (a15 : OnAx (y 15) 0) (a3 : OnAx (y 3) 1) (a0 : OnAx (y 0) 2)
    (a8 : OnAx (y 8) 2) (a12 : OnAx (y 12) 2) : False := by
  have a6 := ax_step ho hn (v := 6) (w := 8) (u := 15) (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) a8 a15
  have a7 := ax_step ho hn (v := 7) (w := 12) (u := 15) (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) a12 a15
  have a29 := ax_step ho hn (v := 29) (w := 3) (u := 12) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) a3 a12
  have a30 := ax_step ho hn (v := 30) (w := 3) (u := 8) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) a3 a8
  have a1 := ax_step ho hn (v := 1) (w := 7) (u := 15) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) a7 a15
  have a5 := ax_step ho hn (v := 5) (w := 6) (u := 15) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) a6 a15
  have a13 := ax_step ho hn (v := 13) (w := 3) (u := 30) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) a3 a30
  have a17 := ax_step ho hn (v := 17) (w := 3) (u := 29) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) a3 a29
  have a18 := ax_step ho hn (v := 18) (w := 7) (u := 30) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) a7 a30
  have a22 := ax_step ho hn (v := 22) (w := 6) (u := 29) (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) a6 a29
  have z9 := ax_zero ho (v := 9) (w := 12) (i := 2) (by decide) a12
  have z10 := ax_zero ho (v := 10) (w := 0) (i := 2) (by decide) a0
  have z11 := ax_zero ho (v := 11) (w := 8) (i := 2) (by decide) a8
  have z19 := ax_zero ho (v := 19) (w := 22) (i := 2) (by decide) a22
  have z20 := ax_zero ho (v := 20) (w := 0) (i := 2) (by decide) a0
  have z21 := ax_zero ho (v := 21) (w := 18) (i := 2) (by decide) a18
  have w2 := ax_zero ho (v := 2) (w := 15) (i := 0) (by decide) a15
  have w4 := ax_zero ho (v := 4) (w := 15) (i := 0) (by decide) a15
  have s2 := plane_chain z9 z20 z10 z21 w2 (hn _) (hn _) (hn _) (hn _) (ho 9 20 (by decide)) (ho 20 10 (by decide)) (ho 10 21 (by decide)) (ho 2 9 (by decide)) (ho 2 21 (by decide))
  have s4 := plane_chain z11 z20 z10 z19 w4 (hn _) (hn _) (hn _) (hn _) (ho 11 20 (by decide)) (ho 20 10 (by decide)) (ho 10 19 (by decide)) (ho 4 11 (by decide)) (ho 4 19 (by decide))
  have h := ho 2 4 (by decide)
  unfold dot at h; rw [w2, s2] at h
  have n : ∀ k, y k 0 = 0 → y k 1 = 0 → y k 2 ≠ 0 := fun k h h' h'' => hn k (funext fun l => by fin_cases l <;> assumption)
  simp [n 2 w2 s2, n 4 w4 s4] at h

/-! ### Rigidity -/

/-- Three orthonormal vectors are a frame. -/
theorem frame_of {v : Fin 3 → E} (hv : Orthonormal ℝ v) : ∃ b : OrthonormalBasis (Fin 3) ℝ E, ∀ i, b i = v i := by
  have c : Fintype.card (Fin 3) = Module.finrank ℝ E := by simp
  let B := basisOfOrthonormalOfCardEqFinrank hv c
  have hB : (B : Fin 3 → E) = v := coe_basisOfOrthonormalOfCardEqFinrank hv c
  refine ⟨B.toOrthonormalBasis (by rw [hB]; exact hv), fun i => ?_⟩
  rw [Module.Basis.coe_toOrthonormalBasis, hB]

/-- Coordinates: with rays 15, 3, 0 on the axes everything is determined up to lengths and signs of the axes. -/
theorem ck_determined (hn : ∀ k, y k ≠ 0) (ho : ∀ k l, ckd k l = 0 → dot (y k) (y l) = 0) (a15 : OnAx (y 15) 0) (a3 : OnAx (y 3) 1)
    (a0 : OnAx (y 0) 2) : ∃ ε : Fin 3 → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ k, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, y k i = r * (ε i * ck31 k i) := by
  have conv : ∀ {v : R3} {i : Fin 3} {n : R3}, OnAx v i → (∀ l, n l = if l = i then 1 else 0) → ∃ t : ℝ, t ≠ 0 ∧ ∀ l, v l = t * n l :=
    fun ⟨t, t0, h⟩ e => ⟨t, t0, fun l => by rw [h, e]⟩
  have e0 : ∀ l : Fin 3, (![1, 0, 0] : R3) l = if l = 0 then 1 else 0 := fun l => by fin_cases l <;> simp
  have e1 : ∀ l : Fin 3, (![0, 1, 0] : R3) l = if l = 1 then 1 else 0 := fun l => by fin_cases l <;> simp
  have e2 : ∀ l : Fin 3, (![0, 0, 1] : R3) l = if l = 2 then 1 else 0 := fun l => by fin_cases l <;> simp
  rcases eight hn ho a15 a3 a0 with g | a8
  · exact ck_core hn ho (conv a15 e0) (conv a3 e1) (conv a0 e2) g
  · obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := flip_ok
    have hn' : ∀ k, (y ∘ flip) k ≠ 0 := fun k => hn _
    have ho' : ∀ k l, ckd k l = 0 → dot ((y ∘ flip) k) ((y ∘ flip) l) = 0 := fun k l h => ho _ _ (f1 k l h)
    have a15' : OnAx ((y ∘ flip) 15) 0 := by show OnAx (y (flip 15)) 0; rw [f3]; exact a15
    have a3' : OnAx ((y ∘ flip) 3) 1 := by show OnAx (y (flip 3)) 1; rw [f4]; exact a3
    have a0' : OnAx ((y ∘ flip) 0) 2 := by show OnAx (y (flip 0)) 2; rw [f5]; exact a0
    rcases eight hn' ho' a15' a3' a0' with g | a12
    · -- then ray 8 has no coordinate 0 either
      obtain ⟨ε, he, H⟩ := ck_core hn' ho' (conv a15' e0) (conv a3' e1) (conv a0' e2) g
      exfalso
      obtain ⟨r, r0, hr⟩ := H 12
      have k := hr 0
      have k : y (flip 12) 0 = _ := k
      rw [f6] at k
      obtain ⟨t, -, ht⟩ := a8
      rw [ht, show ck31 12 0 = 1 by decide] at k
      have : r = 0 := by rcases he 0 with h | h <;> rw [h] at k <;> simpa using k.symm
      exact r0 this
    · have a12 : OnAx (y (flip 8)) 2 := a12
      rw [f7] at a12
      exact (not_both hn ho a15 a3 a0 a8 a12).elim

/-- **Rigidity with coincidences allowed**: 31 nonzero vectors with the 71 right angles of Conway and Kochen (more right angles and parallel
vectors are allowed) are the Conway-Kochen system in some orthonormal frame, up to lengths. -/
theorem ck_rigid {z : Fin 31 → E} (hn : ∀ k, z k ≠ 0) (ho : ∀ k l, ckd k l = 0 → ⟪z k, z l⟫_ℝ = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E, ∀ k, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, co b (z k) i = r * ck31 k i := by
  let s : Fin 3 → Fin 31 := ![15, 3, 0]
  have hs : ∀ i j, i ≠ j → ckd (s i) (s j) = 0 := by decide +kernel
  obtain ⟨b, hb⟩ := frame_of (v := fun i => ‖z (s i)‖⁻¹ • z (s i)) (by
    refine ⟨fun i => ?_, fun i j ne => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hn _))]
    · show ⟪‖z (s i)‖⁻¹ • z (s i), ‖z (s j)‖⁻¹ • z (s j)⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right, ho _ _ (hs i j ne)]; simp)
  have ax : ∀ i, OnAx (co b (z (s i))) i := by
    intro i
    refine ⟨‖z (s i)‖, norm_ne_zero_iff.2 (hn _), fun l => ?_⟩
    have : z (s i) = ‖z (s i)‖ • b i := by rw [hb, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hn _)), one_smul]
    unfold co
    nth_rewrite 1 [this]
    rw [real_inner_smul_right, b.inner_eq_ite]
  obtain ⟨ε, he, H⟩ := ck_determined (y := fun k => co b (z k)) (fun k => co_ne b (hn k)) (fun k l h => (orth_iff b _ _).1 (ho k l h)) (ax 0) (ax 1) (ax 2)
  have ee : ∀ i, ε i * ε i = 1 := fun i => by rcases he i with h | h <;> rw [h] <;> norm_num
  obtain ⟨b', hb'⟩ := frame_of (v := fun i => ε i • b i) (by
    refine ⟨fun i => ?_, fun i j ne => ?_⟩
    · rw [norm_smul, b.norm_eq_one, mul_one]; rcases he i with h | h <;> rw [h] <;> simp
    · show ⟪ε i • b i, ε j • b j⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right, b.inner_eq_zero ne]; simp)
  refine ⟨b', fun k => ?_⟩
  obtain ⟨r, r0, hr⟩ := H k
  refine ⟨r, r0, fun i => ?_⟩
  unfold co
  rw [hb', real_inner_smul_left]
  have : ⟪b i, z k⟫_ℝ = _ := hr i
  rw [this]; linear_combination (r * ck31 k i) * ee i

/-- The 31 rays in the frame `b`. -/
noncomputable def ckRays (b : OrthonormalBasis (Fin 3) ℝ E) (k : Fin 31) : E := vec b fun i => ck31 k i

theorem co_ckRays (b : OrthonormalBasis (Fin 3) ℝ E) (k : Fin 31) (i : Fin 3) : co b (ckRays b k) i = ck31 k i := by
  unfold ckRays; rw [co_vec]

theorem ckRays_orth (b : OrthonormalBasis (Fin 3) ℝ E) (k l : Fin 31) : ⟪ckRays b k, ckRays b l⟫_ℝ = 0 ↔ ckd k l = 0 := by
  rw [orth_iff b]; unfold dot ckd; simp only [co_ckRays]; exact_mod_cast Iff.rfl

/-- Three neighbours of each ray. -/
def nb3 : Fin 31 → Fin 31 × Fin 31 × Fin 31 := ![(3, 10, 15), (7, 15, 25), (4, 9, 15), (0, 13, 14), (2, 11, 15), (6, 15, 23), (5, 8, 15), (1, 12, 15), (6, 11, 20), (2, 12, 16), (0, 18, 19), (4, 8, 14), (7, 9, 20), (3, 28, 30), (3, 11, 16), (0, 1, 2), (3, 9, 14), (3, 26, 29), (7, 10, 21), (4, 10, 16), (0, 8, 9), (2, 10, 14), (6, 10, 19), (5, 9, 16), (0, 26, 27), (1, 11, 14), (2, 17, 21), (0, 23, 24), (4, 13, 19), (3, 12, 17), (3, 8, 13)]

theorem nb3_ok : ∀ v, ckd v (nb3 v).1 = 0 ∧ ckd v (nb3 v).2.1 = 0 ∧ ckd v (nb3 v).2.2 = 0 ∧ (nb3 v).1 ≠ (nb3 v).2.1 ∧ (nb3 v).1 ≠ (nb3 v).2.2 ∧
    (nb3 v).2.1 ≠ (nb3 v).2.2 := by decide +kernel

theorem ck_third (v a c : Fin 31) : ∃ u, ckd v u = 0 ∧ u ≠ a ∧ u ≠ c := by
  obtain ⟨h1, h2, h3, n1, n2, n3⟩ := nb3_ok v
  by_contra no
  push Not at no
  have k1 := no _ h1; have k2 := no _ h2; have k3 := no _ h3
  grind

/-- **The Conway-Kochen system is stiff**: all of sections 3 and 4 that needs `Stiff` holds for it, in every frame. -/
theorem ck_stiff (b : OrthonormalBasis (Fin 3) ℝ E) : Stiff (ckRays b) where
  ne_zero := fun k h => by
    have : ∀ i, (ck31 k i : ℝ) = 0 := fun i => by rw [← co_ckRays b, h]; simp [co]
    rcases ck_nonzero k with q | q | q <;> exact q (by exact_mod_cast this _)
  third := fun v a c => by
    obtain ⟨u, h, h'⟩ := ck_third v a c
    exact ⟨u, (ckRays_orth b v u).2 h, h'⟩
  noCollapse := by
    intro y h0 ho v w ne r e
    obtain ⟨b', H⟩ := ck_rigid h0 fun k l h => ho k l ((ckRays_orth b k l).2 h)
    obtain ⟨s, s0, hs⟩ := H v; obtain ⟨t, t0, ht⟩ := H w
    apply ne
    apply ck_different
    intro i j
    have k : ∀ i, t * ck31 w i = r * (s * ck31 v i) := fun i => by rw [← ht, ← hs, e, co_smul]
    have : (ck31 v i : ℝ) * ck31 w j = ck31 v j * ck31 w i := by
      apply mul_left_cancel₀ t0; linear_combination ck31 v i * k j - ck31 v j * k i
    exact_mod_cast this

end ExceptionalProducts
