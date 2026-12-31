import ThreeCentres.Checker
import ThreeTerminals.Reduce

/-!
# Four patterns of right angles that no rays have

`cycle4`, `corner`, `twoStars` are the geometric steps of 056bs (sections 2, 3 and 1); `twoHalves` is section 2 of 056bt.
The labels are numbers; the letters are given in the comments.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting StarsApart

namespace ThreeCentres.Check

/-- 056bt, section 2: `u v w X p a a' Y q b b'` = `0 … 10`.  Bases `uvw, Xvp, Xaa', Ywq, Ybb'`, and `a' ⟂ q`, `b' ⟂ p`, `a ⟂ b`. -/
def twoHalves : Pat := ⟨11, [(0, 1), (0, 2), (1, 2), (3, 1), (3, 4), (1, 4), (3, 5), (3, 6), (5, 6), (7, 2), (7, 8), (2, 8), (7, 9), (7, 10), (9, 10),
  (6, 8), (10, 4), (5, 9)]⟩

/-- 056bs, section 2: `X a₀ a₁ a₂ a₃ Y b₀ b₁ b₂ b₃` = `0 … 9`.  Bases `Xa₀a₁, Xa₂a₃, Yb₀b₁, Yb₂b₃` with a ring of four contacts. -/
def cycle4 : Pat := ⟨10, [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (5, 6), (5, 7), (6, 7), (5, 8), (5, 9), (8, 9), (1, 6), (7, 3), (4, 8), (9, 2)]⟩

/-- 056bs, section 3: `X Y Z H U V a a' b b' e e' l r` = `0 … 13`.  Bases `XHU, Xaa', YHV, Ybb', Zee', Zlr`, and `H ⟂ e`, `U ⟂ l`, `V ⟂ r`, `a' ⟂ e'`,
`b' ⟂ e'`, `a ⟂ b`. -/
def corner : Pat := ⟨14, [(0, 3), (0, 4), (3, 4), (0, 6), (0, 7), (6, 7), (1, 3), (1, 5), (3, 5), (1, 8), (1, 9), (8, 9), (2, 10), (2, 11), (10, 11),
  (2, 12), (2, 13), (12, 13), (3, 10), (4, 12), (5, 13), (7, 11), (9, 11), (6, 8)]⟩

/-- 056br: `X f h Y a a' b b' Z c c' d d'` = `0 … 12`.  Bases `Xfh, Yaa', Ybb', Zcc', Zdd'`; `f ⟂ a, c`, `a' ⟂ c'`; `h ⟂ b, d`, `b' ⟂ d'`: neither `f` nor `h`
can be 1 with `Y = Z = 0`. -/
def twoStars : Pat := ⟨13, [(1, 2), (3, 4), (3, 5), (4, 5), (3, 6), (3, 7), (6, 7), (8, 9), (8, 10), (9, 10), (8, 11), (8, 12), (11, 12),
  (1, 4), (1, 9), (5, 10), (2, 6), (2, 11), (7, 12)]⟩

theorem self_pos {a : E} (h : a ≠ 0) : 0 < ⟪a, a⟫_ℝ := BowTies.inner_self_pos h

/-- `a, a', X` pairwise perpendicular and `v ⟂ a'`: then `v` minus its `X`-part is a multiple of `a`. -/
theorem split_plane {X a a' v : E} (hX : X ≠ 0) (ha : a ≠ 0) (ha' : a' ≠ 0) (Xa : ⟪X, a⟫_ℝ = 0) (Xa' : ⟪X, a'⟫_ℝ = 0) (aa' : ⟪a, a'⟫_ℝ = 0)
    (va' : ⟪v, a'⟫_ℝ = 0) (w : E) : ⟪v, w⟫_ℝ = ⟪v, X⟫_ℝ * ⟪w, X⟫_ℝ / ⟪X, X⟫_ℝ + ⟪v, a⟫_ℝ * ⟪w, a⟫_ℝ / ⟪a, a⟫_ℝ := by
  rw [ThreeTerminals.parseval hX ha ha' Xa Xa' aa' v w, va', zero_mul, zero_div, add_zero]

/-- `v ⟂ a'` and `w ⟂ b'` with `a ⟂ b` : the identity behind both sign arguments. -/
theorem sign_identity {X a a' Y b b' v w : E} (hX : X ≠ 0) (ha : a ≠ 0) (ha' : a' ≠ 0) (Xa : ⟪X, a⟫_ℝ = 0) (Xa' : ⟪X, a'⟫_ℝ = 0)
    (aa' : ⟪a, a'⟫_ℝ = 0) (va' : ⟪v, a'⟫_ℝ = 0) (hY : Y ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) (Yb : ⟪Y, b⟫_ℝ = 0) (Yb' : ⟪Y, b'⟫_ℝ = 0) (bb' : ⟪b, b'⟫_ℝ = 0)
    (wb' : ⟪w, b'⟫_ℝ = 0) (ab : ⟪a, b⟫_ℝ = 0) :
    ⟪v, w⟫_ℝ - ⟪v, X⟫_ℝ * ⟪w, X⟫_ℝ / ⟪X, X⟫_ℝ - ⟪v, Y⟫_ℝ * ⟪w, Y⟫_ℝ / ⟪Y, Y⟫_ℝ + ⟪v, X⟫_ℝ * ⟪w, Y⟫_ℝ * ⟪X, Y⟫_ℝ / (⟪X, X⟫_ℝ * ⟪Y, Y⟫_ℝ) = 0 := by
  have h1 := split_plane hX ha ha' Xa Xa' aa' va' w
  have h2 := split_plane hY hb hb' Yb Yb' bb' wb' a
  have h4 := split_plane hX ha ha' Xa Xa' aa' va' Y
  have pX := (self_pos hX).ne'
  have pY := (self_pos hY).ne'
  have pa := (self_pos ha).ne'
  rw [ab, mul_zero, zero_div, add_zero] at h2
  rw [real_inner_comm X Y] at h4
  rw [real_inner_comm a Y] at h4
  rw [h1, h2, h4]
  field_simp
  ring

theorem twoHalves_bad : twoHalves.Bad := by
  intro z h0 hn h
  have o : ∀ i j, (i, j) ∈ twoHalves.E → ⟪z i, z j⟫_ℝ = 0 := fun i j m => h (i, j) m
  have nz : ∀ i < 11, z i ≠ 0 := h0
  have ne : ∀ i < 11, ∀ j < 11, i ≠ j → ∀ r : ℝ, z j ≠ r • z i := hn
  have I := sign_identity (X := z 3) (a := z 5) (a' := z 6) (Y := z 7) (b := z 9) (b' := z 10) (v := z 8) (w := z 4) (nz _ (by decide)) (nz _ (by decide))
    (nz _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (sy (o _ _ (by decide))) (nz _ (by decide)) (nz _ (by decide))
    (nz _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (sy (o 10 4 (by decide))) (o _ _ (by decide))
  -- coordinates in the frame u, v, w
  have F : ∀ s t : E, ⟪s, t⟫_ℝ = ⟪s, z 0⟫_ℝ * ⟪t, z 0⟫_ℝ / ⟪z 0, z 0⟫_ℝ + ⟪s, z 1⟫_ℝ * ⟪t, z 1⟫_ℝ / ⟪z 1, z 1⟫_ℝ + ⟪s, z 2⟫_ℝ * ⟪t, z 2⟫_ℝ / ⟪z 2, z 2⟫_ℝ :=
    ThreeTerminals.parseval (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide))
  have X1 : ⟪z 3, z 1⟫_ℝ = 0 := o _ _ (by decide)
  have p1 : ⟪z 4, z 1⟫_ℝ = 0 := sy (o _ _ (by decide))
  have Y2 : ⟪z 7, z 2⟫_ℝ = 0 := o _ _ (by decide)
  have q2 : ⟪z 8, z 2⟫_ℝ = 0 := sy (o _ _ (by decide))
  have e1 : ⟪z 8, z 4⟫_ℝ = ⟪z 8, z 0⟫_ℝ * ⟪z 4, z 0⟫_ℝ / ⟪z 0, z 0⟫_ℝ := by rw [F, p1, q2]; ring
  have e2 : ⟪z 8, z 3⟫_ℝ = ⟪z 8, z 0⟫_ℝ * ⟪z 3, z 0⟫_ℝ / ⟪z 0, z 0⟫_ℝ := by rw [F, X1, q2]; ring
  have e3 : ⟪z 4, z 7⟫_ℝ = ⟪z 4, z 0⟫_ℝ * ⟪z 7, z 0⟫_ℝ / ⟪z 0, z 0⟫_ℝ := by rw [F, p1, Y2]; ring
  have e4 : ⟪z 3, z 7⟫_ℝ = ⟪z 3, z 0⟫_ℝ * ⟪z 7, z 0⟫_ℝ / ⟪z 0, z 0⟫_ℝ := by rw [F, X1, Y2]; ring
  have e5 : ⟪z 4, z 3⟫_ℝ = 0 := sy (o _ _ (by decide))
  have e6 : ⟪z 8, z 7⟫_ℝ = 0 := sy (o _ _ (by decide))
  have q0 : ⟪z 8, z 0⟫_ℝ ≠ 0 := fun e => by
    obtain ⟨r, -, hr⟩ := StarsApart.par (nz 0 (by decide)) (nz 2 (by decide)) (o 0 2 (by decide)) (nz 1 (by decide)) (nz 8 (by decide)) (sy (o 0 1 (by decide)))
      (o 1 2 (by decide)) e q2
    exact ne 1 (by decide) 8 (by decide) (by decide) r hr
  have p0 : ⟪z 4, z 0⟫_ℝ ≠ 0 := fun e => by
    obtain ⟨r, -, hr⟩ := StarsApart.par (nz 0 (by decide)) (nz 1 (by decide)) (o 0 1 (by decide)) (nz 2 (by decide)) (nz 4 (by decide)) (sy (o 0 2 (by decide)))
      (sy (o 1 2 (by decide))) e p1
    exact ne 2 (by decide) 4 (by decide) (by decide) r hr
  rw [e5, e6, mul_zero, zero_mul, zero_div, zero_div, sub_zero, sub_zero, e1, e2, e3, e4] at I
  have P0 := self_pos (nz 0 (by decide))
  have PX := self_pos (nz 3 (by decide))
  have PY := self_pos (nz 7 (by decide))
  have key : ⟪z 8, z 0⟫_ℝ * ⟪z 4, z 0⟫_ℝ / ⟪z 0, z 0⟫_ℝ * (1 + (⟪z 3, z 0⟫_ℝ * ⟪z 7, z 0⟫_ℝ / ⟪z 0, z 0⟫_ℝ) ^ 2 / (⟪z 3, z 3⟫_ℝ * ⟪z 7, z 7⟫_ℝ)) = 0 := by
    rw [← I]; field_simp
  rcases mul_eq_zero.1 key with k | k
  · exact div_ne_zero (mul_ne_zero q0 p0) P0.ne' k
  · have : 0 < 1 + (⟪z 3, z 0⟫_ℝ * ⟪z 7, z 0⟫_ℝ / ⟪z 0, z 0⟫_ℝ) ^ 2 / (⟪z 3, z 3⟫_ℝ * ⟪z 7, z 7⟫_ℝ) := by positivity
    exact this.ne' k

theorem corner_bad : corner.Bad := by
  intro z h0 hn h
  have o : ∀ i j, (i, j) ∈ corner.E → ⟪z i, z j⟫_ℝ = 0 := fun i j m => h (i, j) m
  have nz : ∀ i < 14, z i ≠ 0 := h0
  have ne : ∀ i < 14, ∀ j < 14, i ≠ j → ∀ r : ℝ, z j ≠ r • z i := hn
  have I := sign_identity (X := z 0) (a := z 6) (a' := z 7) (Y := z 1) (b := z 8) (b' := z 9) (v := z 11) (w := z 11) (nz _ (by decide)) (nz _ (by decide))
    (nz _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (sy (o _ _ (by decide))) (nz _ (by decide)) (nz _ (by decide))
    (nz _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (sy (o _ _ (by decide))) (o _ _ (by decide))
  -- the frames X H U, Y H V, Z l r, Z e e'
  have FX : ∀ s t : E, ⟪s, t⟫_ℝ = ⟪s, z 0⟫_ℝ * ⟪t, z 0⟫_ℝ / ⟪z 0, z 0⟫_ℝ + ⟪s, z 3⟫_ℝ * ⟪t, z 3⟫_ℝ / ⟪z 3, z 3⟫_ℝ + ⟪s, z 4⟫_ℝ * ⟪t, z 4⟫_ℝ / ⟪z 4, z 4⟫_ℝ :=
    ThreeTerminals.parseval (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide))
  have FY : ∀ s t : E, ⟪s, t⟫_ℝ = ⟪s, z 1⟫_ℝ * ⟪t, z 1⟫_ℝ / ⟪z 1, z 1⟫_ℝ + ⟪s, z 3⟫_ℝ * ⟪t, z 3⟫_ℝ / ⟪z 3, z 3⟫_ℝ + ⟪s, z 5⟫_ℝ * ⟪t, z 5⟫_ℝ / ⟪z 5, z 5⟫_ℝ :=
    ThreeTerminals.parseval (nz _ (by decide)) (nz _ (by decide)) (nz _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide))
  have FZ : ⟪z 4, z 5⟫_ℝ = ⟪z 4, z 2⟫_ℝ * ⟪z 5, z 2⟫_ℝ / ⟪z 2, z 2⟫_ℝ := by
    rw [ThreeTerminals.parseval (nz 2 (by decide)) (nz 12 (by decide)) (nz 13 (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (z 4) (z 5),
      o 4 12 (by decide), o 5 13 (by decide)]; ring
  have Fe : ∀ t : E, ⟪z 3, t⟫_ℝ = ⟪z 3, z 2⟫_ℝ * ⟪t, z 2⟫_ℝ / ⟪z 2, z 2⟫_ℝ + ⟪z 3, z 11⟫_ℝ * ⟪t, z 11⟫_ℝ / ⟪z 11, z 11⟫_ℝ := fun t => by
    rw [ThreeTerminals.parseval (nz 2 (by decide)) (nz 10 (by decide)) (nz 11 (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (z 3) t,
      o 3 10 (by decide)]; ring
  have s0 : ⟪z 3, z 11⟫_ℝ ≠ 0 := fun e => by
    obtain ⟨r, -, hr⟩ := StarsApart.par (nz 10 (by decide)) (nz 11 (by decide)) (o 10 11 (by decide)) (nz 2 (by decide)) (nz 3 (by decide)) (o 2 10 (by decide))
      (o 2 11 (by decide)) (o 3 10 (by decide)) e
    exact ne 2 (by decide) 3 (by decide) (by decide) r hr
  have hU := Fe (z 4)
  have hV := Fe (z 5)
  rw [o 3 4 (by decide)] at hU
  rw [o 3 5 (by decide)] at hV
  have a1 := FX (z 11) (z 11)
  have a2 := FY (z 11) (z 0)
  have a3 := FY (z 4) (z 11)
  have a4 := FX (z 11) (z 1)
  have a5 := FX (z 5) (z 1)
  rw [o 0 3 (by decide)] at a2
  rw [o 1 3 (by decide)] at a4
  have P0 := self_pos (nz 0 (by decide))
  have P1 := self_pos (nz 1 (by decide))
  have P2 := self_pos (nz 2 (by decide))
  have P3 := self_pos (nz 3 (by decide))
  have P4 := self_pos (nz 4 (by decide))
  have P5 := self_pos (nz 5 (by decide))
  have P11 := self_pos (nz 11 (by decide))
  -- the projections of e' on the planes of X and Y have a positive product
  have a6 : ⟪z 11, z 4⟫_ℝ - ⟪z 11, z 1⟫_ℝ * ⟪z 4, z 1⟫_ℝ / ⟪z 1, z 1⟫_ℝ = ⟪z 11, z 5⟫_ℝ * ⟪z 4, z 5⟫_ℝ / ⟪z 5, z 5⟫_ℝ := by
    rw [FY (z 11) (z 4), sy (o 3 4 (by decide))]; ring
  have J : ⟪z 11, z 3⟫_ℝ ^ 2 / ⟪z 3, z 3⟫_ℝ + ⟪z 11, z 4⟫_ℝ * ⟪z 11, z 5⟫_ℝ * ⟪z 4, z 5⟫_ℝ / (⟪z 4, z 4⟫_ℝ * ⟪z 5, z 5⟫_ℝ) = 0 := by
    have b1 : ⟪z 11, z 1⟫_ℝ - ⟪z 11, z 0⟫_ℝ * ⟪z 1, z 0⟫_ℝ / ⟪z 0, z 0⟫_ℝ = ⟪z 11, z 4⟫_ℝ * ⟪z 1, z 4⟫_ℝ / ⟪z 4, z 4⟫_ℝ := by rw [a4]; ring
    have b2 : ⟪z 11, z 4⟫_ℝ * ⟪z 11, z 5⟫_ℝ * ⟪z 4, z 5⟫_ℝ / (⟪z 4, z 4⟫_ℝ * ⟪z 5, z 5⟫_ℝ) =
        ⟪z 11, z 4⟫_ℝ / ⟪z 4, z 4⟫_ℝ * (⟪z 11, z 4⟫_ℝ - ⟪z 11, z 1⟫_ℝ * ⟪z 4, z 1⟫_ℝ / ⟪z 1, z 1⟫_ℝ) := by rw [a6]; field_simp
    have b3 : ⟪z 11, z 11⟫_ℝ - ⟪z 11, z 0⟫_ℝ * ⟪z 11, z 0⟫_ℝ / ⟪z 0, z 0⟫_ℝ - ⟪z 11, z 1⟫_ℝ * ⟪z 11, z 1⟫_ℝ / ⟪z 1, z 1⟫_ℝ +
        ⟪z 11, z 0⟫_ℝ * ⟪z 11, z 1⟫_ℝ * ⟪z 0, z 1⟫_ℝ / (⟪z 0, z 0⟫_ℝ * ⟪z 1, z 1⟫_ℝ) =
        (⟪z 11, z 11⟫_ℝ - ⟪z 11, z 0⟫_ℝ * ⟪z 11, z 0⟫_ℝ / ⟪z 0, z 0⟫_ℝ) - ⟪z 11, z 1⟫_ℝ / ⟪z 1, z 1⟫_ℝ *
          (⟪z 11, z 1⟫_ℝ - ⟪z 11, z 0⟫_ℝ * ⟪z 1, z 0⟫_ℝ / ⟪z 0, z 0⟫_ℝ) := by rw [real_inner_comm (z 0) (z 1)]; field_simp; ring
    rw [b3, b1] at I
    have b4 : ⟪z 11, z 11⟫_ℝ - ⟪z 11, z 0⟫_ℝ * ⟪z 11, z 0⟫_ℝ / ⟪z 0, z 0⟫_ℝ = ⟪z 11, z 3⟫_ℝ ^ 2 / ⟪z 3, z 3⟫_ℝ + ⟪z 11, z 4⟫_ℝ ^ 2 / ⟪z 4, z 4⟫_ℝ := by
      rw [a1]; ring
    rw [b4] at I
    rw [b2, ← I, real_inner_comm (z 4) (z 1)]
    field_simp; ring
  have U1 : ⟪z 11, z 4⟫_ℝ = -(⟪z 3, z 2⟫_ℝ * ⟪z 4, z 2⟫_ℝ / ⟪z 2, z 2⟫_ℝ) * ⟪z 11, z 11⟫_ℝ / ⟪z 3, z 11⟫_ℝ := by
    rw [real_inner_comm]; field_simp; field_simp at hU; linarith
  have V1 : ⟪z 11, z 5⟫_ℝ = -(⟪z 3, z 2⟫_ℝ * ⟪z 5, z 2⟫_ℝ / ⟪z 2, z 2⟫_ℝ) * ⟪z 11, z 11⟫_ℝ / ⟪z 3, z 11⟫_ℝ := by
    rw [real_inner_comm]; field_simp; field_simp at hV; linarith
  have pos : 0 ≤ ⟪z 11, z 4⟫_ℝ * ⟪z 11, z 5⟫_ℝ * ⟪z 4, z 5⟫_ℝ := by
    have : ⟪z 11, z 4⟫_ℝ * ⟪z 11, z 5⟫_ℝ * ⟪z 4, z 5⟫_ℝ =
        (⟪z 3, z 2⟫_ℝ * ⟪z 11, z 11⟫_ℝ / ⟪z 3, z 11⟫_ℝ) ^ 2 * (⟪z 4, z 2⟫_ℝ * ⟪z 5, z 2⟫_ℝ) ^ 2 / ⟪z 2, z 2⟫_ℝ ^ 3 := by
      rw [U1, V1, FZ]; field_simp
    rw [this]; positivity
  have : 0 < ⟪z 11, z 3⟫_ℝ ^ 2 / ⟪z 3, z 3⟫_ℝ := by
    rw [real_inner_comm]; have := sq_pos_of_ne_zero s0; positivity
  have : 0 ≤ ⟪z 11, z 4⟫_ℝ * ⟪z 11, z 5⟫_ℝ * ⟪z 4, z 5⟫_ℝ / (⟪z 4, z 4⟫_ℝ * ⟪z 5, z 5⟫_ℝ) := by positivity
  linarith

/-- One step of the ring: from a leaf `a` at `X` over the contact `a ⟂ b` to the other leaf `b'` at `Y`. -/
theorem ring_step {X Y H U W a b b' : E} (A : Axes X Y H U W) (hX : X ≠ 0) (hY : Y ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) (aX : ⟪a, X⟫_ℝ = 0)
    (Yb : ⟪Y, b⟫_ℝ = 0) (Yb' : ⟪Y, b'⟫_ℝ = 0) (bb' : ⟪b, b'⟫_ℝ = 0) (ab : ⟪a, b⟫_ℝ = 0) (n : ∀ r : ℝ, a ≠ r • Y) :
    ∃ r : ℝ, r ≠ 0 ∧ ⟪b', H⟫_ℝ = r * ⟪a, H⟫_ℝ ∧ ⟪b', W⟫_ℝ = r * (⟪U, W⟫_ℝ * ⟪a, U⟫_ℝ) := by
  have f0 : flat Y a ≠ 0 := fun e => n _ (sub_eq_zero.1 e)
  obtain ⟨r, hr, e⟩ := StarsApart.par hY hb Yb f0 hb' (flat_perp hY a) (by rw [flat_inner a Yb]; exact ab) (sy Yb') (sy bb')
  refine ⟨r, hr, ?_, ?_⟩
  · rw [e, real_inner_smul_left, flat_inner a A.YH]
  · rw [e, real_inner_smul_left, flat_inner a A.YW, A.wX hX aX]

theorem cycle4_bad : cycle4.Bad := by
  intro z h0 hn h
  have o : ∀ i j, (i, j) ∈ cycle4.E → ⟪z i, z j⟫_ℝ = 0 := fun i j m => h (i, j) m
  have nz : ∀ i < 10, z i ≠ 0 := h0
  have ne : ∀ i < 10, ∀ j < 10, i ≠ j → ∀ r : ℝ, z j ≠ r • z i := hn
  have hX := nz 0 (by decide)
  have hY := nz 5 (by decide)
  obtain ⟨H, U, W, A⟩ := exists_axes hX hY (ne 0 (by decide) 5 (by decide) (by decide))
  have p1 := A.lt_one hX hY (ne 0 (by decide) 5 (by decide) (by decide))
  have p0 := A.pos
  have pp : ⟪W, U⟫_ℝ = ⟪U, W⟫_ℝ := real_inner_comm _ _
  obtain ⟨r1, k1, h1, s1⟩ := ring_step (a := z 1) (b := z 6) (b' := z 7) A hX hY (nz _ (by decide)) (nz _ (by decide)) (sy (o _ _ (by decide)))
    (o _ _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (ne 5 (by decide) 1 (by decide) (by decide))
  obtain ⟨r2, k2, h2, s2⟩ := ring_step (a := z 7) (b := z 3) (b' := z 4) A.symm hY hX (nz _ (by decide)) (nz _ (by decide)) (sy (o _ _ (by decide)))
    (o _ _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (ne 0 (by decide) 7 (by decide) (by decide))
  obtain ⟨r3, k3, h3, s3⟩ := ring_step (a := z 4) (b := z 8) (b' := z 9) A hX hY (nz _ (by decide)) (nz _ (by decide)) (sy (o _ _ (by decide)))
    (o _ _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (o _ _ (by decide)) (ne 5 (by decide) 4 (by decide) (by decide))
  obtain ⟨r4, k4, h4, s4⟩ := ring_step (a := z 9) (b := z 2) (b' := z 1) A.symm hY hX (nz _ (by decide)) (nz _ (by decide)) (sy (o _ _ (by decide)))
    (o _ _ (by decide)) (o _ _ (by decide)) (sy (o _ _ (by decide))) (o _ _ (by decide)) (ne 0 (by decide) 9 (by decide) (by decide))
  rw [pp] at s2 s4
  set p := ⟪U, W⟫_ℝ
  have e1 : ⟪z 1, H⟫_ℝ * (1 - r1 * r2 * r3 * r4) = 0 := by linear_combination h4 + r4 * h3 + r4 * r3 * h2 + r4 * r3 * r2 * h1
  have e2 : ⟪z 1, U⟫_ℝ * (1 - r1 * r2 * r3 * r4 * p ^ 4) = 0 := by
    linear_combination s4 + r4 * p * s3 + r4 * r3 * p ^ 2 * s2 + r4 * r3 * r2 * p ^ 3 * s1
  by_cases hH : ⟪z 1, H⟫_ℝ = 0
  · -- all four leaves on the chain lie in the plane of X and Y; their mates are both the normal H
    have hH9 : ⟪z 9, H⟫_ℝ = 0 := by rw [h3, h2, h1, hH]; ring
    have m2 : ⟪z 2, U⟫_ℝ = 0 := by
      have := A.innerX hX (v := z 1) (sy (o 0 1 (by decide))) (z 2)
      rw [o 1 2 (by decide), hH, zero_mul, add_zero] at this
      refine (mul_eq_zero.1 this.symm).resolve_left fun e => nz 1 (by decide) (A.zero hX (sy (o 0 1 (by decide))) e hH)
    have m8 : ⟪z 8, W⟫_ℝ = 0 := by
      have := A.innerY hY (v := z 9) (sy (o 5 9 (by decide))) (z 8)
      rw [sy (o 8 9 (by decide)), hH9, zero_mul, add_zero] at this
      refine (mul_eq_zero.1 this.symm).resolve_left fun e => nz 9 (by decide) (A.symm.zero hY (sy (o 5 9 (by decide))) e hH9)
    have H0 := ne_of_unit A.nH
    obtain ⟨r, -, e⟩ := StarsApart.par hX (ne_of_unit A.nU) A.XU H0 (nz 2 (by decide)) (sy A.XH) (sy A.UH) (sy (o 0 2 (by decide))) m2
    obtain ⟨r', hr', e'⟩ := StarsApart.par hY (ne_of_unit A.nW) A.YW H0 (nz 8 (by decide)) (sy A.YH) (sy A.WH) (sy (o 5 8 (by decide))) m8
    exact ne 8 (by decide) 2 (by decide) (by decide) (r * r'⁻¹) (by rw [e, e', smul_smul, mul_assoc, inv_mul_cancel₀ hr', mul_one])
  · have R : r1 * r2 * r3 * r4 = 1 := by have := (mul_eq_zero.1 e1).resolve_left hH; linarith
    rw [R, one_mul] at e2
    have p4 : p ^ 4 < 1 := pow_lt_one₀ p0 p1 (by norm_num)
    have hU : ⟪z 1, U⟫_ℝ = 0 := (mul_eq_zero.1 e2).resolve_right (by linarith)
    have hW : ⟪z 7, W⟫_ℝ = 0 := by rw [s1, hU]; ring
    have H0 := ne_of_unit A.nH
    obtain ⟨r, -, e⟩ := StarsApart.par hX (ne_of_unit A.nU) A.XU H0 (nz 1 (by decide)) (sy A.XH) (sy A.UH) (sy (o 0 1 (by decide))) hU
    obtain ⟨r', hr', e'⟩ := StarsApart.par hY (ne_of_unit A.nW) A.YW H0 (nz 7 (by decide)) (sy A.YH) (sy A.WH) (sy (o 5 7 (by decide))) hW
    exact ne 7 (by decide) 1 (by decide) (by decide) (r * r'⁻¹) (by rw [e, e', smul_smul, mul_assoc, inv_mul_cancel₀ hr', mul_one])

theorem twoStars_bad : twoStars.Bad := by
  intro z h0 hn h
  have o : ∀ i j, (i, j) ∈ twoStars.E → ⟪z i, z j⟫_ℝ = 0 := fun i j m => h (i, j) m
  let x : Fin 13 → E := fun i => z i
  have hx : IsRays x := ⟨fun i => h0 i i.2, fun i j n => hn i i.2 j j.2 fun e => n (Fin.ext e)⟩
  have hb : ∀ {i j k : Fin 13}, ((i : ℕ), (j : ℕ)) ∈ twoStars.E → ((i : ℕ), (k : ℕ)) ∈ twoStars.E → ((j : ℕ), (k : ℕ)) ∈ twoStars.E → i ≠ j → i ≠ k → j ≠ k →
      IsBase x {i, j, k} := fun h1 h2 h3 n1 n2 n3 =>
    SimpleGraph.is3Clique_iff.2 ⟨_, _, _, ⟨n1, o _ _ h1⟩, ⟨n2, o _ _ h2⟩, ⟨n3, o _ _ h3⟩, rfl⟩
  let T : Set (Finset (Fin 13)) := {{3, 4, 5}, {3, 6, 7}, {8, 9, 10}, {8, 11, 12}}
  have S : Stars x 3 8 T := by
    refine ⟨hx, by decide, ?_, ?_, ?_⟩
    · rintro t (rfl | rfl | rfl | rfl) <;> exact hb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rintro t (rfl | rfl | rfl | rfl) <;> decide
    · rintro t (rfl | rfl | rfl | rfl) <;> decide
  have m1 : ({3, 4, 5} : Finset (Fin 13)) ∈ T := Or.inl rfl
  have m2 : ({3, 6, 7} : Finset (Fin 13)) ∈ T := Or.inr (Or.inl rfl)
  have m3 : ({8, 9, 10} : Finset (Fin 13)) ∈ T := Or.inr (Or.inr (Or.inl rfl))
  have m4 : ({8, 11, 12} : Finset (Fin 13)) ∈ T := Or.inr (Or.inr (Or.inr rfl))
  have fail : ∀ {f a a' c c' : Fin 13}, ({3, a, a'} : Finset (Fin 13)) ∈ T → ({8, c, c'} : Finset (Fin 13)) ∈ T → ⟪x f, x a⟫_ℝ = 0 → ⟪x f, x c⟫_ℝ = 0 →
      ⟪x a', x c'⟫_ℝ = 0 → f ≠ a → f ≠ c → a' ≠ c' → ¬CanSelect x T 3 8 f := by
    rintro f a a' c c' t1 t2 o1 o2 o3 n1 n2 n3 ⟨s, nr, fs, X, Y, hit⟩
    have h1 : a' ∈ s := by
      obtain ⟨b, hb, bs⟩ := hit _ t1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      exacts [absurd bs X, absurd o1 (nr _ fs _ bs n1), bs]
    have h2 : c' ∈ s := by
      obtain ⟨b, hb, bs⟩ := hit _ t2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      exacts [absurd bs Y, absurd o2 (nr _ fs _ bs n2), bs]
    exact nr _ h1 _ h2 n3 o3
  have o12 : ⟪x 1, x 2⟫_ℝ = 0 := o 1 2 (by decide)
  rcases selectIn_one S (f := 1) (g := 2) (by decide) (by decide) (by decide) (by decide) o12 with k | k
  · exact fail m1 m3 (o 1 4 (by decide)) (o 1 9 (by decide)) (o 5 10 (by decide)) (by decide) (by decide) (by decide) k.can
  · exact fail m2 m4 (o 2 6 (by decide)) (o 2 11 (by decide)) (o 7 12 (by decide)) (by decide) (by decide) (by decide) k.can

/-- The list of patterns used by the certificates. -/
def shapes : List Pat := [twoHalves, cycle4, corner, twoStars]

theorem shapes_bad : ∀ p ∈ shapes, p.Bad := by
  intro p hp
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [twoHalves_bad, cycle4_bad, corner_bad, twoStars_bad]

end ThreeCentres.Check
