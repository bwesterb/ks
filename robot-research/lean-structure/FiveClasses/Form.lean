import FiveClasses.Classes

/-! # The rational form `p x² + q y² + pq z²` (determinant a square) -/

set_option linter.unusedSectionVars false

namespace FiveClasses

abbrev Q3 := Fin 3 → ℚ

/-- The bilinear form with diagonal `p, q, pq`. -/
def B (p q : ℚ) (u v : Q3) : ℚ := p * u 0 * v 0 + q * u 1 * v 1 + p * q * u 2 * v 2

/-- The cross product for this form. -/
def cr (p q : ℚ) (u v : Q3) : Q3 :=
  ![q * (u 1 * v 2 - u 2 * v 1), p * (u 2 * v 0 - u 0 * v 2), u 0 * v 1 - u 1 * v 0]

variable {p q : ℚ}

theorem B_comm (u v : Q3) : B p q u v = B p q v u := by unfold B; ring
theorem B_add (u v w : Q3) : B p q u (v + w) = B p q u v + B p q u w := by simp [B]; ring
theorem B_sub (u v w : Q3) : B p q u (v - w) = B p q u v - B p q u w := by simp [B]; ring
theorem B_smul (r : ℚ) (u v : Q3) : B p q u (r • v) = r * B p q u v := by simp [B]; ring
theorem B_add' (u v w : Q3) : B p q (v + w) u = B p q v u + B p q w u := by simp [B]; ring
theorem B_sub' (u v w : Q3) : B p q (v - w) u = B p q v u - B p q w u := by simp [B]; ring
theorem B_smul' (r : ℚ) (u v : Q3) : B p q (r • v) u = r * B p q v u := by simp [B]; ring

theorem B_cr_left (u v : Q3) : B p q u (cr p q u v) = 0 := by simp [B, cr]; ring
theorem B_cr_right (u v : Q3) : B p q v (cr p q u v) = 0 := by simp [B, cr]; ring

/-- Lagrange's identity. -/
theorem B_cr_cr (u v : Q3) : B p q (cr p q u v) (cr p q u v) = B p q u u * B p q v v - B p q u v ^ 2 := by
  simp [B, cr]; ring

theorem B_pos (hp : 0 < p) (hq : 0 < q) {u : Q3} (hu : u ≠ 0) : 0 < B p q u u := by
  have h : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
  have h0 : 0 ≤ p * u 0 * u 0 := by nlinarith [mul_self_nonneg (u 0)]
  have h1 : 0 ≤ q * u 1 * u 1 := by nlinarith [mul_self_nonneg (u 1)]
  have h2 : 0 ≤ p * q * u 2 * u 2 := by nlinarith [mul_self_nonneg (u 2), mul_pos hp hq]
  have pq := mul_pos hp hq
  obtain ⟨i, hi⟩ := h
  have hs := mul_self_pos.2 hi
  unfold B
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hs
  · have := mul_pos hp hs; nlinarith
  · have := mul_pos hq hs; nlinarith
  · have := mul_pos pq hs; nlinarith

theorem eq_zero_of_B (hp : 0 < p) (hq : 0 < q) {u : Q3} (h : B p q u u = 0) : u = 0 := by
  by_contra hu; exact (B_pos hp hq hu).ne' h

/-- **The label of a pivot**: if `v` is orthogonal to `y` and `z` then `Q(v) (Q(y) Q(z) - Q(y,z)²)` is a square. -/
theorem pivot {v y z : Q3} (hy : B p q v y = 0) (hz : B p q v z = 0) :
    B p q v v * (B p q y y * B p q z z - B p q y z ^ 2) = B p q v (cr p q y z) ^ 2 := by
  have e : cr p q v (cr p q y z) = B p q v z • y - B p q v y • z := by
    funext i; fin_cases i <;> simp [B, cr] <;> ring
  have h := B_cr_cr (p := p) (q := q) v (cr p q y z)
  rw [e, hy, hz, B_cr_cr] at h
  simp only [zero_smul, sub_zero] at h
  have : B p q (0 : Q3) 0 = 0 := by simp [B]
  rw [this] at h
  linarith

/-- The class of `Q(u)`. -/
noncomputable def lab (p q : ℚ) (u : Q3) : G := cls (B p q u u)

section
variable (hp : 0 < p) (hq : 0 < q)
include hp hq

theorem lab_smul {r : ℚ} (hr : r ≠ 0) (u : Q3) : lab p q (r • u) = lab p q u := by
  unfold lab; rw [B_smul, B_smul', ← mul_assoc, mul_comm, ← sq, cls_mul_sq hr]

theorem B_cr_orth {u v : Q3} (h : B p q u v = 0) :
    B p q (cr p q u v) (cr p q u v) = B p q u u * B p q v v := by rw [B_cr_cr, h]; ring

theorem cr_ne {u v : Q3} (hu : u ≠ 0) (hv : v ≠ 0) (h : B p q u v = 0) : cr p q u v ≠ 0 := by
  intro e
  have := B_cr_orth hp hq h
  rw [e] at this
  exact (mul_pos (B_pos hp hq hu) (B_pos hp hq hv)).ne' (by rw [← this]; simp [B])

theorem lab_cr {u v : Q3} (hu : u ≠ 0) (hv : v ≠ 0) (h : B p q u v = 0) :
    lab p q (cr p q u v) = lab p q u * lab p q v := by
  unfold lab
  rw [B_cr_orth hp hq h, cls_mul (B_pos hp hq hu).ne' (B_pos hp hq hv).ne']

/-- **In any base the product of the three labels is 1.** -/
theorem lab_base {u v w : Q3} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (huv : B p q u v = 0) (huw : B p q u w = 0)
    (hvw : B p q v w = 0) : lab p q u * lab p q v = lab p q w := by
  have h := pivot (v := w) (y := u) (z := v) (by rwa [B_comm]) (show B p q w v = 0 by rwa [B_comm])
  have a := (B_pos hp hq hu).ne'
  have b := (B_pos hp hq hv).ne'
  have c := (B_pos hp hq hw).ne'
  unfold lab
  rw [← cls_mul a b, cls_eq (mul_ne_zero a b) c]
  exact ⟨_, by rw [← h, huv]; ring⟩

/-- A ray of label 1 has a representative with `Q = 1`. -/
theorem exists_unit {f : Q3} (hf : f ≠ 0) (h : lab p q f = 1) : ∃ r : ℚ, r ≠ 0 ∧ B p q (r • f) (r • f) = 1 := by
  obtain ⟨r, hr⟩ := (cls_eq_one (B_pos hp hq hf).ne').1 h
  have hr0 : r ≠ 0 := by rintro rfl; exact (B_pos hp hq hf).ne' (by simpa using hr)
  refine ⟨r⁻¹, inv_ne_zero hr0, ?_⟩
  rw [B_smul, B_smul', hr]; field_simp

/-- There are orthogonal rays with labels 1 and `d` (equivalently, two orthogonal rays with label `d`, `rep_iff`). -/
def Rep (p q : ℚ) (d : G) : Prop := ∃ f g : Q3, f ≠ 0 ∧ g ≠ 0 ∧ B p q f g = 0 ∧ lab p q f = 1 ∧ lab p q g = d

theorem rep_iff (d : G) : Rep p q d ↔
    ∃ u v : Q3, u ≠ 0 ∧ v ≠ 0 ∧ B p q u v = 0 ∧ lab p q u = d ∧ lab p q v = d := by
  constructor
  · rintro ⟨f, g, hf, hg, h, l1, l2⟩
    exact ⟨g, cr p q f g, hg, cr_ne hp hq hf hg h, B_cr_right _ _, l2, by rw [lab_cr hp hq hf hg h, l1, l2, one_mul]⟩
  · rintro ⟨u, v, hu, hv, h, l1, l2⟩
    exact ⟨cr p q u v, u, cr_ne hp hq hu hv h, hu, by rw [B_comm]; exact B_cr_left _ _,
      by rw [lab_cr hp hq hu hv h, l1, l2, self_mul], l1⟩

/-- Rational reflection: the unit vector may be chosen. -/
theorem Rep.at {d : G} (h : Rep p q d) {f : Q3} (hf : B p q f f = 1) :
    ∃ g : Q3, g ≠ 0 ∧ B p q f g = 0 ∧ lab p q g = d := by
  obtain ⟨f', g, hf', hg, h, l1, l2⟩ := h
  obtain ⟨r, hr, hu⟩ := exists_unit hp hq hf' l1
  have h' : B p q (r • f') g = 0 := by rw [B_smul', h, mul_zero]
  generalize r • f' = f' at hu h'
  by_cases e : f = f'
  · exact ⟨g, hg, by rw [e]; exact h', l2⟩
  have hd : f - f' ≠ 0 := sub_ne_zero.2 e
  have hD := (B_pos hp hq hd).ne'
  have eD : B p q (f - f') (f - f') = 2 - 2 * B p q f f' := by
    rw [B_sub, B_sub', B_sub', hf, hu, B_comm f' f]; ring
  have eg : B p q g (f - f') = B p q f g := by rw [B_sub, B_comm g f', h', B_comm g f, sub_zero]
  set D := B p q (f - f') (f - f') with hDd
  set k := 2 * B p q f g / D with hk
  have kD : k * D = 2 * B p q f g := by rw [hk]; field_simp
  have en : B p q (g - k • (f - f')) (g - k • (f - f')) = B p q g g := by
    rw [B_sub, B_sub', B_sub', B_smul, B_smul', B_smul, B_smul', ← hDd, B_comm (f - f') g, eg]
    linear_combination k * kD
  refine ⟨g - k • (f - f'), ?_, ?_, ?_⟩
  · intro z
    rw [z] at en
    exact (B_pos hp hq hg).ne' (by rw [← en]; simp [B])
  · rw [B_sub, B_smul, B_sub, hf]
    linear_combination -(1 / 2) * kD + (1 / 2) * k * eD
  · unfold lab; rw [en]; exact l2

/-- In the plane orthogonal to a unit vector, quotients of values are sums of two squares. -/
theorem two_squares {f g g' : Q3} (hf : B p q f f = 1) (h : B p q f g = 0) (h' : B p q f g' = 0) :
    B p q g g * B p q g' g' = B p q g g' ^ 2 + B p q f (cr p q g g') ^ 2 := by
  rw [← pivot h h', hf]; ring

/-- And conversely the class may be multiplied by any sum of two squares. -/
theorem Rep.mul {d : G} (h : Rep p q d) {s t : ℚ} (hst : s ^ 2 + t ^ 2 ≠ 0) : Rep p q (cls (s ^ 2 + t ^ 2) * d) := by
  obtain ⟨f, g, hf, hg, h, l1, l2⟩ := h
  obtain ⟨r, hr, hu⟩ := exists_unit hp hq hf l1
  have h' : B p q (r • f) g = 0 := by rw [B_smul', h, mul_zero]
  generalize r • f = f at hu h'
  have e : B p q (s • g + t • cr p q f g) (s • g + t • cr p q f g) = (s ^ 2 + t ^ 2) * B p q g g := by
    rw [B_add, B_add', B_add', B_smul, B_smul', B_smul, B_smul', B_smul, B_smul', B_smul, B_smul', B_cr_orth hp hq h', hu,
      B_cr_right, B_comm (cr p q f g) g, B_cr_right]; ring
  have gg := (B_pos hp hq hg).ne'
  refine ⟨f, s • g + t • cr p q f g, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; simp [B] at hu
  · intro z; rw [z] at e; exact mul_ne_zero hst gg (by rw [← e]; simp [B])
  · rw [B_add, B_smul, B_smul, h', B_cr_left]; ring
  · unfold lab; rw [hu, cls_one]
  · unfold lab; rw [e, cls_mul hst gg, ← l2]; rfl

/-- **If two different nontrivial labels and their product can all repeat, the metric is the ordinary one.** -/
theorem Rep.one {a b : G} (ha : Rep p q a) (hb : Rep p q b) (hab : Rep p q (a * b)) : Rep p q 1 := by
  obtain ⟨f, g, hf, hg, h, l1, l2⟩ := ha
  obtain ⟨r, hr, hu⟩ := exists_unit hp hq hf l1
  have h' : B p q (r • f) g = 0 := by rw [B_smul', h, mul_zero]
  generalize r • f = f at hu h'
  obtain ⟨g', hg', h2, l3⟩ := hb.at hp hq hu
  have e := two_squares hp hq hu h' h2
  have p1 := (B_pos hp hq hg).ne'
  have p2 := (B_pos hp hq hg').ne'
  have m := hab.mul hp hq (s := B p q g g') (t := B p q f (cr p q g g')) (by rw [← e]; exact mul_ne_zero p1 p2)
  rw [← e, cls_mul p1 p2, show cls (B p q g g) = a from l2, show cls (B p q g' g') = b from l3, self_mul] at m
  exact m

/-- **Ordinary metric**: if 1 can repeat, the form is `x² + y² + z²` in suitable coordinates. -/
theorem Rep.ordinary (h : Rep p q 1) : ∃ φ : Q3 → Q3, ∀ u v, B 1 1 (φ u) (φ v) = B p q u v := by
  obtain ⟨f, g, hf, hg, h, l1, l2⟩ := h
  obtain ⟨r, hr, hu⟩ := exists_unit hp hq hf l1
  obtain ⟨s, hs, hv⟩ := exists_unit hp hq hg l2
  have h' : B p q (r • f) (s • g) = 0 := by rw [B_smul', B_smul, h, mul_zero, mul_zero]
  generalize r • f = f at hu h'
  generalize s • g = g at hv h'
  have hw := B_cr_orth hp hq h'
  have h1 := B_cr_left (p := p) (q := q) f g
  have h2 := B_cr_right (p := p) (q := q) f g
  rw [hu, hv, one_mul] at hw
  generalize cr p q f g = k at hw h1 h2
  refine ⟨fun u => ![B p q u f, B p q u g, B p q u k], fun u v => ?_⟩
  have z : ∀ v, v = B p q v f • f + B p q v g • g + B p q v k • k := by
    intro v
    rw [← sub_eq_zero]
    set y := v - (B p q v f • f + B p q v g • g + B p q v k • k) with hy
    have y1 : B p q y f = 0 := by
      rw [hy, B_sub', B_add', B_add', B_smul', B_smul', B_smul', hu, B_comm g f, h', B_comm k f, h1]; ring
    have y2 : B p q y g = 0 := by
      rw [hy, B_sub', B_add', B_add', B_smul', B_smul', B_smul', hv, h', B_comm k g, h2]; ring
    have y3 : B p q y k = 0 := by
      rw [hy, B_sub', B_add', B_add', B_smul', B_smul', B_smul', hw, h1, h2]; ring
    have a1 := two_squares hp hq hw (by rw [B_comm]; exact y3) (show B p q k f = 0 by rw [B_comm]; exact h1)
    have a2 := pivot (v := g) (y := y) (z := k) (by rw [B_comm]; exact y2) h2
    have a3 := pivot (v := y) (y := f) (z := g) y1 y2
    have a4 := pivot (v := y) (y := f) (z := k) y1 y3
    have a5 := pivot (v := y) (y := g) (z := k) y2 y3
    have c1 : cr p q f g = B p q k (cr p q f g) • k := by
      have c := pivot (v := k) (y := f) (z := g) (by rw [B_comm]; exact h1) (by rw [B_comm]; exact h2)
      rw [← sub_eq_zero]
      apply eq_zero_of_B hp hq
      rw [B_sub, B_sub', B_sub', B_smul, B_smul', B_smul, B_smul', B_cr_cr, hw, B_comm (cr p q f g) k]
      rw [hw] at c
      linear_combination c
    apply eq_zero_of_B hp hq
    rw [hu, hv, h', c1, B_smul, y3] at a3
    linear_combination a3
  conv_rhs => rw [z v]
  rw [B_add, B_add, B_smul, B_smul, B_smul]
  simp [B]; ring

end

end FiveClasses
