import FiveFurther.Main

/-! # Bases with one slot at a right angle to each of three given rays (091h section 2, used in 091n section 3) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles StarsAndBases ThreeBases

namespace FiveFurther

/-- The discriminant `D` of section 3. -/
noncomputable def disc (a b c : E) : ℝ :=
  ⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ * ⟪c, c⟫_ℝ - ⟪c, c⟫_ℝ * ⟪a, b⟫_ℝ ^ 2 - ⟪b, b⟫_ℝ * ⟪a, c⟫_ℝ ^ 2 - ⟪a, a⟫_ℝ * ⟪b, c⟫_ℝ ^ 2 - 2 * ⟪a, b⟫_ℝ * ⟪a, c⟫_ℝ * ⟪b, c⟫_ℝ

/-- `G` is a base whose slots are at right angles to `a`, `b`, `c` in this order. -/
def Blocks (a b c : E) (G : Fin 3 → E) : Prop := Orthonormal ℝ G ∧ ⟪a, G 0⟫_ℝ = 0 ∧ ⟪b, G 1⟫_ℝ = 0 ∧ ⟪c, G 2⟫_ℝ = 0

/-- The same rays slot by slot. -/
def Same (G H : Fin 3 → E) : Prop := ∀ i, G i = H i ∨ G i = -H i

theorem frame_of {G : Fin 3 → E} (h : Orthonormal ℝ G) : IsFrame (G 0) (G 1) (G 2) :=
  ⟨h.1 0, h.1 1, h.1 2, h.2 (by decide), h.2 (by decide), h.2 (by decide)⟩

theorem of_frame {a b c : E} (F : IsFrame a b c) : Orthonormal ℝ ![a, b, c] := by
  obtain ⟨n1, n2, n3, o1, o2, o3⟩ := F
  refine ⟨fun i => by fin_cases i <;> assumption, fun i j h => ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | assumption | exact sy o1 | exact sy o2 | exact sy o3

/-- The inner product in a frame. -/
theorem frame_inner {e u v : E} (F : IsFrame e u v) (a b : E) : ⟪a, b⟫_ℝ = ⟪a, e⟫_ℝ * ⟪b, e⟫_ℝ + ⟪a, u⟫_ℝ * ⟪b, u⟫_ℝ + ⟪a, v⟫_ℝ * ⟪b, v⟫_ℝ := by
  nth_rw 1 [F.repr b]
  simp only [inner_add_right, real_inner_smul_right]; ring

variable {a b c : E} {G H : Fin 3 → E}

/-- **`D` is a square for every such base** (so there is none for `D < 0`). -/
theorem Blocks.disc_sq (h : Blocks a b c G) : 0 ≤ disc a b c := by
  have F := frame_of h.1
  have e : disc a b c = (⟪a, G 1⟫_ℝ * ⟪b, G 2⟫_ℝ * ⟪c, G 0⟫_ℝ - ⟪a, G 2⟫_ℝ * ⟪b, G 0⟫_ℝ * ⟪c, G 1⟫_ℝ) ^ 2 := by
    unfold disc
    rw [frame_inner F a a, frame_inner F a b, frame_inner F a c, frame_inner F b b, frame_inner F b c, frame_inner F c c, h.2.1, h.2.2.1, h.2.2.2]; ring
  rw [e]; positivity

/-- The slot 0 is a zero of the quadratic form. -/
theorem Blocks.root (h : Blocks a b c G) : ⟪b, G 0⟫_ℝ * ⟪c, G 0⟫_ℝ = ⟪b, c⟫_ℝ := by
  rw [frame_inner (frame_of h.1) b c, h.2.2.1, h.2.2.2]; ring

/-- Two unit vectors in the span of one vector. -/
theorem unit_same {x y : E} {t : ℝ} (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (e : x = t • y) : x = y ∨ x = -y := by
  have : |t| = 1 := by rw [e, norm_smul, ny, mul_one] at nx; exact nx
  rcases (abs_eq zero_le_one).1 this with rfl | rfl
  · left; rw [e, one_smul]
  · right; rw [e, neg_one_smul]

/-- **The slot 0 determines the base.** -/
theorem Blocks.same (ab : ⟪a, b⟫_ℝ ≠ 0) (g : Blocks a b c G) (h : Blocks a b c H) (e : H 0 = G 0 ∨ H 0 = -G 0) : Same H G := by
  have F := frame_of g.1
  have F' := frame_of h.1
  have z : ∀ i, i ≠ 0 → ⟪H i, G 0⟫_ℝ = 0 := fun i hi => by
    have : ⟪H i, H 0⟫_ℝ = 0 := h.1.2 hi
    rcases e with e | e <;> rw [e] at this
    · exact this
    · rw [inner_neg_right] at this; exact neg_eq_zero.1 this
  have b2 : ⟪b, G 2⟫_ℝ ≠ 0 := fun k => ab (by rw [frame_inner F a b, g.2.1, g.2.2.1, k]; ring)
  have h1 : ⟪H 1, G 2⟫_ℝ = 0 := by
    have := h.2.2.1
    rw [frame_inner F b, z 1 (by decide), g.2.2.1] at this
    exact (mul_eq_zero.1 (by linarith : ⟪b, G 2⟫_ℝ * ⟪H 1, G 2⟫_ℝ = 0)).resolve_left b2
  have s1 : H 1 = ⟪H 1, G 1⟫_ℝ • G 1 := by
    have := F.repr (H 1); rw [z 1 (by decide), h1, zero_smul, zero_smul, zero_add, add_zero] at this; exact this
  have t1 := unit_same (h.1.1 1) (g.1.1 1) s1
  have h2 : ⟪H 2, G 1⟫_ℝ = 0 := by
    have : ⟪H 2, H 1⟫_ℝ = 0 := h.1.2 (by decide)
    rcases t1 with e | e <;> rw [e] at this
    · exact this
    · rw [inner_neg_right] at this; exact neg_eq_zero.1 this
  have s2 : H 2 = ⟪H 2, G 2⟫_ℝ • G 2 := by
    have := F.repr (H 2); rw [z 2 (by decide), h2, zero_smul, zero_smul, zero_add, zero_add] at this; exact this
  intro i; fin_cases i
  exacts [e, t1, unit_same (h.1.1 2) (g.1.1 2) s2]

/-- A zero of the quadratic form gives a base. -/
theorem exists_base (ab : ⟪a, b⟫_ℝ ≠ 0) {P : E} (nP : ‖P‖ = 1) (aP : ⟪a, P⟫_ℝ = 0) (q : ⟪b, P⟫_ℝ * ⟪c, P⟫_ℝ = ⟪b, c⟫_ℝ) : ∃ G, Blocks a b c G ∧ G 0 = P := by
  have PP := inner_self_one nP
  obtain ⟨w, hw⟩ : ∃ w, w = b - ⟪b, P⟫_ℝ • P := ⟨_, rfl⟩
  have Pw : ⟪P, w⟫_ℝ = 0 := by rw [hw, inner_sub_right, real_inner_smul_right, PP, real_inner_comm]; ring
  have w0 : w ≠ 0 := fun h => ab (by
    rw [h] at hw
    rw [sub_eq_zero.1 hw.symm, real_inner_smul_right, aP, mul_zero])
  have F := frame_cr nP (norm_nz w0) (perp_nz Pw)
  generalize cr P (nz w) = m at F
  obtain ⟨n1, n2, n3, o1, o2, o3⟩ := F
  have F : IsFrame P m (nz w) := ⟨n1, n3, n2, o2, o1, sy o3⟩
  have ew : b = ⟪b, P⟫_ℝ • P + ‖w‖ • nz w := by
    rw [nz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 w0), one_smul, hw]; abel
  have bm : ⟪b, m⟫_ℝ = 0 := by rw [ew, inner_add_left, real_inner_smul_left, real_inner_smul_left, o2, o3]; ring
  have bw : ⟪b, nz w⟫_ℝ ≠ 0 := by
    rw [ew, inner_add_left, real_inner_smul_left, real_inner_smul_left, o1, inner_self_one n2, mul_zero, zero_add, mul_one]; exact norm_ne_zero_iff.2 w0
  refine ⟨![P, m, nz w], ⟨of_frame F, aP, bm, ?_⟩, rfl⟩
  have := frame_inner F b c
  rw [bm, ← q] at this
  exact (mul_eq_zero.1 (by linarith : ⟪b, nz w⟫_ℝ * ⟪c, nz w⟫_ℝ = 0)).resolve_left bw

/-- A binary quadratic form of positive discriminant is a product of two different linear forms. -/
theorem split {α β γ : ℝ} (h : 0 < β ^ 2 - α * γ) : ∃ x₁ y₁ x₂ y₂ k : ℝ, x₁ * y₂ - x₂ * y₁ ≠ 0 ∧ k ≠ 0 ∧ ∀ x y, α * x ^ 2 + 2 * β * x * y + γ * y ^ 2 = k * ((x * y₁ - y * x₁) * (x * y₂ - y * x₂)) := by
  by_cases a0 : α = 0
  · subst a0
    have b0 : β ≠ 0 := fun h' => by rw [h'] at h; norm_num at h
    exact ⟨1, 0, -γ, 2 * β, -1, by simpa using b0, by norm_num, fun x y => by ring⟩
  · have s := Real.sq_sqrt h.le
    have s0 := Real.sqrt_pos.2 h
    generalize √(β ^ 2 - α * γ) = δ at *
    refine ⟨-β + δ, α, -β - δ, α, α⁻¹, ?_, inv_ne_zero a0, fun x y => ?_⟩
    · rw [show (-β + δ) * α - (-β - δ) * α = 2 * δ * α by ring]; positivity
    · field_simp; linear_combination y ^ 2 * s

/-- **Exactly two bases for `D > 0`** (up to signs). -/
theorem two_bases (ab : ⟪a, b⟫_ℝ ≠ 0) (D : 0 < disc a b c) : ∃ G₁ G₂, Blocks a b c G₁ ∧ Blocks a b c G₂ ∧ ¬Same G₁ G₂ ∧ ∀ H, Blocks a b c H → Same H G₁ ∨ Same H G₂ := by
  have a0 : a ≠ 0 := fun h => ab (by rw [h, inner_zero_left])
  have na := norm_nz a0
  have l0 := norm_pos_iff.2 a0
  have ea : a = ‖a‖ • nz a := by rw [nz, smul_smul, mul_inv_cancel₀ l0.ne', one_smul]
  obtain ⟨u, u0, hu⟩ := exists_perp (nz a)
  have F := frame_cr na (norm_nz u0) (perp_nz hu)
  generalize nz u = u at F
  generalize cr (nz a) u = v at F
  obtain ⟨n1, n2, n3, o1, o2, o3⟩ := id F
  have D' : disc a b c = ‖a‖ ^ 2 * (4 * (((⟪b, u⟫_ℝ * ⟪c, v⟫_ℝ + ⟪b, v⟫_ℝ * ⟪c, u⟫_ℝ) / 2) ^ 2 - (⟪b, u⟫_ℝ * ⟪c, u⟫_ℝ - ⟪b, c⟫_ℝ) * (⟪b, v⟫_ℝ * ⟪c, v⟫_ℝ - ⟪b, c⟫_ℝ))) := by
    have a1 : ⟪a, nz a⟫_ℝ = ‖a‖ := by nth_rw 1 [ea]; rw [real_inner_smul_left, inner_self_one n1, mul_one]
    have a2 : ⟪a, u⟫_ℝ = 0 := by rw [ea, real_inner_smul_left, o1, mul_zero]
    have a3 : ⟪a, v⟫_ℝ = 0 := by rw [ea, real_inner_smul_left, o2, mul_zero]
    unfold disc
    rw [frame_inner F a a, frame_inner F a b, frame_inner F a c, frame_inner F b b, frame_inner F c c, frame_inner F b c, a1, a2, a3]; ring
  rw [D'] at D
  have D := pos_of_mul_pos_right D (sq_nonneg _)
  obtain ⟨x₁, y₁, x₂, y₂, k, ne, k0, e⟩ := split (α := ⟪b, u⟫_ℝ * ⟪c, u⟫_ℝ - ⟪b, c⟫_ℝ) (β := (⟪b, u⟫_ℝ * ⟪c, v⟫_ℝ + ⟪b, v⟫_ℝ * ⟪c, u⟫_ℝ) / 2) (γ := ⟪b, v⟫_ℝ * ⟪c, v⟫_ℝ - ⟪b, c⟫_ℝ) (by linarith)
  -- the zeros of the form
  have uu := inner_self_one n2; have vv := inner_self_one n3
  have form : ∀ x y : ℝ, ⟪b, x • u + y • v⟫_ℝ * ⟪c, x • u + y • v⟫_ℝ - ⟪b, c⟫_ℝ * ⟪x • u + y • v, x • u + y • v⟫_ℝ = k * ((x * y₁ - y * x₁) * (x * y₂ - y * x₂)) := fun x y => by
    rw [← e]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, uu, vv, o3, sy o3]; ring
  have mk : ∀ x y : ℝ, x • u + y • v ≠ 0 → (x * y₁ - y * x₁) * (x * y₂ - y * x₂) = 0 → ∃ G, Blocks a b c G ∧ G 0 = nz (x • u + y • v) := by
    intro x y h0 h
    refine exists_base ab (norm_nz h0) (perp_nz ?_) ?_
    · rw [ea, real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right, o1, o2]; ring
    · have := form x y
      rw [h, mul_zero, real_inner_self_eq_norm_sq] at this
      have n := norm_ne_zero_iff.2 h0
      unfold nz; rw [real_inner_smul_right, real_inner_smul_right]
      field_simp; linarith
  have nz0 : ∀ x y : ℝ, x • u + y • v = 0 → x = 0 ∧ y = 0 := fun x y h => by
    have h1 := congrArg (fun w => ⟪u, w⟫_ℝ) h
    have h2 := congrArg (fun w => ⟪v, w⟫_ℝ) h
    simp only [inner_add_right, real_inner_smul_right, uu, vv, o3, sy o3, inner_zero_right] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have p1 : x₁ • u + y₁ • v ≠ 0 := fun h => ne (by rw [(nz0 _ _ h).1, (nz0 _ _ h).2]; ring)
  have p2 : x₂ • u + y₂ • v ≠ 0 := fun h => ne (by rw [(nz0 _ _ h).1, (nz0 _ _ h).2]; ring)
  obtain ⟨G₁, g1, e1⟩ := mk x₁ y₁ p1 (by ring)
  obtain ⟨G₂, g2, e2⟩ := mk x₂ y₂ p2 (by ring)
  refine ⟨G₁, G₂, g1, g2, fun h => ?_, fun H h => ?_⟩
  · obtain ⟨t, ht⟩ : ∃ t : ℝ, x₁ • u + y₁ • v = t • (x₂ • u + y₂ • v) := by
      have e : x₁ • u + y₁ • v = ‖x₁ • u + y₁ • v‖ • G₁ 0 := by rw [e1, nz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 p1), one_smul]
      rcases h 0 with h | h
      · exact ⟨_, e.trans (by rw [h, e2, nz, smul_smul])⟩
      · exact ⟨-(‖x₁ • u + y₁ • v‖ * ‖x₂ • u + y₂ • v‖⁻¹), e.trans (by rw [h, e2, nz, smul_neg, smul_smul, neg_smul])⟩
    obtain ⟨h1, h2⟩ := nz0 (x₁ - t * x₂) (y₁ - t * y₂) (by
      rw [sub_smul, sub_smul, mul_smul, mul_smul, sub_add_sub_comm, ← smul_add, ← ht, sub_self])
    exact ne (by linear_combination y₂ * h1 - x₂ * h2)
  · have aH : ⟪H 0, nz a⟫_ℝ = 0 := sy (by unfold nz; rw [real_inner_smul_left, h.2.1, mul_zero])
    have r := F.repr (H 0)
    rw [aH, zero_smul, zero_add] at r
    have n := inner_self_one (h.1.1 0)
    have f := form ⟪H 0, u⟫_ℝ ⟪H 0, v⟫_ℝ
    rw [← r, h.root, n, mul_one, sub_self] at f
    have f := (mul_eq_zero.1 f.symm).resolve_left k0
    have par : ∀ {x y : ℝ} {G : Fin 3 → E}, Blocks a b c G → G 0 = nz (x • u + y • v) → x • u + y • v ≠ 0 → ⟪H 0, u⟫_ℝ * y - ⟪H 0, v⟫_ℝ * x = 0 → Same H G := by
      intro x y G g e p z
      refine g.same ab h (unit_same (t := (⟪H 0, u⟫_ℝ * x + ⟪H 0, v⟫_ℝ * y) * ‖x • u + y • v‖⁻¹) (h.1.1 0) (g.1.1 0) ?_)
      have nn : ‖x • u + y • v‖ ^ 2 = x ^ 2 + y ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, uu, vv, o3, sy o3]; ring
      have n0 := norm_ne_zero_iff.2 p
      rw [e, nz, smul_smul, mul_assoc, ← sq, inv_pow, nn, smul_add, smul_smul, smul_smul]
      have s0 : x ^ 2 + y ^ 2 ≠ 0 := by rw [← nn]; exact pow_ne_zero 2 n0
      nth_rw 1 [r]
      congr 2
      · field_simp; linear_combination y * z
      · field_simp; linear_combination -x * z
    rcases mul_eq_zero.1 f with f | f
    · exact Or.inl (par g1 e1 p1 f)
    · exact Or.inr (par g2 e2 p2 f)

end FiveFurther
