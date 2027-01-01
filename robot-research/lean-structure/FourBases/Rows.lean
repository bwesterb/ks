import FourBases.Chain

/-! # Four choices of row, and the reductions (088e, sections 1 and 2) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles ThreeBases TwoUses SevenApart RepeatedSupports

namespace FourBases

/-- **The four kinds of row** `00`, `x0`, `y0`, `xy` of section 1: the causes that make the slots `s`, `t` unavailable. -/
def Row (h : E) (d : ℝ) (x y s t : E) : Prop :=
  (⟪h, s⟫_ℝ ^ 2 ≤ d ∧ ⟪h, t⟫_ℝ ^ 2 ≤ d) ∨ (⟪x, s⟫_ℝ = 0 ∧ ⟪h, t⟫_ℝ ^ 2 ≤ d) ∨ (⟪y, s⟫_ℝ = 0 ∧ ⟪h, t⟫_ℝ ^ 2 ≤ d) ∨ (⟪x, s⟫_ℝ = 0 ∧ ⟪y, t⟫_ℝ = 0)

/-- Two rays near the pole have a large overlap. -/
theorem far {h x p : E} (nh : ‖h‖ = 1) (nx : ‖x‖ = 1) (np : ‖p‖ = 1) {a b : ℝ} (ha : 1 - ⟪h, x⟫_ℝ ^ 2 ≤ a) (hb : 1 - ⟪h, p⟫_ℝ ^ 2 ≤ b) (a1 : a ≤ 1) (b1 : b ≤ 1)
    (ab : a * b ≤ 0.09) (ab' : 0.41 ≤ (1 - a) * (1 - b)) : 1 / 3 < |⟪x, p⟫_ℝ| := by
  have gr := gram h x p nh nx np
  have H : ∀ v : E, ‖v‖ = 1 → 0 ≤ 1 - ⟪h, v⟫_ℝ ^ 2 := fun v nv => by
    have := abs_real_inner_le_norm h v
    rw [nh, nv, one_mul] at this
    linarith [(sq_le_one_iff_abs_le_one _).2 this]
  have k1 : (⟪h, x⟫_ℝ * ⟪h, p⟫_ℝ - ⟪x, p⟫_ℝ) ^ 2 ≤ 0.3 ^ 2 := by
    have := mul_le_mul ha hb (H p np) ((H x nx).trans ha)
    norm_num at ab ⊢; nlinarith
  have k2 : 0.64 ^ 2 ≤ (⟪h, x⟫_ℝ * ⟪h, p⟫_ℝ) ^ 2 := by
    have := mul_le_mul (by linarith : 1 - a ≤ ⟪h, x⟫_ℝ ^ 2) (by linarith : 1 - b ≤ ⟪h, p⟫_ℝ ^ 2) (by linarith) (sq_nonneg _)
    rw [mul_pow]; norm_num at ab' ⊢; linarith
  have k3 := abs_le_of_sq_le_sq k1 (by norm_num)
  have k4 := abs_le_abs_of_sq_le_sq k2
  have k5 := abs_sub_abs_le_abs_sub (⟪h, x⟫_ℝ * ⟪h, p⟫_ℝ) ⟪x, p⟫_ℝ
  rw [abs_of_pos (by norm_num : (0:ℝ) < 0.64)] at k4
  rw [abs_mul] at k5; norm_num at k3 k4 ⊢; linarith
where
  abs_le_abs_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : |a| ≤ |b| := sq_le_sq.1 h

/-- Both rows `xy`: the overlap of `x` and `y` is at most 1/3 (049zl). -/
theorem both {x y : E} {f g : Fin 3 → E} (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (hf : Orthonormal ℝ f) (hg : Orthonormal ℝ g) (zz : ⟪f 0, g 0⟫_ℝ = 0)
    (f1 : ⟪x, f 1⟫_ℝ = 0) (f2 : ⟪y, f 2⟫_ℝ = 0) (g1 : ⟪x, g 1⟫_ℝ = 0) (g2 : ⟪y, g 2⟫_ℝ = 0) : |⟪x, y⟫_ℝ| ≤ 1 / 3 := by
  by_cases d : Different x y
  · exact (both_repeat nx ny d).1 ⟨f, g, fun i => hf.ne_zero i, fun i => hg.ne_zero i, fun _ _ n => hf.2 n, fun _ _ n => hg.2 n, zz, f1, f2, g1, g2⟩
  · exfalso
    obtain ⟨c, c1, rfl⟩ := not_different nx ny d
    have c0 : c ≠ 0 := by rintro rfl; norm_num at c1
    rw [real_inner_smul_left] at f2 g2
    have a := third_axis hf nx (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) f1 ((mul_eq_zero.1 f2).resolve_left c0)
    have b := third_axis hg nx (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) g1 ((mul_eq_zero.1 g2).resolve_left c0)
    have : ⟪x, x⟫_ℝ = 0 := by
      rcases a with a | a <;> rcases b with b | b
      · nth_rw 1 [a]; rw [b, zz]
      · nth_rw 1 [a]; rw [b, inner_neg_right, zz, neg_zero]
      · nth_rw 1 [a]; rw [b, inner_neg_left, zz, neg_zero]
      · nth_rw 1 [a]; rw [b, inner_neg_left, inner_neg_right, zz, neg_zero, neg_zero]
    rw [inner_self_one nx] at this; exact one_ne_zero this

theorem weights_a (G : ℝ) (h0 : 0 ≤ G) (h1 : G ≤ 1) : (1 + G) / 1.1 + G * (1 - G) / 0.5 ≤ (1 + G) ^ 2 := by
  rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_iff₀ (by norm_num)]
  nlinarith [sq_nonneg (G - 0.1515)]

theorem weights_b (G : ℝ) (h0 : 0 ≤ G) (h1 : G ≤ 1) : (1 + G) / 1.21 + G * (1 - G) / 0.37 ≤ (1 + G) ^ 2 := by
  rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_iff₀ (by norm_num)]
  nlinarith [sq_nonneg (G - 0.2065)]

theorem HH_two_one {d : ℝ} (d0 : 0 ≤ d) : HH (2 * d) d ≤ 4.4 * d := by
  unfold HH
  have : √(d * (3 * (2 * d) + d)) ≤ 2.65 * d := (Real.sqrt_le_left (by positivity)).2 (by norm_num; nlinarith [sq_nonneg d])
  rw [div_le_iff₀ (by norm_num)]; norm_num at this ⊢; linarith

/-- **Sections 1 and 2**: the two bases `f`, `g` with `f 0 ⟂ g 0` cannot both have a row of one of the four kinds, if `d < D`. -/
theorem rows {l : ℝ} (L : IsL l) {d : ℝ} (d0 : 0 ≤ d) (dD : d < TwoUses.D l) {h x : E} {e f g : Fin 3 → E} (nh : ‖h‖ = 1) (nx : ‖x‖ = 1) (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (hg : Orthonormal ℝ g) (cx : 1 - ⟪h, x⟫_ℝ ^ 2 ≤ 2 * d) (e2 : ⟪h, e 2⟫_ℝ ^ 2 ≤ d) (e1 : ⟪h, e 1⟫_ℝ ^ 2 ≤ d ∨ ⟪x, e 1⟫_ℝ = 0) (zz : ⟪f 0, g 0⟫_ℝ = 0)
    (rf : Row h d x (e 0) (f 1) (f 2)) (rg : Row h d x (e 0) (g 1) (g 2)) : False := by
  have D2 := (par L.1 L.2.1).D2
  have D3 : d < 0.14904 := dD.trans D2
  norm_num at D3
  have ny := he.1 0
  have cy : 1 - ⟪h, e 0⟫_ℝ ^ 2 = ⟪h, e 1⟫_ℝ ^ 2 + ⟪h, e 2⟫_ℝ ^ 2 := by have := unit_sq (frame_of he) nh; linarith
  have tot : ∀ {f g : Fin 3 → E}, Orthonormal ℝ f → Orthonormal ℝ g → ⟪f 0, g 0⟫_ℝ = 0 → 1 ≤ ⟪h, f 1⟫_ℝ ^ 2 + ⟪h, f 2⟫_ℝ ^ 2 + ⟪h, g 1⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2 := by
    intro f g hf hg zz
    have := unit_sq (frame_of hf) nh; have := unit_sq (frame_of hg) nh
    have := MissedAngles.height_le (hf.1 0) (hg.1 0) nh zz
    linarith
  have lx : ∀ {v : E}, ‖v‖ = 1 → ⟪x, v⟫_ℝ = 0 → ⟪h, v⟫_ℝ ^ 2 ≤ 2 * d := fun nv o => (MissedAngles.height_le nx nv nh o).trans cx
  have sw : ∀ {f : Fin 3 → E}, Orthonormal ℝ f → Orthonormal ℝ (f ∘ Equiv.swap 1 2) := fun h => perm h _
  have gf : ⟪g 0, f 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact zz
  rcases e1 with e1 | e1
  · -- the separate case
    have ly : ∀ {v : E}, ‖v‖ = 1 → ⟪e 0, v⟫_ℝ = 0 → ⟪h, v⟫_ℝ ^ 2 ≤ 2 * d := fun nv o => (MissedAngles.height_le ny nv nh o).trans (by linarith)
    have T := tot hf hg zz
    -- a common blocker `x` and one slot at a right angle to the other selection
    have br : ∀ {x : E} {f g : Fin 3 → E}, ‖x‖ = 1 → 1 - ⟪h, x⟫_ℝ ^ 2 ≤ 2 * d → Orthonormal ℝ f → Orthonormal ℝ g → ⟪f 0, g 0⟫_ℝ = 0 → ⟪x, f 1⟫_ℝ = 0 → ⟪x, g 1⟫_ℝ = 0 →
        ⟪h, f 2⟫_ℝ ^ 2 ≤ d → ⟪h, g 2⟫_ℝ ^ 2 ≤ 2 * d → False := by
      intro x f g nx cx hf hg zz o1 o2 k1 k2
      have := bridge_linear hf hg zz nx nh o1 o2 (by norm_num) (by norm_num) weights_a
      norm_num at this; linarith
    have xyxy : ∀ {f g : Fin 3 → E}, Orthonormal ℝ f → Orthonormal ℝ g → ⟪f 0, g 0⟫_ℝ = 0 → ⟪x, f 1⟫_ℝ = 0 → ⟪e 0, f 2⟫_ℝ = 0 → ⟪x, g 1⟫_ℝ = 0 → ⟪e 0, g 2⟫_ℝ = 0 → False := by
      intro f g hf hg zz a1 a2 a3 a4
      have := far nh nx ny cx (by linarith : 1 - ⟪h, e 0⟫_ℝ ^ 2 ≤ 2 * d) (by linarith) (by linarith) (by norm_num; nlinarith) (by norm_num; nlinarith)
      linarith [both nx ny hf hg zz a1 a2 a3 a4]
    have cy' : 1 - ⟪h, e 0⟫_ℝ ^ 2 ≤ 2 * d := by linarith
    rcases rf with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases rg with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
    · linarith
    · linarith [lx (hg.1 1) b1]
    · linarith [ly (hg.1 1) b1]
    · linarith [lx (hg.1 1) b1, ly (hg.1 2) b2]
    · linarith [lx (hf.1 1) a1]
    · linarith [lx (hf.1 1) a1, lx (hg.1 1) b1]
    · linarith [lx (hf.1 1) a1, ly (hg.1 1) b1]
    · exact br nx cx hf hg zz a1 b1 a2 (ly (hg.1 2) b2)
    · linarith [ly (hf.1 1) a1]
    · linarith [ly (hf.1 1) a1, lx (hg.1 1) b1]
    · linarith [ly (hf.1 1) a1, ly (hg.1 1) b1]
    · exact br (g := g ∘ Equiv.swap 1 2) ny cy' hf (sw hg) zz a1 b2 a2 (lx (hg.1 1) b1)
    · linarith [lx (hf.1 1) a1, ly (hf.1 2) a2]
    · exact br nx cx hg hf gf b1 a1 b2 (ly (hf.1 2) a2)
    · exact br (g := f ∘ Equiv.swap 1 2) ny cy' hg (sw hf) gf b1 a2 b2 (lx (hf.1 1) a1)
    · exact xyxy hf hg zz a1 a2 b1 b2
  · -- the linked case
    have e1' := lx (he.1 1) e1
    have cy' : 1 - ⟪h, e 0⟫_ℝ ^ 2 ≤ 3 * d := by linarith
    have ly : ∀ {v : E}, ‖v‖ = 1 → ⟪e 0, v⟫_ℝ = 0 → ⟪h, v⟫_ℝ ^ 2 ≤ 3 * d := fun nv o => (MissedAngles.height_le ny nv nh o).trans cy'
    have T := tot hf hg zz
    have e01 : ⟪e 0, e 1⟫_ℝ = 0 := he.2 (by decide)
    have e02 : ⟪e 0, e 2⟫_ℝ = 0 := he.2 (by decide)
    have e12 : ⟪e 1, e 2⟫_ℝ = 0 := he.2 (by decide)
    have sy : ∀ {a b : E}, ⟪a, b⟫_ℝ = 0 → ⟪b, a⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
    -- 00 and xy
    have zero_xy : ∀ {g : Fin 3 → E}, Orthonormal ℝ g → ⟪x, g 1⟫_ℝ = 0 → ⟪e 0, g 2⟫_ℝ = 0 → ⟪h, g 1⟫_ℝ ^ 2 + ⟪h, g 2⟫_ℝ ^ 2 ≤ 4.4 * d := by
      intro g hg b1 b2
      exact (linked (v := h) nx ny (he.1 1) (he.1 2) (hg.1 1) (hg.1 2) e01 e02 e12 (sy e1) (sy b1) (sy b2) (hg.2 (by decide)) (by rw [nh]; linarith) e2).trans (HH_two_one d0)
    -- xy and xy
    have xyxy : ∀ {f g : Fin 3 → E}, Orthonormal ℝ f → Orthonormal ℝ g → ⟪f 0, g 0⟫_ℝ = 0 → ⟪x, f 1⟫_ℝ = 0 → ⟪e 0, f 2⟫_ℝ = 0 → ⟪x, g 1⟫_ℝ = 0 → ⟪e 0, g 2⟫_ℝ = 0 → False := by
      intro f g hf hg zz a1 a2 a3 a4
      obtain ⟨p, np, op, hp⟩ := avail_cap.project nh (he.1 2)
      have k := far nh nx np cx (by rw [hp]; linarith : 1 - ⟪h, p⟫_ℝ ^ 2 ≤ d) (by linarith) (by linarith) (by norm_num; nlinarith) (by norm_num; nlinarith)
      have q := (frame_of he).inner x p
      rw [e1, op] at q
      have : |⟪x, p⟫_ℝ| ≤ |⟪x, e 0⟫_ℝ| := by
        rw [q, zero_mul, mul_zero, add_zero, add_zero, abs_mul]
        have := abs_real_inner_le_norm p (e 0)
        rw [np, ny, one_mul] at this
        exact mul_le_of_le_one_right (abs_nonneg _) this
      linarith [both nx ny hf hg zz a1 a2 a3 a4]
    -- y0 and y0
    have y0y0 : ∀ {f g : Fin 3 → E}, Orthonormal ℝ f → Orthonormal ℝ g → ⟪f 0, g 0⟫_ℝ = 0 → ⟪e 0, f 1⟫_ℝ = 0 → ⟪h, f 2⟫_ℝ ^ 2 ≤ d → ⟪e 0, g 1⟫_ℝ = 0 → ⟪h, g 2⟫_ℝ ^ 2 ≤ d → False := by
      intro f g hf hg zz a1 a2 a3 a4
      have := bridge_linear hf hg zz ny nh a1 a3 (by norm_num) (by norm_num) weights_b
      norm_num at this; linarith
    -- the configuration of 088d: the base of `y`, a row `x0`, and a base with a slot at a right angle to `y`
    have conf : ∀ {f g : Fin 3 → E}, Orthonormal ℝ f → Orthonormal ℝ g → ⟪f 0, g 0⟫_ℝ = 0 → ⟪x, f 1⟫_ℝ = 0 → ⟪e 0, g 1⟫_ℝ = 0 →
        Config h x ![e 1, e 2, e 0] ![f 1, f 2, f 0] ![g 1, g 0, g 2] := by
      intro f g hf hg zz a1 a3
      have rot : ∀ {q : Fin 3 → E}, Orthonormal ℝ q → Orthonormal ℝ ![q 1, q 2, q 0] := fun {q} hq => by
        have : ![q 1, q 2, q 0] = q ∘ finRotate 3 := by ext i; fin_cases i <;> rfl
        rw [this]; exact perm hq _
      have tr : ![g 1, g 0, g 2] = g ∘ Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
      exact ⟨nh, nx, rot he, rot hf, by rw [tr]; exact perm hg _, e1, a1, a3, zz⟩
    -- x0 and y0
    have x0y0 : ∀ {f g : Fin 3 → E}, Orthonormal ℝ f → Orthonormal ℝ g → ⟪f 0, g 0⟫_ℝ = 0 → ⟪x, f 1⟫_ℝ = 0 → ⟪h, f 2⟫_ℝ ^ 2 ≤ d → ⟪e 0, g 1⟫_ℝ = 0 → ⟪h, g 2⟫_ℝ ^ 2 ≤ d → False := by
      intro f g hf hg zz a1 a2 a3 a4
      have := lower L (conf hf hg zz a1 a3) cx e2 a2 a4
      linarith
    -- x0 and xy
    have x0xy : ∀ {f g : Fin 3 → E}, Orthonormal ℝ f → Orthonormal ℝ g → ⟪f 0, g 0⟫_ℝ = 0 → ⟪x, f 1⟫_ℝ = 0 → ⟪h, f 2⟫_ℝ ^ 2 ≤ d → ⟪x, g 1⟫_ℝ = 0 → ⟪e 0, g 2⟫_ℝ = 0 → False := by
      intro f g hf hg zz a1 a2 a3 a4
      have := variant (conf (g := g ∘ Equiv.swap 1 2) hf (sw hg) zz a1 a4) a3 cx e2 a2
      linarith
    -- y0 and xy
    have y0xy : ∀ {f g : Fin 3 → E}, Orthonormal ℝ f → Orthonormal ℝ g → ⟪f 0, g 0⟫_ℝ = 0 → ⟪e 0, f 1⟫_ℝ = 0 → ⟪h, f 2⟫_ℝ ^ 2 ≤ d → ⟪x, g 1⟫_ℝ = 0 → ⟪e 0, g 2⟫_ℝ = 0 → False := by
      intro f g hf hg zz a1 a2 a3 a4
      have := chain nh nx he hf hg e1 a1 zz a3 a4
      linarith
    rcases rf with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases rg with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
    · linarith
    · linarith [lx (hg.1 1) b1]
    · linarith [ly (hg.1 1) b1]
    · have := zero_xy hg b1 b2; norm_num at this; linarith
    · linarith [lx (hf.1 1) a1]
    · linarith [lx (hf.1 1) a1, lx (hg.1 1) b1]
    · exact x0y0 hf hg zz a1 a2 b1 b2
    · exact x0xy hf hg zz a1 a2 b1 b2
    · linarith [ly (hf.1 1) a1]
    · exact x0y0 hg hf gf b1 b2 a1 a2
    · exact y0y0 hf hg zz a1 a2 b1 b2
    · exact y0xy hf hg zz a1 a2 b1 b2
    · have := zero_xy hf a1 a2; norm_num at this; linarith
    · exact x0xy hg hf gf b1 b2 a1 a2
    · exact y0xy hg hf gf b1 b2 a1 a2
    · exact xyxy hf hg zz a1 a2 b1 b2

end FourBases
