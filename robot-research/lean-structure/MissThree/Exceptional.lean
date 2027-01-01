import MissThree.Setting

/-! # A common blocker whose two axes are at a right angle (096b) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart SharedRays StarFilling

namespace MissThree

variable {V : Type} {x y : V → E} {F : Finset (Finset V)} {t₀ t₁ : Finset V} {A B C D a b c a' b' c' d' : V}

/-- A blocker on the coordinate frame: `q·(second coordinate) = -1`. -/
theorem second_of {y : V → E} {e B C : V} {k : ℝ} (hk : k ≠ 0) (ye : y e = !₂[k, 0, 0]) (r : R y e B C) : y B 1 * y C 1 + y B 2 * y C 2 = 0 := by
  unfold R at r
  rw [inner_eq (y B), ye, inner_eq, inner_eq, inner_eq] at r
  simp at r
  have : k * k ≠ 0 := mul_ne_zero hk hk
  apply mul_left_cancel₀ this; linear_combination r

theorem first_of {y : V → E} {e B C : V} {k : ℝ} (hk : k ≠ 0) (ye : y e = !₂[0, k, 0]) (r : R y e B C) : y B 0 * y C 0 + y B 2 * y C 2 = 0 := by
  unfold R at r
  rw [inner_eq (y B), ye, inner_eq, inner_eq, inner_eq] at r
  simp at r
  have : k * k ≠ 0 := mul_ne_zero hk hk
  apply mul_left_cancel₀ this; linear_combination r

/-! ### Three common blockers (section 1) -/

theorem three_core (k : Ctx x F t₀ t₁ A B C D) (f : Bl x t₀ A B C D a b c) (g : Bl x t₁ A B C D a' b' c') (ex : ⟪x a, x a'⟫_ℝ = 0)
    (rB : R x B A D) (rC : R x C A D ∨ R x C B D) : False := by
  have q := k.q
  have hx := k.hs.rays
  obtain ⟨y, l, p, q', sm, hp, hq, yB, y2, ⟨k₁, n₁, ya⟩, ⟨k₂, n₂, ya'⟩, ⟨k₃, n₃, yA⟩⟩ :=
    frame_coords (e := a) (f := a') (g := A) (B := B) ⟨hx, ex, isym f.Aa, isym g.Aa⟩ f.Ba g.Ba (isym' q.ab)
  have hy := sm.rays hx
  have A1 : k₃ = 1 := by have := y2 A (self_pos hx A).ne'; rw [yA] at this; simpa using this
  subst A1
  have C2 := y2 C (isym' q.ac)
  have D2 := y2 D (isym' q.ad)
  have c1 := second_of n₁ ya (sm.R.2 f.r)
  have c0 := first_of n₂ ya' (sm.R.2 g.r)
  have rB := sm.R.2 rB
  have rC := rC.imp sm.R.2 sm.R.2
  have yC := eta (y C); have yD := eta (y D)
  rw [C2] at yC; rw [D2] at yD
  rw [C2, yB] at c1 c0; simp at c1 c0
  generalize y C 0 = u at *
  generalize y C 1 = v at *
  generalize y D 0 = r at *
  generalize y D 1 = s at *
  unfold R at rB rC
  rw [yA, yB, yC, yD] at rC; rw [yA, yB, yD] at rB
  simp only [inner_eq] at rB rC; simp at rB rC
  have hb : 0 < p ^ 2 + q' ^ 2 := by positivity
  have e0 : p * r + q' * s = p ^ 2 + q' ^ 2 := by linarith
  have id : (q' * u - p * v) * (q' * r - p * s) = (p ^ 2 + q' ^ 2) * (u * r + v * s + 2) := by
    linear_combination (-(p * r + q' * s)) * c0 - (p * r + q' * s) * c1 + 2 * e0
  have hω : q' * u - p * v ≠ 0 ∧ q' * r - p * s ≠ 0 ∧ 2 * (p ^ 2 + q' ^ 2) * ((q' * u - p * v)⁻¹ * (q' * r - p * s)⁻¹) < 1 := by
    have key : 2 * (p ^ 2 + q' ^ 2) < (q' * u - p * v) * (q' * r - p * s) ∨ (q' * u - p * v) * (q' * r - p * s) < 0 := by
      rw [id]
      rcases rC with h | h
      · left
        have u0 : u ≠ 0 := by rintro rfl; simp at c0
        have : 0 < u ^ 2 := by positivity
        nlinarith [sq_nonneg v]
      · right
        have h' : (u * u + v * v + 1) * (p ^ 2 + q' ^ 2 + 1) = -(u * r + v * s + 1) := by
          have t1 : u * p + v * q' + 1 = -1 := by linarith
          have t2 : p * r + q' * s + 1 = p ^ 2 + q' ^ 2 + 1 := by linarith
          rw [← t2]; linear_combination h + (u * r + v * s + 1) * t1
        have : 0 ≤ (u * u + v * v) * (p ^ 2 + q' ^ 2 + 1) := by nlinarith [mul_self_nonneg u, mul_self_nonneg v]
        have : u * r + v * s + 2 < 0 := by nlinarith
        exact mul_neg_of_pos_of_neg hb this
    have nz : (q' * u - p * v) * (q' * r - p * s) ≠ 0 := by
      rcases key with h | h
      · exact (lt_trans (by positivity) h).ne'
      · exact h.ne
    refine ⟨left_ne_zero_of_mul nz, right_ne_zero_of_mul nz, ?_⟩
    rw [← mul_inv]
    rcases key with h | h
    · rw [← div_eq_mul_inv, div_lt_one (by linarith)]; exact h
    · have := mul_neg_of_pos_of_neg (by positivity : 0 < 2 * (p ^ 2 + q' ^ 2)) (inv_lt_zero.2 h); linarith
  obtain ⟨κ0, δ0, hω⟩ := hω
  refine finish_two k f.ha f.hb g.ha g.hb g.ab f.Aa f.Bb f.Ca f.Da g.Aa g.Bb g.Ca g.Da g.Cb g.Db (same_filling sm ?_)
  classical
  have e1 : ∀ w : E, w = !₂[w 0, w 1, w 2] := eta
  have sC : ⟪y C, !₂[q', -p, 0]⟫_ℝ = q' * u - p * v ∧ ⟪y C, !₂[p, q', 0]⟫_ℝ = -2 ∧ ⟪y C, !₂[p, q', -(p ^ 2 + q' ^ 2)]⟫_ℝ = -(2 + (p ^ 2 + q' ^ 2)) := by
    rw [yC]; simp only [inner_eq]; simp
    exact ⟨by ring, by linarith, by linarith⟩
  have sD : ⟪y D, !₂[q', -p, 0]⟫_ℝ = q' * r - p * s ∧ ⟪y D, !₂[p, q', 0]⟫_ℝ = p ^ 2 + q' ^ 2 ∧ ⟪y D, !₂[p, q', -(p ^ 2 + q' ^ 2)]⟫_ℝ = 0 := by
    rw [yD]; simp only [inner_eq]; simp
    exact ⟨by ring, by linarith, by linarith⟩
  have H : ⟪(!₂[q', -p, 0] : E), !₂[q', -p, 0]⟫_ℝ = p ^ 2 + q' ^ 2 := by simp only [inner_eq]; simp; ring
  have W1 : ⟪(!₂[p, q', 0] : E), !₂[p, q', 0]⟫_ℝ = p ^ 2 + q' ^ 2 := by simp only [inner_eq]; simp; ring
  have W2 : ⟪(!₂[p, q', -(p ^ 2 + q' ^ 2)] : E), !₂[p, q', -(p ^ 2 + q' ^ 2)]⟫_ℝ = (p ^ 2 + q' ^ 2) * (1 + (p ^ 2 + q' ^ 2)) := by simp only [inner_eq]; simp; ring
  have W12 : ⟪(!₂[p, q', 0] : E), !₂[p, q', -(p ^ 2 + q' ^ 2)]⟫_ℝ = p ^ 2 + q' ^ 2 := by simp only [inner_eq]; simp; ring
  have free : NoRightAngle y (({C, D} : Finset V) : Set V) := by
    rw [sm.noRight, Finset.coe_pair]; rintro m (rfl | rfl) n (rfl | rfl) h
    exacts [absurd rfl h, q.cd, isym' q.cd, absurd rfl h]
  have := fill_pair hy (u := A) (v := B) (h := !₂[q', -p, 0]) (w₁ := !₂[p, q', 0]) (w₂ := !₂[p, q', -(p ^ 2 + q' ^ 2)])
    (by intro h; exact hq.ne' (by simpa using congrArg (fun v : E => v 0) h)) (by intro h; exact hp.ne' (by simpa using congrArg (fun v : E => v 0) h))
    (by intro h; exact hp.ne' (by simpa using congrArg (fun v : E => v 0) h))
    (by simp only [inner_eq]; simp; ring) (by simp only [inner_eq]; simp; ring) (by rw [yA]; simp [inner_eq]) (by rw [yB]; simp only [inner_eq]; simp; ring)
    (by rw [yA]; simp [inner_eq]) (by rw [yB]; simp only [inner_eq]; simp; ring) (by rw [W12]; exact hb.le) (P := {C, D}) free ?_ ?_ ?_ ?_
  · rwa [Finset.coe_pair] at this
  · intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · rw [sC.1]; exact κ0
    · rw [sD.1]; exact δ0
  all_goals
    intro m hm n hn; simp only [Finset.mem_insert, Finset.mem_singleton] at hm hn
    obtain ⟨C1, C2, C3⟩ := sC
    obtain ⟨D1, D2, D3⟩ := sD
    rw [H]
    first | rw [W12, W1, W2] | rw [W1] | rw [W2]
    clear yA yB yC yD ya ya' H W1 W2 W12 rB rC id
    generalize p ^ 2 + q' ^ 2 = β at *
    generalize q' * u - p * v = κ at *
    generalize q' * r - p * s = δ at *
    have sq1 : 0 < κ⁻¹ ^ 2 := by positivity
    have sq2 : 0 < δ⁻¹ ^ 2 := by positivity
    have j1 : 0 < (1 - 2 * β * (κ⁻¹ * δ⁻¹)) * β := mul_pos (by linarith) hb
    have j2 : 0 < (1 - 2 * β * (κ⁻¹ * δ⁻¹)) * ((2 + β) * (β * β)) := mul_pos (by linarith) (by positivity)
    have j3 : 0 < β * β * β := by positivity
  · rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> simp only [C1, C2, D1, D2, div_eq_mul_inv]
    · have : 0 < κ⁻¹ ^ 2 * β := by positivity
      linarith
    · linarith
    · linarith
    · have : 0 < δ⁻¹ ^ 2 * (β * β * β) := by positivity
      linarith
  · rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> simp only [C1, C3, D1, D3, div_eq_mul_inv]
    · have : 0 < κ⁻¹ ^ 2 * ((2 + β) ^ 2 * β) := by positivity
      have : 0 < β * (1 + β) := by positivity
      linarith
    all_goals have : 0 < β * (1 + β) := by positivity
    all_goals simpa using this
  · rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> simp only [C1, C2, C3, D1, D2, D3, div_eq_mul_inv]
    · have : 0 < κ⁻¹ ^ 2 * (2 * (2 + β) * β * β) := by positivity
      have : 0 < β * (β * (1 + β)) := by positivity
      linarith
    · have : 0 < β * (β * (1 + β)) := by positivity
      simpa using this
    · have : 0 < β * β := by positivity
      linarith
    · have : 0 < β * (β * (1 + β)) := by positivity
      simpa using this

/-- **Three common blockers, one exceptional** (096b, section 1). -/
theorem three_exceptional (k : Ctx x F t₀ t₁ A B C D) (f : Bl x t₀ A B C D a b c) (g : Bl x t₁ A B C D a' b' c') (ex : ⟪x a, x a'⟫_ℝ = 0)
    (wB : R x B A C ∨ R x B A D ∨ R x B C D) (wC : R x C A B ∨ R x C A D ∨ R x C B D) : False := by
  have q := k.q
  have hx := k.hs.rays
  -- the product of the three overlaps of `A, B, C` is negative
  have neg : ⟪x A, x A⟫_ℝ * ⟪x B, x C⟫_ℝ = -(⟪x A, x B⟫_ℝ * ⟪x A, x C⟫_ℝ) := by
    have h := parseval hx ex (isym f.Aa) (isym g.Aa) (x B) (x C)
    have r1 := f.r; have r2 := g.r
    unfold R at r1 r2
    rw [real_inner_comm (x B) (x a), real_inner_comm (x C) (x a)] at r1
    rw [real_inner_comm (x B) (x a'), real_inner_comm (x C) (x a')] at r2
    have p1 := (self_pos hx a).ne'; have p2 := (self_pos hx a').ne'; have p3 := (self_pos hx A).ne'
    rw [← r1, ← r2, mul_div_cancel_left₀ _ p1, mul_div_cancel_left₀ _ p2] at h
    rw [real_inner_comm (x B) (x A), real_inner_comm (x C) (x A)]
    have : ⟪x B, x A⟫_ℝ * ⟪x C, x A⟫_ℝ / ⟪x A, x A⟫_ℝ = -⟪x B, x C⟫_ℝ := by linarith
    rw [div_eq_iff p3] at this; linarith
  have no : ∀ {P Q T : V}, 0 < ⟪x P, x P⟫_ℝ → ⟪x P, x Q⟫_ℝ * ⟪x P, x T⟫_ℝ * ⟪x Q, x T⟫_ℝ < 0 → ¬R x P Q T := by
    intro P Q T pos n r
    unfold R at r
    rw [← r] at n
    nlinarith [mul_nonneg pos.le (mul_self_nonneg ⟪x Q, x T⟫_ℝ)]
  have n3 : ⟪x A, x B⟫_ℝ * ⟪x A, x C⟫_ℝ * ⟪x B, x C⟫_ℝ < 0 := by
    have h1 := self_pos hx A
    have h2 : 0 < ⟪x A, x A⟫_ℝ * ⟪x B, x C⟫_ℝ ^ 2 := by have := q.bc; positivity
    have h3 : ⟪x A, x A⟫_ℝ * ⟪x B, x C⟫_ℝ ^ 2 = -(⟪x A, x B⟫_ℝ * ⟪x A, x C⟫_ℝ * ⟪x B, x C⟫_ℝ) := by linear_combination ⟪x B, x C⟫_ℝ * neg
    linarith
  have wB := wB.resolve_left (no (self_pos hx B) (by rw [real_inner_comm (x A) (x B)]; linarith))
  have wC := wC.resolve_left (no (self_pos hx C) (by rw [real_inner_comm (x A) (x C), real_inner_comm (x B) (x C)]; linarith))
  rcases wB with b1 | b1
  · exact three_core k f g ex b1 wC
  · rcases wC with c1 | c1
    · exact three_core k.swapBC f.swapBC g.swapBC ex c1 (Or.inr b1)
    · exact b1.unique hx q.BC q.bd q.cd c1

/-! ### Two common blockers (section 2) -/

/-- **The sign at a side** (064p, used with a second missed base): if `t₁` has a ray perpendicular to the axis `a`, the signs of
`B` and of the interior `D` on the coordinates `a`, `c` agree. -/
theorem octant_match (k : Ctx x F t₀ t₁ A B C D) (f : Bl x t₀ A B C D a b c) {v : V} (hv : v ∈ t₁) (av : ⟪x a, x v⟫_ℝ = 0) :
    0 < ⟪x B, x a⟫_ℝ * ⟪x B, x c⟫_ℝ * (⟪x D, x a⟫_ℝ * ⟪x D, x c⟫_ℝ) := by
  by_contra hc
  have hc : ⟪x B, x a⟫_ℝ * ⟪x B, x c⟫_ℝ * (⟪x D, x a⟫_ℝ * ⟪x D, x c⟫_ℝ) < 0 :=
    lt_of_le_of_ne (not_lt.1 hc) (mul_ne_zero (mul_ne_zero f.Ba f.Bc) (mul_ne_zero f.Da f.Dc))
  have sgn : ∀ r : ℝ, r ≠ 0 → ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * r := by
    intro r hr
    rcases lt_or_gt_of_ne hr with h | h
    exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, by norm_num, by linarith⟩]
  obtain ⟨p, hp, hp'⟩ := sgn (⟪x D, x b⟫_ℝ * ⟪x D, x a⟫_ℝ) (mul_ne_zero f.Db f.Da)
  obtain ⟨q, hq, hq'⟩ := sgn (⟪x D, x b⟫_ℝ * ⟪x D, x c⟫_ℝ) (mul_ne_zero f.Db f.Dc)
  have ax := f.swapAB.ax
  have neg : p * q * (⟪x B, x a⟫_ℝ * ⟪x B, x c⟫_ℝ) < 0 := by
    have h1 := mul_pos hp' hq'
    have h2 : 0 < p * q * (⟪x D, x a⟫_ℝ * ⟪x D, x c⟫_ℝ) := by
      have e : p * (⟪x D, x b⟫_ℝ * ⟪x D, x a⟫_ℝ) * (q * (⟪x D, x b⟫_ℝ * ⟪x D, x c⟫_ℝ)) = p * q * (⟪x D, x a⟫_ℝ * ⟪x D, x c⟫_ℝ) * ⟪x D, x b⟫_ℝ ^ 2 := by ring
      rw [e] at h1; exact pos_of_mul_pos_left h1 (sq_nonneg _)
    by_contra h3; push Not at h3
    have h4 := mul_nonneg h3 h2.le
    have h5 : p * q * (⟪x B, x a⟫_ℝ * ⟪x B, x c⟫_ℝ) * (p * q * (⟪x D, x a⟫_ℝ * ⟪x D, x c⟫_ℝ)) =
      p ^ 2 * q ^ 2 * (⟪x B, x a⟫_ℝ * ⟪x B, x c⟫_ℝ * (⟪x D, x a⟫_ℝ * ⟪x D, x c⟫_ℝ)) := by ring
    rw [h5, hp, hq] at h4; linarith
  obtain ⟨t, ht, hm⟩ := k.hs.uncol _ (octant_free ax hp hq)
  have tb := k.hs.base t ht
  have no : ¬Hits (Octant x b a c p q) t := fun ⟨v, v1, v2⟩ => hm v v1 v2
  by_cases h0 : t = t₀
  · refine hm b (h0 ▸ f.hb) ⟨(self_pos k.hs.rays b).ne', ?_, ?_⟩
    · rw [ax.ef]; simp
    · rw [ax.eg]; simp
  by_cases h1 : t = t₁
  · exact no (octant_side ax hp hq tb (h1 ▸ hv) (isym av))
  rcases k.hit t ht h0 h1 with h | h | h | h
  · exact no (octant_side ax hp hq tb h f.Aa)
  · exact no (octant_opposite ax hp hq tb h f.Bb neg)
  · rw [Octant.swap] at no; exact no (octant_side ax.swap hq hp tb h f.Cc)
  · exact hm D h ⟨f.Db, hp'.le, hq'.le⟩

end MissThree
