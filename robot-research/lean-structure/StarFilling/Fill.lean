import StarFilling.Tools

/-! # Filling two stars (064m, section 2) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart SharedRays

namespace StarFilling

variable {V : Type} {x y : V → E} {F : Finset (Finset V)}

/-- The sector of one star: slopes between `-1/q` (excluded) and `q`. -/
def Sector (x : V → E) (u : V) (h w : E) (q : ℝ) : Set V :=
  {a | ⟪x u, x a⟫_ℝ = 0 ∧ ⟪x a, h⟫_ℝ ≠ 0 ∧ ⟪x a, w⟫_ℝ / ⟪x a, h⟫_ℝ ≤ q ∧ -(⟪x a, w⟫_ℝ / ⟪x a, h⟫_ℝ) * q < 1}

/-- In the plane of `u` with the unit directions `h`, `w`. -/
theorem plane_inner (hx : IsRays x) {u a : V} {h w : E} (nh : ‖h‖ = 1) (nw : ‖w‖ = 1) (hw : ⟪h, w⟫_ℝ = 0)
    (uh : ⟪x u, h⟫_ℝ = 0) (uw : ⟪x u, w⟫_ℝ = 0) (ua : ⟪x u, x a⟫_ℝ = 0) (z : E) :
    ⟪x a, z⟫_ℝ = ⟪x a, h⟫_ℝ * ⟪z, h⟫_ℝ + ⟪x a, w⟫_ℝ * ⟪z, w⟫_ℝ := by
  have f : IsFrame (nn (x u)) h w := ⟨nn_norm (hx.ne_zero u), nh, nw, by unfold nn; rw [real_inner_smul_left, uh, mul_zero],
    by unfold nn; rw [real_inner_smul_left, uw, mul_zero], hw⟩
  have := f.inner (x a) z
  rw [this]
  have : ⟪x a, nn (x u)⟫_ℝ = 0 := by unfold nn; rw [real_inner_smul_right, real_inner_comm, ua, mul_zero]
  rw [this]; ring

/-- Every base through `u` has a ray in the sector. -/
theorem sector_hits (hx : IsRays x) {u : V} {h w : E} (nh : ‖h‖ = 1) (nw : ‖w‖ = 1) (hw : ⟪h, w⟫_ℝ = 0)
    (uh : ⟪x u, h⟫_ℝ = 0) (uw : ⟪x u, w⟫_ℝ = 0) {q : ℝ} (hq : 0 ≤ q) {t : Finset V} (ht : IsBase x t) (ut : u ∈ t) : Hits (Sector x u h w q) t := by
  obtain ⟨a, ha, b, hb, ua, ub, ab, -⟩ := base_split ht ut
  have aa := plane_inner hx nh nw hw uh uw ua (x a)
  have bb := plane_inner hx nh nw hw uh uw ub (x b)
  have ab' := plane_inner hx nh nw hw uh uw ua (x b)
  have pa := self_pos hx a; have pb := self_pos hx b
  rw [ab] at ab'; rw [aa] at pa; rw [bb] at pb
  have key : ∀ c, c ∈ t → ⟪x u, x c⟫_ℝ = 0 → ⟪x c, h⟫_ℝ ≠ 0 → ⟪x c, w⟫_ℝ = 0 → Hits (Sector x u h w q) t := by
    intro c ct uc h1 h2
    exact ⟨c, ct, uc, h1, by rw [h2, zero_div]; exact hq, by rw [h2]; norm_num⟩
  by_cases a0 : ⟪x a, h⟫_ℝ = 0
  · rw [a0] at ab' pa
    have aw : ⟪x a, w⟫_ℝ ≠ 0 := by intro h'; rw [h'] at pa; simp at pa
    have bw : ⟪x b, w⟫_ℝ = 0 := by
      have : ⟪x a, w⟫_ℝ * ⟪x b, w⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left aw
    exact key b hb ub (by intro h'; rw [h', bw] at pb; simp at pb) bw
  by_cases b0 : ⟪x b, h⟫_ℝ = 0
  · rw [b0] at ab' pb
    have bw : ⟪x b, w⟫_ℝ ≠ 0 := by intro h'; rw [h'] at pb; simp at pb
    have aw : ⟪x a, w⟫_ℝ = 0 := by
      have : ⟪x a, w⟫_ℝ * ⟪x b, w⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right bw
    exact key a ha ua a0 aw
  have st : ⟪x a, w⟫_ℝ / ⟪x a, h⟫_ℝ * (⟪x b, w⟫_ℝ / ⟪x b, h⟫_ℝ) = -1 := by field_simp; linarith
  generalize hs : ⟪x a, w⟫_ℝ / ⟪x a, h⟫_ℝ = s at st
  generalize hs' : ⟪x b, w⟫_ℝ / ⟪x b, h⟫_ℝ = s' at st
  have pick : ∀ c d : V, c ∈ t → d ∈ t → ⟪x u, x c⟫_ℝ = 0 → ⟪x u, x d⟫_ℝ = 0 → ⟪x c, h⟫_ℝ ≠ 0 → ⟪x d, h⟫_ℝ ≠ 0 →
      ∀ r r' : ℝ, ⟪x c, w⟫_ℝ / ⟪x c, h⟫_ℝ = r → ⟪x d, w⟫_ℝ / ⟪x d, h⟫_ℝ = r' → r * r' = -1 → 0 < r → Hits (Sector x u h w q) t := by
    intro c d ct dt uc ud c0 d0 r r' e e' rr r0
    rcases le_or_gt r q with h1 | h1
    · exact ⟨c, ct, uc, c0, by rw [e]; exact h1, by rw [e]; nlinarith⟩
    · refine ⟨d, dt, ud, d0, ?_, ?_⟩
      · rw [e']; by_contra h'; push Not at h'; nlinarith
      · rw [e']
        have : 0 < -r' := by by_contra h'; push Not at h'; nlinarith
        calc -r' * q < -r' * r := mul_lt_mul_of_pos_left h1 this
          _ = 1 := by linarith
  rcases lt_trichotomy s 0 with h1 | h1 | h1
  · exact pick b a hb ha ub ua b0 a0 s' s hs' hs (by linarith) (by by_contra h'; push Not at h'; nlinarith)
  · rw [h1] at st; norm_num at st
  · exact pick a b ha hb ua ub a0 b0 s s' hs hs' st h1

/-- **Filling two stars** (064m, section 2; slopes and thresholds (1), (2)).  `h` is a unit common normal of the centres
`u`, `v`; `w₁`, `w₂` are unit directions in their planes, perpendicular to `h`, with `p = w₁·w₂ ≥ 0`.  The prescribed rays `P`
have no right angle, are not perpendicular to `h`, and their slopes lie in `[-N₁, L₁]` and `[-N₂, L₂]`.  If
`N₁ max(L₁, p L₂) < 1` and `N₂ max(L₂, p L₁) < 1`, then `P` extends to a set without a right angle that hits every base
through `u` or `v`. -/
theorem fill (hx : IsRays x) {u v : V} {h w₁ w₂ : E} (nh : ‖h‖ = 1) (n₁ : ‖w₁‖ = 1) (n₂ : ‖w₂‖ = 1)
    (h1 : ⟪h, w₁⟫_ℝ = 0) (h2 : ⟪h, w₂⟫_ℝ = 0) (uh : ⟪x u, h⟫_ℝ = 0) (vh : ⟪x v, h⟫_ℝ = 0) (uw : ⟪x u, w₁⟫_ℝ = 0) (vw : ⟪x v, w₂⟫_ℝ = 0)
    (hp : 0 ≤ ⟪w₁, w₂⟫_ℝ) {P : Set V} (hP : NoRightAngle x P) {L₁ N₁ L₂ N₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (b : ∀ a ∈ P, ⟪x a, h⟫_ℝ ≠ 0 ∧ -N₁ ≤ ⟪x a, w₁⟫_ℝ / ⟪x a, h⟫_ℝ ∧ ⟪x a, w₁⟫_ℝ / ⟪x a, h⟫_ℝ ≤ L₁ ∧
      -N₂ ≤ ⟪x a, w₂⟫_ℝ / ⟪x a, h⟫_ℝ ∧ ⟪x a, w₂⟫_ℝ / ⟪x a, h⟫_ℝ ≤ L₂)
    (c11 : N₁ * L₁ < 1) (c12 : N₁ * (⟪w₁, w₂⟫_ℝ * L₂) < 1) (c22 : N₂ * L₂ < 1) (c21 : N₂ * (⟪w₁, w₂⟫_ℝ * L₁) < 1) :
    ∃ c : Set V, P ⊆ c ∧ NoRightAngle x c ∧ u ∉ c ∧ v ∉ c ∧ ∀ t, IsBase x t → u ∈ t ∨ v ∈ t → Hits c t := by
  set p := ⟪w₁, w₂⟫_ℝ with hpdef
  have p1 : p ≤ 1 := by have := real_inner_le_norm w₁ w₂; rw [n₁, n₂] at this; linarith
  set q₁ := max L₁ (p * L₂) with hq₁
  set q₂ := max L₂ (p * L₁) with hq₂
  have q1 : 0 ≤ q₁ := hL₁.trans (le_max_left _ _)
  have q2 : 0 ≤ q₂ := hL₂.trans (le_max_left _ _)
  have i1 : ∀ {a}, ⟪x u, x a⟫_ℝ = 0 → ∀ z, ⟪x a, z⟫_ℝ = ⟪x a, h⟫_ℝ * ⟪z, h⟫_ℝ + ⟪x a, w₁⟫_ℝ * ⟪z, w₁⟫_ℝ := fun ua => plane_inner hx nh n₁ h1 uh uw ua
  have i2 : ∀ {a}, ⟪x v, x a⟫_ℝ = 0 → ∀ z, ⟪x a, z⟫_ℝ = ⟪x a, h⟫_ℝ * ⟪z, h⟫_ℝ + ⟪x a, w₂⟫_ℝ * ⟪z, w₂⟫_ℝ := fun va => plane_inner hx nh n₂ h2 vh vw va
  -- a slope in a sector and a slope of a prescribed ray
  have num : ∀ {s r q N L : ℝ}, 0 ≤ q → s ≤ q → -s * q < 1 → -N ≤ r → r ≤ L → L ≤ q → N * q < 1 → s * r ≠ -1 := by
    intro s r q N L hq s1 s2 r1 r2 Lq Nq e
    rcases lt_trichotomy s 0 with h' | h' | h'
    · have : -s * r ≤ -s * q := mul_le_mul_of_nonneg_left (r2.trans Lq) (by linarith)
      linarith
    · rw [h'] at e; norm_num at e
    · have hr : 0 < -r := by by_contra h''; push Not at h''; nlinarith
      have : s * -r ≤ q * N := mul_le_mul s1 (by linarith) hr.le hq
      linarith
  have N1q : N₁ * q₁ < 1 := by rw [hq₁]; rcases max_choice L₁ (p * L₂) with h' | h' <;> rw [h'] <;> assumption
  have N2q : N₂ * q₂ < 1 := by rw [hq₂]; rcases max_choice L₂ (p * L₁) with h' | h' <;> rw [h'] <;> assumption
  have PS1 : ∀ a ∈ Sector x u h w₁ q₁, ∀ z ∈ P, ⟪x a, x z⟫_ℝ ≠ 0 := by
    rintro a ⟨ua, a0, a1, a2⟩ z hz e
    obtain ⟨z0, z1, z2, -, -⟩ := b z hz
    rw [i1 ua] at e
    refine num q1 a1 a2 z1 z2 (le_max_left _ _) N1q ?_
    field_simp; linarith
  have PS2 : ∀ a ∈ Sector x v h w₂ q₂, ∀ z ∈ P, ⟪x a, x z⟫_ℝ ≠ 0 := by
    rintro a ⟨ua, a0, a1, a2⟩ z hz e
    obtain ⟨z0, -, -, z1, z2⟩ := b z hz
    rw [i2 ua] at e
    refine num q2 a1 a2 z1 z2 (le_max_left _ _) N2q ?_
    field_simp; linarith
  have num2 : ∀ {s r q : ℝ}, s ≤ q → -s * q < 1 → r ≤ q → -r * q < 1 → s * r ≠ -1 := by
    intro s r q s1 s2 r1 r2 e
    rcases lt_trichotomy s 0 with h' | h' | h'
    · nlinarith
    · rw [h'] at e; norm_num at e
    · have hr : 0 < -r := by by_contra h''; push Not at h''; nlinarith
      nlinarith
  have S11 : NoRightAngle x (Sector x u h w₁ q₁) := by
    rintro a ⟨ua, a0, a1, a2⟩ z ⟨uz, z0, z1, z2⟩ - e
    rw [i1 ua] at e
    refine num2 a1 a2 z1 z2 ?_
    field_simp; linarith
  have S22 : NoRightAngle x (Sector x v h w₂ q₂) := by
    rintro a ⟨ua, a0, a1, a2⟩ z ⟨uz, z0, z1, z2⟩ - e
    rw [i2 ua] at e
    refine num2 a1 a2 z1 z2 ?_
    field_simp; linarith
  have pq1 : p * q₁ ≤ q₂ := by
    rw [hq₁]
    rcases max_choice L₁ (p * L₂) with h' | h' <;> rw [h']
    · exact le_max_right _ _
    · refine le_trans ?_ (le_max_left _ _)
      have : p * p ≤ 1 := by nlinarith
      nlinarith
  have pq2 : p * q₂ ≤ q₁ := by
    rw [hq₂]
    rcases max_choice L₂ (p * L₁) with h' | h' <;> rw [h']
    · exact le_max_right _ _
    · refine le_trans ?_ (le_max_left _ _)
      have : p * p ≤ 1 := by nlinarith
      nlinarith
  have S12 : ∀ a ∈ Sector x u h w₁ q₁, ∀ z ∈ Sector x v h w₂ q₂, ⟪x a, x z⟫_ℝ ≠ 0 := by
    rintro a ⟨ua, a0, a1, a2⟩ z ⟨vz, z0, z1, z2⟩ e
    rw [i1 ua] at e
    have zw : ⟪x z, w₁⟫_ℝ = ⟪x z, w₂⟫_ℝ * p := by rw [i2 vz, real_inner_comm h w₁, h1, hpdef]; ring
    rw [zw] at e
    have e' : ⟪x a, w₁⟫_ℝ / ⟪x a, h⟫_ℝ * (⟪x z, w₂⟫_ℝ / ⟪x z, h⟫_ℝ) * p = -1 := by field_simp; linarith
    generalize ⟪x a, w₁⟫_ℝ / ⟪x a, h⟫_ℝ = s at *
    generalize ⟪x z, w₂⟫_ℝ / ⟪x z, h⟫_ℝ = r at *
    rcases lt_trichotomy s 0 with h' | h' | h'
    · have hr : 0 < r := by
        by_contra h''; push Not at h''
        have := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h'.le h'') hp; linarith
      have : -s * (p * r) ≤ -s * q₁ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left z1 hp).trans pq2) (by linarith)
      nlinarith
    · rw [h'] at e'; norm_num at e'
    · have hr : 0 < -r := by
        by_contra h''; push Not at h''
        have := mul_nonneg (mul_nonneg h'.le (by linarith : 0 ≤ r)) hp; linarith
      have : -r * (p * s) ≤ -r * q₂ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left a1 hp).trans pq1) hr.le
      nlinarith
  have sym : ∀ {p q : V}, ⟪x p, x q⟫_ℝ = 0 → ⟪x q, x p⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  refine ⟨P ∪ (Sector x u h w₁ q₁ ∪ Sector x v h w₂ q₂), Set.subset_union_left, ?_, ?_, ?_, ?_⟩
  · rintro a (ha | ha | ha) c (hc | hc | hc) n
    · exact hP a ha c hc n
    · exact fun e => PS1 c hc a ha (sym e)
    · exact fun e => PS2 c hc a ha (sym e)
    · exact PS1 a ha c hc
    · exact S11 a ha c hc n
    · exact S12 a ha c hc
    · exact PS2 a ha c hc
    · exact fun e => S12 c hc a ha (sym e)
    · exact S22 a ha c hc n
  · rintro (h' | h' | h')
    · exact (b u h').1 uh
    · exact h'.2.1 uh
    · exact h'.2.1 uh
  · rintro (h' | h' | h')
    · exact (b v h').1 vh
    · exact h'.2.1 vh
    · exact h'.2.1 vh
  · rintro t ht (ut | vt)
    · obtain ⟨a, at', ha⟩ := sector_hits hx nh n₁ h1 uh uw q1 ht ut
      exact ⟨a, at', Or.inr (Or.inl ha)⟩
    · obtain ⟨a, at', ha⟩ := sector_hits hx nh n₂ h2 vh vw q2 ht vt
      exact ⟨a, at', Or.inr (Or.inr ha)⟩

/-- **The same in coordinates** ((1) of 096).  The centres are `(1, c, 0)` and `(1, d, 0)` with `1 + cd ≥ 0`; a prescribed ray
`(x, y, z)` needs `z ≠ 0` and has the slopes `(y - cx)/z`, `(y - dx)/z` (not normalised).  The conditions contain no roots. -/
theorem fill_coord (hx : IsRays x) {u v : V} {c d : ℝ} (hu : x u = !₂[1, c, 0]) (hv : x v = !₂[1, d, 0]) (hcd : 0 ≤ 1 + c * d)
    {P : Set V} (hP : NoRightAngle x P) {L₁ N₁ L₂ N₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (b : ∀ a ∈ P, x a 2 ≠ 0 ∧ -N₁ ≤ (x a 1 - c * x a 0) / x a 2 ∧ (x a 1 - c * x a 0) / x a 2 ≤ L₁ ∧
      -N₂ ≤ (x a 1 - d * x a 0) / x a 2 ∧ (x a 1 - d * x a 0) / x a 2 ≤ L₂)
    (c11 : N₁ * L₁ < 1 + c ^ 2) (c12 : N₁ * L₂ * (1 + c * d) < (1 + c ^ 2) * (1 + d ^ 2)) (c22 : N₂ * L₂ < 1 + d ^ 2)
    (c21 : N₂ * L₁ * (1 + c * d) < (1 + c ^ 2) * (1 + d ^ 2)) :
    ∃ s : Set V, P ⊆ s ∧ NoRightAngle x s ∧ u ∉ s ∧ v ∉ s ∧ ∀ t, IsBase x t → u ∈ t ∨ v ∈ t → Hits s t := by
  have hm : ∀ c : ℝ, 0 < √(1 + c ^ 2) := fun c => by positivity
  have hsq : ∀ c : ℝ, √(1 + c ^ 2) ^ 2 = 1 + c ^ 2 := fun c => Real.sq_sqrt (by positivity)
  have norm1 : ∀ w : E, ⟪w, w⟫_ℝ = 1 → ‖w‖ = 1 := fun w hw => by
    rw [real_inner_self_eq_norm_sq] at hw; nlinarith [norm_nonneg w]
  have unit : ∀ c : ℝ, ‖(!₂[-c / √(1 + c ^ 2), 1 / √(1 + c ^ 2), 0] : E)‖ = 1 := by
    intro c; apply norm1
    rw [inner_eq]; simp; have := hm c; have := hsq c; field_simp; linarith
  have p : ⟪(!₂[-c / √(1 + c ^ 2), 1 / √(1 + c ^ 2), 0] : E), !₂[-d / √(1 + d ^ 2), 1 / √(1 + d ^ 2), 0]⟫_ℝ =
      (1 + c * d) / (√(1 + c ^ 2) * √(1 + d ^ 2)) := by
    rw [inner_eq]; simp; have := hm c; have := hm d; field_simp; ring
  have s : ∀ (c : ℝ) (a : V), ⟪x a, (!₂[-c / √(1 + c ^ 2), 1 / √(1 + c ^ 2), 0] : E)⟫_ℝ / ⟪x a, (!₂[0, 0, 1] : E)⟫_ℝ =
      (x a 1 - c * x a 0) / x a 2 / √(1 + c ^ 2) := by
    intro c a
    rw [inner_eq, inner_eq]; simp; have := hm c
    by_cases h0 : x a 2 = 0
    · rw [h0]; simp
    · field_simp; ring
  have mc := hm c; have md := hm d; have sc := hsq c; have sd := hsq d
  refine fill hx (h := !₂[0, 0, 1]) (w₁ := !₂[-c / √(1 + c ^ 2), 1 / √(1 + c ^ 2), 0]) (w₂ := !₂[-d / √(1 + d ^ 2), 1 / √(1 + d ^ 2), 0])
    (L₁ := L₁ / √(1 + c ^ 2)) (N₁ := N₁ / √(1 + c ^ 2)) (L₂ := L₂ / √(1 + d ^ 2)) (N₂ := N₂ / √(1 + d ^ 2))
    (norm1 _ (by rw [inner_eq]; simp)) (unit c) (unit d) (by rw [inner_eq]; simp) (by rw [inner_eq]; simp) (by rw [hu, inner_eq]; simp)
    (by rw [hv, inner_eq]; simp) (by rw [hu, inner_eq]; simp; ring) (by rw [hv, inner_eq]; simp; ring) (by rw [p]; positivity) hP (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨b0, b1, b2, b3, b4⟩ := b a ha
    rw [s, s]
    refine ⟨by rw [inner_eq]; simpa using b0, ?_, ?_, ?_, ?_⟩
    · rw [← neg_div]; gcongr
    · gcongr
    · rw [← neg_div]; gcongr
    · gcongr
  · rw [div_mul_div_comm, ← pow_two, sc, div_lt_one (by positivity)]; exact c11
  · rw [p]
    have : N₁ / √(1 + c ^ 2) * ((1 + c * d) / (√(1 + c ^ 2) * √(1 + d ^ 2)) * (L₂ / √(1 + d ^ 2))) =
      N₁ * L₂ * (1 + c * d) / (√(1 + c ^ 2) ^ 2 * √(1 + d ^ 2) ^ 2) := by field_simp
    rw [this, sc, sd, div_lt_one (by positivity)]; exact c12
  · rw [div_mul_div_comm, ← pow_two, sd, div_lt_one (by positivity)]; exact c22
  · rw [p]
    have : N₂ / √(1 + d ^ 2) * ((1 + c * d) / (√(1 + c ^ 2) * √(1 + d ^ 2)) * (L₁ / √(1 + c ^ 2))) =
      N₂ * L₁ * (1 + c * d) / (√(1 + c ^ 2) ^ 2 * √(1 + d ^ 2) ^ 2) := by field_simp
    rw [this, sc, sd, div_lt_one (by positivity)]; exact c21

end StarFilling
