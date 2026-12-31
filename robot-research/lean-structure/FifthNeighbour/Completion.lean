import FifthNeighbour.Statement
import QuadrantSwitches.Main

/-! Section 3: completing a choice by projections; and the simpler completion by directions that is used in section 2. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches

namespace FifthNeighbour

variable {V : Type} {x : V → E} {p a b : E}

theorem dot_comm (z w : ℝ × ℝ) : dot z w = dot w z := by unfold dot; ring
theorem dot_smul (r : ℝ) (z w : ℝ × ℝ) : dot (r • z) w = r * dot z w := by simp [dot]; ring
theorem dot_smul' (r : ℝ) (z w : ℝ × ℝ) : dot z (r • w) = r * dot z w := by simp [dot]; ring

theorem dot_self_pos {z : ℝ × ℝ} (h : z ≠ 0) : 0 < dot z z := by
  unfold dot
  rcases eq_or_ne z.1 0 with h1 | h1
  · have h2 : z.2 ≠ 0 := fun h2 => h (Prod.ext h1 h2)
    have := mul_self_pos.2 h2
    nlinarith [mul_self_nonneg z.1]
  · have := mul_self_pos.2 h1
    nlinarith [mul_self_nonneg z.2]

/-! ### Right angles in terms of slopes -/

theorem ht_ne (hp : p ≠ 0) {y : E} (h : ⟪p, y⟫_ℝ ≠ 0) : ⟪y, ‖p‖⁻¹ • p⟫_ℝ ≠ 0 := by
  rw [real_inner_smul_right, real_inner_comm]
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hp)) h

/-- Two active rays are perpendicular exactly when their slopes have dot product `-1`. -/
theorem orth_iff (hp : p ≠ 0) (X : Axes p a b) {u w : V} (hu : Active x p u) (hw : Active x p w) :
    Orth x u w ↔ dot (slope p a b (x u)) (slope p a b (x w)) = -1 := by
  have h1 := ht_ne hp hu.1
  have h2 := ht_ne hp hw.1
  unfold Orth dot slope
  rw [(X.frame hp).inner (x u) (x w)]
  generalize ⟪x u, ‖p‖⁻¹ • p⟫_ℝ = k at *
  generalize ⟪x w, ‖p‖⁻¹ • p⟫_ℝ = l at *
  simp only
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_iff (mul_ne_zero h1 h2)]
  constructor <;> intro h <;> linarith

/-- A horizontal ray and an active ray. -/
theorem flat_iff (hp : p ≠ 0) (X : Axes p a b) {h u : V} (hh : Horizontal x p h) (hu : Active x p u) :
    Orth x h u ↔ dot (flat a b (x h)) (slope p a b (x u)) = 0 := by
  have h2 := ht_ne hp hu.1
  have hh : ⟪p, x h⟫_ℝ = 0 := hh
  unfold Orth dot slope flat
  rw [X.inner hp, hh]
  generalize ⟪x u, ‖p‖⁻¹ • p⟫_ℝ = k at *
  simp only
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_zero_iff, or_iff_left h2, zero_mul, mul_zero, add_zero]

theorem flat_ne (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) {h : V} (hh : Horizontal x p h) : flat a b (x h) ≠ 0 :=
  fun e => X.plane hp (hh.off hx hp) ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem flat_flat (hp : p ≠ 0) (X : Axes p a b) {h k : V} (hh : Horizontal x p h) :
    Orth x h k ↔ dot (flat a b (x h)) (flat a b (x k)) = 0 := by
  have hh : ⟪p, x h⟫_ℝ = 0 := hh
  unfold Orth dot flat
  rw [X.inner hp, hh]
  simp

/-- A vector perpendicular to `d ≠ 0` is a multiple of `normal d`. -/
theorem on_normal {d z : ℝ × ℝ} (hd : d ≠ 0) (h : dot d z = 0) : ∃ s : ℝ, z = s • normal d := by
  have hd := dot_self_pos hd
  refine ⟨(d.1 * z.2 - d.2 * z.1) / dot d d, ?_⟩
  unfold dot at *
  ext
  · simp only [normal, Prod.smul_mk, smul_eq_mul]; rw [div_mul_eq_mul_div, eq_div_iff hd.ne']; linear_combination d.1 * h
  · simp only [normal, Prod.smul_mk, smul_eq_mul]; rw [div_mul_eq_mul_div, eq_div_iff hd.ne']; linear_combination d.2 * h

theorem normal_ne {d : ℝ × ℝ} (hd : d ≠ 0) : normal d ≠ 0 := by
  intro e
  have h1 := congrArg Prod.fst e
  have h2 := congrArg Prod.snd e
  simp only [normal, Prod.fst_zero, Prod.snd_zero] at h1 h2
  exact hd (Prod.ext h2 (by simpa using h1))

/-! ### The common part -/

/-- A set `c` of active rays without right angles, compatible with the selected horizontals, with a member in every pair at an
unselected horizontal: with the selected horizontals it is a choice that meets every touched base. -/
theorem choice (hx : IsRays x) (hp : p ≠ 0) {S c : Set V} (hS : Selects x p S) (ha : ∀ u ∈ c, Active x p u)
    (hf : ∀ u ∈ c, ∀ w ∈ c, ¬Orth x u w) (hc : ∀ u ∈ c, ∀ s ∈ S, ¬Orth x s u)
    (hm : ∀ h u w, Horizontal x p h → h ∉ S → Active x p u → Active x p w → Orth x h u → Orth x h w → Orth x u w →
      u ∈ c ∨ w ∈ c) :
    (∀ u ∈ S ∪ c, ∀ w ∈ S ∪ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) ∧ (∀ u ∈ S ∪ c, ∀ r : ℝ, x u ≠ r • p) ∧
      ∀ t, (orthGraph x).IsNClique 3 t → (∃ u ∈ t, Horizontal x p u) → ∃ u ∈ t, u ∈ S ∪ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro u (hu | hu) w (hw | hw) _ o
    · exact hS.free u hu w hw o
    · exact hc w hw u hu o
    · exact hc u hu w hw (osymm o)
    · exact hf u hu w hw o
  · rintro u (hu | hu)
    · exact (hS.hor u hu).off hx hp
    · exact (ha u hu).2
  · rintro t ht ⟨h, hht, hh⟩
    by_cases c0 : h ∈ S
    · exact ⟨h, hht, Or.inl c0⟩
    obtain ⟨u, w, hu, hw, uw, rfl⟩ := tri_mem ht hht
    have hu : Orth x h u := hu.2
    have hw : Orth x h w := hw.2
    have uw : Orth x u w := uw.2
    by_cases Hu : Horizontal x p u
    · exact ⟨u, by simp, Or.inl ((hS.pair h u hh Hu hu).resolve_left c0)⟩
    by_cases Hw : Horizontal x p w
    · exact ⟨w, by simp, Or.inl ((hS.pair h w hh Hw hw).resolve_left c0)⟩
    have Au : Active x p u := ⟨Hu, fun r e => Hw (on_axis hx e uw)⟩
    have Aw : Active x p w := ⟨Hw, fun r e => Hu (on_axis hx e (osymm uw))⟩
    rcases hm h u w hh c0 Au Aw hu hw uw with h | h
    · exact ⟨u, by simp, Or.inr h⟩
    · exact ⟨w, by simp, Or.inr h⟩

/-- An active ray with an unselected horizontal neighbour is compatible with all selected ones. -/
theorem compatible (hx : IsRays x) (hp : p ≠ 0) {S : Set V} (hS : Selects x p S) {h u : V} (hh : Horizontal x p h)
    (n : h ∉ S) (hu : Active x p u) (o : Orth x h u) : ∀ s ∈ S, ¬Orth x s u := fun s hs o' =>
  n (foot_unique hx hp hu hh (hS.hor s hs) o o' ▸ hs)

/-! ### Section 3 -/

/-- The shorter option, with a tie-break between opposite unit vectors. -/
def Short (z : ℝ × ℝ) : Prop := dot z z < 1 ∨ dot z z = 1 ∧ (0 < z.1 ∨ z.1 = 0 ∧ 0 < z.2)

theorem Short.le {z : ℝ × ℝ} (h : Short z) : dot z z ≤ 1 := by rcases h with h | h; exacts [h.le, h.1.le]

/-- Two short options never conflict. -/
theorem short_short {z w : ℝ × ℝ} (hz : Short z) (hw : Short w) : dot z w ≠ -1 := by
  intro h
  have h1 := hz.le
  have h2 := hw.le
  have k : (z.1 + w.1) ^ 2 + (z.2 + w.2) ^ 2 = dot z z + dot w w - 2 := by unfold dot at *; linear_combination 2 * h
  have k1 : z.1 + w.1 = 0 := by nlinarith [sq_nonneg (z.1 + w.1), sq_nonneg (z.2 + w.2)]
  have k2 : z.2 + w.2 = 0 := by nlinarith [sq_nonneg (z.1 + w.1), sq_nonneg (z.2 + w.2)]
  have k3 : dot z z = 1 ∧ dot w w = 1 := by rw [k1, k2] at k; constructor <;> linarith
  rcases hz with hz | ⟨-, hz⟩
  · linarith
  rcases hw with hw | ⟨-, hw⟩
  · linarith
  rcases hz with hz | ⟨hz, hz'⟩ <;> rcases hw with hw | ⟨hw, hw'⟩ <;> linarith

/-- Of the two options on a line one is short. -/
theorem short_or {e : ℝ × ℝ} {s t : ℝ} (h : dot (s • e) (t • e) = -1) : Short (s • e) ∨ Short (t • e) := by
  have h' : s * t * dot e e = -1 := by rw [dot_smul, dot_smul'] at h; linarith
  have h1 : dot (s • e) (s • e) = s * s * dot e e := by rw [dot_smul, dot_smul']; ring
  have h2 : dot (t • e) (t • e) = t * t * dot e e := by rw [dot_smul, dot_smul']; ring
  have h3 : dot (s • e) (s • e) * dot (t • e) (t • e) = 1 := by
    rw [h1, h2]; linear_combination (s * t * dot e e - 1) * h'
  have n1 : 0 ≤ dot (s • e) (s • e) := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have n2 : 0 ≤ dot (t • e) (t • e) := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rcases lt_trichotomy (dot (s • e) (s • e)) 1 with c | c | c
  · exact Or.inl (Or.inl c)
  · have c' : dot (t • e) (t • e) = 1 := by rw [c, one_mul] at h3; exact h3
    -- opposite unit vectors
    have k : (s + t) * dot e e * (s + t) = 0 := by linear_combination -h1 - h2 + c + c' + 2 * h'
    have E0 : dot e e ≠ 0 := by intro z; rw [z, mul_zero] at h'; norm_num at h'
    have st : t = -s := by
      rcases mul_eq_zero.1 k with k | k
      · linarith [(mul_eq_zero.1 k).resolve_right E0]
      · linarith
    subst st
    have e1 : ((-s) • e).1 = -(s • e).1 := by simp
    have e2 : ((-s) • e).2 = -(s • e).2 := by simp
    rcases lt_trichotomy (s • e).1 0 with d | d | d
    · exact Or.inr (Or.inr ⟨c', Or.inl (by linarith)⟩)
    · rcases lt_trichotomy (s • e).2 0 with f | f | f
      · exact Or.inr (Or.inr ⟨c', Or.inr ⟨by linarith, by linarith⟩⟩)
      · exfalso; unfold dot at c; rw [d, f] at c; norm_num at c
      · exact Or.inl (Or.inr ⟨c, Or.inr ⟨d, f⟩⟩)
    · exact Or.inl (Or.inr ⟨c, Or.inl d⟩)
  · right; left
    by_contra! g
    nlinarith

/-- **Section 3: completing a choice by projections.**  Let `S` select one horizontal ray from each perpendicular pair and let
the roots `Q` be active rays compatible with `S`.  If no two slopes reached from the roots by repeated projection onto the lines
perpendicular to the unselected horizontals have dot product `-1`, the roots and `S` can be completed to a choice of 1s without
right angle, off the pole, that meets every base with a horizontal ray.  (Any number of rays, of roots and of horizontals.) -/
theorem completion (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) {S Q : Set V} (hS : Selects x p S)
    (hQ : ∀ u ∈ Q, Active x p u) (hc : ∀ u ∈ Q, ∀ s ∈ S, ¬Orth x s u)
    (hR : ∀ z w, Reach (activeLines x p a b S) ((fun u => slope p a b (x u)) '' Q) z →
      Reach (activeLines x p a b S) ((fun u => slope p a b (x u)) '' Q) w → dot z w ≠ -1) :
    ∃ c : Set V, (∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) ∧ (∀ u ∈ c, ∀ r : ℝ, x u ≠ r • p) ∧ S ⊆ c ∧ Q ⊆ c ∧
      ∀ t, (orthGraph x).IsNClique 3 t → (∃ u ∈ t, Horizontal x p u) → ∃ u ∈ t, u ∈ c := by
  set R := Reach (activeLines x p a b S) ((fun u => slope p a b (x u)) '' Q) with hRdef
  let F : Set V := {u | Active x p u ∧ (∀ s ∈ S, ¬Orth x s u) ∧ R (slope p a b (x u))}
  let G : Set V := {u | Active x p u ∧ Short (slope p a b (x u)) ∧ ∃ h w, Horizontal x p h ∧ h ∉ S ∧ Active x p w ∧
    Orth x h u ∧ Orth x h w ∧ Orth x u w ∧ w ∉ F}
  -- a reached slope never meets the shorter option of an unhit pair
  have FG : ∀ r ∈ F, ∀ u ∈ G, ¬Orth x r u := by
    rintro r ⟨ar, -, hr⟩ u ⟨au, -, h, w, hh, hhS, aw, o1, o2, o3, hw⟩ o
    refine hw ⟨aw, compatible hx hp hS hh hhS aw o2, ?_⟩
    have fn := flat_ne hx hp X hh
    obtain ⟨s, hs⟩ := on_normal fn ((flat_iff hp X hh au).1 o1)
    obtain ⟨t, ht⟩ := on_normal fn ((flat_iff hp X hh aw).1 o2)
    have q1 := (orth_iff hp X au aw).1 o3
    have q2 := (orth_iff hp X ar au).1 o
    have st := Reach.step (⟨h, hh, hhS, rfl⟩ : normal (flat a b (x h)) ∈ activeLines x p a b S) hr
    have : slope p a b (x w) = onto (normal (flat a b (x h))) (slope p a b (x r)) := by
      rw [ht]
      unfold onto
      congr 1
      have E0 := (dot_self_pos (normal_ne fn)).ne'
      rw [hs, ht, dot_smul, dot_smul'] at q1
      rw [hs, dot_smul'] at q2
      have s0 : s ≠ 0 := by rintro rfl; norm_num at q2
      rw [eq_div_iff E0]
      apply mul_left_cancel₀ s0
      linarith
    rw [this]; exact st
  obtain ⟨h1, h2, h3⟩ := choice hx hp (c := F ∪ G) hS (by rintro u (h | h) <;> exact h.1)
    (by
      rintro u (hu | hu) w (hw | hw) o
      · exact hR _ _ hu.2.2 hw.2.2 ((orth_iff hp X hu.1 hw.1).1 o)
      · exact FG u hu w hw o
      · exact FG w hw u hu (osymm o)
      · exact short_short hu.2.1 hw.2.1 ((orth_iff hp X hu.1 hw.1).1 o))
    (by
      rintro u (hu | ⟨au, -, h, w, hh, hhS, -, o, -⟩)
      · exact hu.2.1
      · exact compatible hx hp hS hh hhS au o)
    (by
      intro h u w hh hhS au aw o1 o2 o3
      by_cases hu : u ∈ F
      · exact Or.inl (Or.inl hu)
      by_cases hw : w ∈ F
      · exact Or.inr (Or.inl hw)
      have fn := flat_ne hx hp X hh
      obtain ⟨s, hs⟩ := on_normal fn ((flat_iff hp X hh au).1 o1)
      obtain ⟨t, ht⟩ := on_normal fn ((flat_iff hp X hh aw).1 o2)
      have q1 := (orth_iff hp X au aw).1 o3
      rw [hs, ht] at q1
      rcases short_or q1 with c | c
      · exact Or.inl (Or.inr ⟨au, by rw [hs]; exact c, h, w, hh, hhS, aw, o1, o2, o3, hw⟩)
      · exact Or.inr (Or.inr ⟨aw, by rw [ht]; exact c, h, u, hh, hhS, au, o2, o1, osymm o3, hu⟩))
  exact ⟨_, h1, h2, Set.subset_union_left, fun u hu => Or.inr (Or.inl ⟨hQ u hu, hc u hu, Reach.root ⟨u, hu, rfl⟩⟩), h3⟩

/-! ### Completion by directions -/

/-- **The sector choice.**  For each unselected horizontal `g` one of the two directions `d g` of its line is chosen, no two of
them more than 90 degrees apart.  All active rays on these lines in the chosen directions, and a set `C` of active rays at most
90 degrees from all chosen directions, are completed by `S`. -/
theorem sector (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) {S C : Set V} (hS : Selects x p S) (d : V → ℝ × ℝ)
    (hd : ∀ g, Horizontal x p g → g ∉ S → d g ≠ 0 ∧ dot (flat a b (x g)) (d g) = 0)
    (hdd : ∀ g g', Horizontal x p g → g ∉ S → Horizontal x p g' → g' ∉ S → 0 ≤ dot (d g) (d g'))
    (hC : ∀ u ∈ C, Active x p u) (hCS : ∀ u ∈ C, ∀ s ∈ S, ¬Orth x s u) (hCC : ∀ u ∈ C, ∀ w ∈ C, ¬Orth x u w)
    (hCd : ∀ u ∈ C, ∀ g, Horizontal x p g → g ∉ S → 0 ≤ dot (slope p a b (x u)) (d g)) :
    ∃ c : Set V, (∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) ∧ (∀ u ∈ c, ∀ r : ℝ, x u ≠ r • p) ∧ C ⊆ c ∧
      (∀ u g, Active x p u → Horizontal x p g → g ∉ S → Orth x g u → 0 < dot (slope p a b (x u)) (d g) → u ∈ c) ∧
      ∀ t, (orthGraph x).IsNClique 3 t → (∃ u ∈ t, Horizontal x p u) → ∃ u ∈ t, u ∈ c := by
  let F : Set V := {u | Active x p u ∧ ∃ g, Horizontal x p g ∧ g ∉ S ∧ Orth x g u ∧ 0 < dot (slope p a b (x u)) (d g)}
  have mul : ∀ u g, Active x p u → Horizontal x p g → g ∉ S → Orth x g u → ∃ s : ℝ, slope p a b (x u) = s • d g := by
    intro u g au hg gS o
    have fn := flat_ne hx hp X hg
    obtain ⟨n0, n1⟩ := hd g hg gS
    obtain ⟨s, hs⟩ := on_normal fn ((flat_iff hp X hg au).1 o)
    obtain ⟨t, ht⟩ := on_normal fn n1
    have t0 : t ≠ 0 := by rintro rfl; exact n0 (by rw [ht, zero_smul])
    exact ⟨s / t, by rw [hs, ht, smul_smul, div_mul_cancel₀ _ t0]⟩
  have pos : ∀ u g, Active x p u → Horizontal x p g → g ∉ S → Orth x g u → 0 < dot (slope p a b (x u)) (d g) →
      ∃ s : ℝ, 0 < s ∧ slope p a b (x u) = s • d g := by
    intro u g au hg gS o h
    obtain ⟨s, hs⟩ := mul u g au hg gS o
    refine ⟨s, ?_, hs⟩
    rw [hs, dot_smul] at h
    exact (pos_iff_pos_of_mul_pos h).2 (dot_self_pos (hd g hg gS).1)
  have FC : ∀ u ∈ F, ∀ w ∈ C, ¬Orth x u w := by
    rintro u ⟨au, g, hg, gS, o, h⟩ w hw o'
    obtain ⟨s, s0, hs⟩ := pos u g au hg gS o h
    have := (orth_iff hp X au (hC w hw)).1 o'
    have k := hCd w hw g hg gS
    rw [hs, dot_smul, dot_comm] at this
    nlinarith [mul_nonneg s0.le k]
  obtain ⟨h1, h2, h3⟩ := choice hx hp (c := F ∪ C) hS (by rintro u (h | h); exacts [h.1, hC u h])
    (by
      rintro u (hu | hu) w (hw | hw) o
      · obtain ⟨au, g, hg, gS, o1, h⟩ := hu
        obtain ⟨aw, g', hg', gS', o1', h'⟩ := hw
        obtain ⟨s, s0, hs⟩ := pos u g au hg gS o1 h
        obtain ⟨s', s0', hs'⟩ := pos w g' aw hg' gS' o1' h'
        have := (orth_iff hp X au aw).1 o
        rw [hs, hs', dot_smul, dot_smul'] at this
        have := mul_nonneg s0.le (mul_nonneg s0'.le (hdd g g' hg gS hg' gS'))
        linarith
      · exact FC u hu w hw o
      · exact FC w hw u hu (osymm o)
      · exact hCC u hu w hw o)
    (by
      rintro u (⟨au, g, hg, gS, o1, h⟩ | hu)
      · exact compatible hx hp hS hg gS au o1
      · exact hCS u hu)
    (by
      intro h u w hh hhS au aw o1 o2 o3
      obtain ⟨s, hs⟩ := mul u h au hh hhS o1
      obtain ⟨t, ht⟩ := mul w h aw hh hhS o2
      have q := (orth_iff hp X au aw).1 o3
      have E0 := dot_self_pos (hd h hh hhS).1
      rw [hs, ht, dot_smul, dot_smul'] at q
      rcases lt_or_ge 0 s with c | c
      · exact Or.inl (Or.inl ⟨au, h, hh, hhS, o1, by rw [hs, dot_smul]; positivity⟩)
      · have : 0 < t := by
          by_contra! c'
          have := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos c c') E0.le
          linarith
        exact Or.inr (Or.inl ⟨aw, h, hh, hhS, o2, by rw [ht, dot_smul]; positivity⟩))
  exact ⟨_, h1, h2, fun u hu => Or.inr (Or.inr hu), fun u g au hg gS o h => Or.inr (Or.inl ⟨au, g, hg, gS, o, h⟩), h3⟩

end FifthNeighbour
