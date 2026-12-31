import ThirtySixContacts.Centre

/-! # Restriction to quarters, formula (3) of 057v, and the deletion of a mark -/

open MeasureTheory Set Real
open scoped InnerProductSpace
open TriangleRules (E)

namespace ThirtySixContacts

open Polygon Mates
open TwoWinners (gapF)
open PatternRule (dir)
open TwoAverages (K kk h0 LL Ang mem_Ang BeatA BothA K_mid K_nonneg)

/-! ### `h` and `d` from the integral `K` -/

lemma hh_eq {v : ℝ} (h1 : v ≤ π) (h0 : 0 ≤ v) : hh v = 2 * K (v / 2) / π := by
  have hπ := pi_pos
  unfold hh
  split_ifs with h
  · congr 1
    have e : ∫ t in v..(π / 2), (√(1 - 1 / (3 * cos (t / 2) ^ 2)) - 1 / √3) = ∫ t in v..(π / 2), kk (t / 2) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le h.le] at ht
      have c : √2 / 2 ≤ cos (t / 2) := by
        rw [← cos_pi_div_four]; exact cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith) (by linarith [ht.2])
      have c2 : 1 / 2 ≤ cos (t / 2) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) c 2
        rw [div_pow, sq_sqrt (by norm_num)] at this; linarith
      show √(1 - 1 / (3 * cos (t / 2) ^ 2)) - 1 / √3 = kk (t / 2)
      unfold TwoAverages.kk SharedWinner.z1
      rw [max_eq_left c2, one_div (√3)]
    rw [e, intervalIntegral.integral_comp_div (fun t => kk t) two_ne_zero, TwoAverages.K_sub,
      TwoAverages.K_far (y := π / 2 / 2) (by linarith) (by linarith), smul_eq_mul, sub_zero]
  · rw [TwoAverages.K_far (by linarith) (by linarith)]; simp

lemma dd_eq {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ π / 2) : dd u = (2 * K (u / 2) - K u) / π := by
  have hπ := pi_pos
  unfold dd
  rw [hh_eq (by linarith) h0, hh_eq (by linarith) (by linarith), show 2 * u / 2 = u by ring]
  field_simp

/-- "`d` is nonincreasing." -/
lemma dd_anti {u v : ℝ} (h0 : 0 ≤ u) (h : u ≤ v) (h1 : v ≤ π / 2) : dd v ≤ dd u := by
  have hπ := pi_pos
  rw [dd_eq h0 (h.trans h1), dd_eq (h0.trans h) h1]
  refine div_le_div_of_nonneg_right ?_ hπ.le
  have dF : ∀ x, HasDerivAt (fun u => 2 * K (u / 2) - K u) (kk x - kk (x / 2)) x := fun x => by
    have a := (TwoAverages.hasDerivAt_K (x / 2)).comp x ((hasDerivAt_id x).div_const 2)
    refine ((a.const_mul 2).sub (TwoAverages.hasDerivAt_K x)).congr_deriv ?_
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2)) (fun x _ => (dF x).continuousAt.continuousWithinAt)
    (fun x _ => (dF x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) ⟨h0, h.trans h1⟩ ⟨h0.trans h, h1⟩ h
  rw [interior_Icc] at hx
  rw [(dF x).deriv, sub_nonpos]
  exact TwoAverages.kk_anti (by rw [abs_of_pos hx.1, abs_of_pos (by linarith [hx.1])]; linarith [hx.1]) (by rw [abs_of_pos hx.1]; exact hx.2.le)

/-! ### The first experiment -/

lemma gapSum_append (g : ℝ → ℝ) (r y : ℝ) (ys xs : List ℝ) : ∀ l, gapSum g l (xs ++ y :: ys) r = gapSum g l xs y + gapSum g y ys r := by
  induction xs with
  | nil => intro l; simp [gapSum]
  | cons x xs ih => intro l; simp only [List.cons_append, gapSum, ih]; ring

lemma gapSum_shift (g : ℝ → ℝ) (r s : ℝ) (xs : List ℝ) : ∀ l, gapSum g (s + l) (xs.map (s + ·)) (s + r) = gapSum g l xs r := by
  induction xs with
  | nil => intro l; simp only [List.map_nil, gapSum]; congr 1; ring
  | cons x xs ih => intro l; simp only [List.map_cons, gapSum, ih]; congr 2; ring

/-- **The first experiment**, exactly: the gap sums of the two quarters. -/
theorem beat_eq {a b c : E} (h : Frame a b c) {xs ys : List ℝ} (hx : Marks xs) (hy : Marks ys) :
    dir.real (BeatA a b c (Ang xs.toFinset ys.toFinset)) =
      (gapSum gapF 0 xs (π / 2) - 1 / 3) + (gapSum gapF 0 ys (π / 2) - 1 / 3) := by
  have hπ := pi_pos
  have e : BeatA a b c (Ang xs.toFinset ys.toFinset) = {p | p ∈ Wins a b c {0, π / 2} ∧
      ∃ t ∈ Ang xs.toFinset ys.toFinset, ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c t⟫_ℝ ^ 2} := by
    ext p; simp [BeatA, Wins, at', and_assoc]
  let L := xs ++ π / 2 :: ys.map (π / 2 + ·)
  have pw : (0 :: L).Pairwise (· < ·) := by
    simp only [L, List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons, List.mem_map, List.pairwise_map]
    refine ⟨?_, hx.1, ⟨?_, hy.1.imp fun h => by linarith⟩, ?_⟩
    · rintro z (hz | rfl | ⟨w, hw, rfl⟩)
      · exact (hx.2 z hz).1
      · linarith
      · linarith [(hy.2 w hw).1]
    · rintro z ⟨w, hw, rfl⟩; linarith [(hy.2 w hw).1]
    · rintro z hz w (rfl | ⟨w, hw, rfl⟩)
      · exact (hx.2 z hz).2
      · linarith [(hy.2 w hw).1, (hx.2 z hz).2]
  have lt : ∀ x ∈ L, x < 0 + π := by
    simp only [L, List.mem_append, List.mem_cons, List.mem_map]
    rintro z (hz | rfl | ⟨w, hw, rfl⟩)
    · linarith [(hx.2 z hz).2]
    · linarith
    · linarith [(hy.2 w hw).2]
  have u : (0 :: L).toFinset = Ang xs.toFinset ys.toFinset ∪ {0, π / 2} := by
    ext z
    simp only [L, List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_map, Finset.mem_union, mem_Ang, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (hz | hz | hz | ⟨w, hw, e⟩)
      · exact Or.inr (Or.inl hz)
      · exact Or.inl (Or.inl hz)
      · exact Or.inr (Or.inr hz)
      · exact Or.inl (Or.inr ⟨w, hw, e.symm⟩)
    · rintro ((hz | ⟨w, hw, e⟩) | hz | hz)
      · exact Or.inr (Or.inl hz)
      · exact Or.inr (Or.inr (Or.inr ⟨w, hw, e.symm⟩))
      · exact Or.inl hz
      · exact Or.inr (Or.inr (Or.inl hz))
  have g1 := gap_list h pw lt
  have g2 := gap_list h (l := 0) (xs := [π / 2]) (by simp; linarith) (by simp; linarith)
  have e2 : ([0, π / 2] : List ℝ).toFinset = {0, π / 2} := by simp
  rw [e, win_lose h, ← u, g1, ← e2, g2]
  simp only [L, gapSum_append]
  have s := gapSum_shift gapF (π / 2) (π / 2) ys 0
  rw [add_zero, add_halves] at s
  rw [zero_add, s]
  simp only [gapSum]
  rw [sub_zero, show π - π / 2 = π / 2 by ring, gapF_half]; ring

/-! ### The second experiment -/

section
variable {Θ : Finset ℝ} (ne : Θ.Nonempty)

/-- At the mate at 0: a mark at `u`, a mark at `-v`, or both. -/
lemma at_zero : (∀ u ∈ Θ, 0 ≤ u → u ≤ π / 2 → 2 * K (u / 2) ≤ ∫ s in (-(π / 4))..(π / 4), LL Θ ne s) ∧
    (∀ v, π - v ∈ Θ → 0 ≤ v → v ≤ π / 2 → 2 * K (v / 2) ≤ ∫ s in (-(π / 4))..(π / 4), LL Θ ne s) := by
  have c := TwoAverages.continuous_LL Θ ne
  constructor
  · intro u hu u0 u1
    refine TwoAverages.mate_one c (TwoAverages.LL_nonneg Θ ne) u0 u1 fun s _ _ => ?_
    have := (TwoAverages.LL_ge ne hu s).1
    rwa [← TwoAverages.kk_neg (u - s), neg_sub] at this
  · intro v hv v0 v1
    have r := intervalIntegral.integral_comp_neg (a := -(π / 4)) (b := π / 4) (fun s => LL Θ ne s)
    rw [neg_neg] at r
    rw [← r]
    refine TwoAverages.mate_one (L := fun s => LL Θ ne (-s)) (c.comp continuous_neg) (fun s => TwoAverages.LL_nonneg Θ ne _) v0 v1
      fun s _ _ => ?_
    have := (TwoAverages.LL_ge ne hv (-s)).1
    rwa [show π - v - -s = (s - v) + π by ring, TwoAverages.kk_per, TwoAverages.kk_neg] at this

/-- At the mate at `π/2`. -/
lemma at_quarter : (∀ u, π / 2 - u ∈ Θ → 0 ≤ u → u ≤ π / 2 → 2 * K (u / 2) ≤ ∫ s in (-(π / 4))..(π / 4), LL Θ ne (s + π / 2)) ∧
    (∀ v, π / 2 + v ∈ Θ → 0 ≤ v → v ≤ π / 2 → 2 * K (v / 2) ≤ ∫ s in (-(π / 4))..(π / 4), LL Θ ne (s + π / 2)) := by
  have c := TwoAverages.continuous_LL Θ ne
  have c' : Continuous fun s => LL Θ ne (s + π / 2) := c.comp (by fun_prop)
  constructor
  · intro u hu u0 u1
    have r := intervalIntegral.integral_comp_neg (a := -(π / 4)) (b := π / 4) (fun s => LL Θ ne (s + π / 2))
    rw [neg_neg] at r
    rw [← r]
    refine TwoAverages.mate_one (L := fun s => LL Θ ne (-s + π / 2)) (c'.comp continuous_neg) (fun s => TwoAverages.LL_nonneg Θ ne _) u0 u1
      fun s _ _ => ?_
    have := (TwoAverages.LL_ge ne hu (-s)).2
    rwa [show π / 2 - u - (-s + π / 2) = s - u by ring, TwoAverages.kk_neg] at this
  · intro v hv v0 v1
    refine TwoAverages.mate_one c' (fun s => TwoAverages.LL_nonneg Θ ne _) v0 v1 fun s _ _ => ?_
    have := (TwoAverages.LL_ge ne hv s).2
    rwa [show π / 2 + v - (s + π / 2) = -(s - v) by ring, TwoAverages.kk_neg] at this
end

/-- The candidate term of a quarter. -/
noncomputable def ends (xs : List ℝ) : ℝ := if xs = [] then 0 else dd (xs.headD 0) + dd (π / 2 - xs.getLastD 0)

lemma last_mem (xs : List ℝ) : ∀ x, xs.getLastD x ∈ x :: xs := by
  induction xs with
  | nil => intro x; simp
  | cons y ys ih => intro x; rw [List.getLastD_cons]; exact List.mem_cons_of_mem _ (ih y)

lemma head_last {xs : List ℝ} (h : xs ≠ []) : xs.headD 0 ∈ xs ∧ xs.getLastD 0 ∈ xs := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs => exact ⟨by simp, by rw [List.getLastD_cons]; exact last_mem xs x⟩

/-- **The second experiment**: at each occupied quarter the two boundary terms. -/
theorem both_ge {a b c : E} (h : Frame a b c) {xs ys : List ℝ} (hx : Marks xs) (hy : Marks ys) :
    ends xs + ends ys ≤ dir.real (BothA a b c (Ang xs.toFinset ys.toFinset)) := by
  have hπ := pi_pos
  have mL : ∀ t ∈ xs, t ∈ Ang xs.toFinset ys.toFinset := fun t ht => mem_Ang.2 (Or.inl (List.mem_toFinset.2 ht))
  have mR : ∀ t ∈ ys, π / 2 + t ∈ Ang xs.toFinset ys.toFinset := fun t ht => mem_Ang.2 (Or.inr ⟨t, List.mem_toFinset.2 ht, rfl⟩)
  by_cases ex : xs = [] <;> by_cases ey : ys = []
  · simp [ends, ex, ey]
  · obtain ⟨m1, m2⟩ := head_last ey
    have r1 := hy.2 _ m1; have r2 := hy.2 _ m2
    have ne : (Ang xs.toFinset ys.toFinset).Nonempty := ⟨_, mR _ m1⟩
    unfold ends
    rw [ite_eq_left ex, ite_eq_right ey, zero_add, TwoAverages.both_eq h ne, dd_eq r1.1.le r1.2.le, dd_eq (by linarith) (by linarith), ← add_div]
    refine div_le_div_of_nonneg_right ?_ hπ.le
    rw [TwoAverages.LL_split]
    have a1 := (at_zero ne).2 (π / 2 - ys.getLastD 0) (by have := mR _ m2; rwa [show π - (π / 2 - ys.getLastD 0) = π / 2 + ys.getLastD 0 by ring])
      (by linarith) (by linarith)
    have a2 := (at_quarter ne).2 _ (mR _ m1) r1.1.le r1.2.le
    have k1 := K_nonneg (y := ys.headD 0) r1.2.le
    have k2 := K_nonneg (y := π / 2 - ys.getLastD 0) (by linarith)
    linarith
  · obtain ⟨m1, m2⟩ := head_last ex
    have r1 := hx.2 _ m1; have r2 := hx.2 _ m2
    have ne : (Ang xs.toFinset ys.toFinset).Nonempty := ⟨_, mL _ m1⟩
    unfold ends
    rw [ite_eq_left ey, ite_eq_right ex, add_zero, TwoAverages.both_eq h ne, dd_eq r1.1.le r1.2.le, dd_eq (by linarith) (by linarith), ← add_div]
    refine div_le_div_of_nonneg_right ?_ hπ.le
    rw [TwoAverages.LL_split]
    have a1 := (at_zero ne).1 _ (mL _ m1) r1.1.le r1.2.le
    have a2 := (at_quarter ne).1 (π / 2 - xs.getLastD 0) (by rw [sub_sub_cancel]; exact mL _ m2) (by linarith) (by linarith)
    have k1 := K_nonneg (y := xs.headD 0) r1.2.le
    have k2 := K_nonneg (y := π / 2 - xs.getLastD 0) (by linarith)
    linarith
  · obtain ⟨m1, m2⟩ := head_last ex
    obtain ⟨n1, n2⟩ := head_last ey
    have r1 := hx.2 _ m1; have r2 := hx.2 _ m2
    have q1 := hy.2 _ n1; have q2 := hy.2 _ n2
    have ne : (Ang xs.toFinset ys.toFinset).Nonempty := ⟨_, mL _ m1⟩
    unfold ends
    rw [ite_eq_right ex, ite_eq_right ey, TwoAverages.both_eq h ne, dd_eq r1.1.le r1.2.le, dd_eq (by linarith) (by linarith),
      dd_eq q1.1.le q1.2.le, dd_eq (by linarith) (by linarith), ← add_div, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hπ.le
    have l := TwoAverages.LL_two ne (u := xs.headD 0) (u' := π / 2 - xs.getLastD 0) (v := π / 2 - ys.getLastD 0) (v' := ys.headD 0)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (mL _ m1)
      (by rw [sub_sub_cancel]; exact mL _ m2) (mR _ n1)
      (by have := mR _ n2; rwa [show π - (π / 2 - ys.getLastD 0) = π / 2 + ys.getLastD 0 by ring])
    have k1 := K_mid (x := xs.headD 0) (y := π / 2 - ys.getLastD 0) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have k2 := K_mid (x := ys.headD 0) (y := π / 2 - xs.getLastD 0) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    linarith

/-- (3) as gaps, ends and prices; also for no marks. -/
lemma QQ_eq (κ : ℝ) (e : ℝ → ℝ) (xs : List ℝ) : QQ κ e xs = 10 ^ 6 * (gapSum gapF 0 xs (π / 2) - 1 / 3) +
    κ * (xs.length * h0 - ends xs) + (xs.map e).sum := by
  unfold QQ ends
  split_ifs with h
  · subst h
    simp only [gapSum]
    rw [sub_zero, gapF_half]; simp
  · ring

/-- **Restriction to quarters.** -/
theorem quarterBound : QuarterBound := by
  intro κ k0 e a b c h xs ys hx hy
  rw [beat_eq h hx hy, QQ_eq, QQ_eq]
  have := mul_le_mul_of_nonneg_left (both_ge h hx hy) k0
  push_cast
  linarith

end ThirtySixContacts
