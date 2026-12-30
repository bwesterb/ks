import TenRequired.Gap

/-! # From the marks in a circle to the share of the lost directions -/

namespace TenRequired

open Real WeightedWinners MeasureTheory Set

/-! ### `wave 1` as a function of the cosine -/

lemma wave_mono {s t : ℝ} (h : cos s ≤ cos t) : wave 1 s ≤ wave 1 t := by
  have e : ∀ s, wave 1 s = sin (arctan (cos s)) := by
    intro s; unfold wave; rw [sin_arctan, one_mul]
  rw [e, e]
  exact strictMonoOn_sin.monotoneOn ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩
    ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩ (arctan_strictMono.monotone h)

lemma abs_wave_le {s t : ℝ} (h : |cos s| ≤ cos t) : |wave 1 s| ≤ wave 1 t := by
  have h' := abs_le.1 h
  have n : wave 1 (π - s) = -wave 1 s := by unfold wave; rw [cos_pi_sub]; ring_nf
  rw [abs_le]
  refine ⟨?_, wave_mono h'.2⟩
  have := wave_mono (s := π - s) (t := t) (by rw [cos_pi_sub]; linarith)
  rw [n] at this; linarith

lemma wave_neg (s : ℝ) : wave 1 (-s) = wave 1 s := by unfold wave; rw [cos_neg]

/-! ### Neighbouring marks -/

/-- The pairs of neighbours in a finite set of numbers. -/
noncomputable def cons (s : Finset ℝ) : Finset (ℝ × ℝ) :=
  {q ∈ s ×ˢ s | q.1 < q.2 ∧ ∀ c ∈ s, ¬(q.1 < c ∧ c < q.2)}

/-- The penalty of two marks at the distance `b - a`. -/
noncomputable def pen (q : ℝ × ℝ) : ℝ := bump (cos (q.2 - q.1) ^ 2)

lemma mem_cons {s : Finset ℝ} {q : ℝ × ℝ} :
    q ∈ cons s ↔ (q.1 ∈ s ∧ q.2 ∈ s) ∧ q.1 < q.2 ∧ ∀ c ∈ s, ¬(q.1 < c ∧ c < q.2) := by
  simp [cons]

lemma cons_step {s : Finset ℝ} {a m : ℝ} (ha : ∀ x ∈ s, x < a) (hm : a < m) :
    ∑ q ∈ cons (insert a s), pen q + pen (a, m) ≤ ∑ q ∈ cons (insert m (insert a s)), pen q := by
  have n : (a, m) ∉ cons (insert a s) := by
    intro h
    have := (mem_cons.1 h).1.2
    simp only [Finset.mem_insert] at this
    rcases this with h | h
    · exact hm.ne' h
    · exact absurd (ha m h) (by linarith)
  rw [add_comm, ← Finset.sum_insert n]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => bump_nonneg _
  intro q hq
  have top : ∀ x ∈ insert a s, x ≤ a := by
    intro x hx; rcases Finset.mem_insert.1 hx with rfl | h
    · exact le_rfl
    · exact (ha x h).le
  rcases Finset.mem_insert.1 hq with rfl | h
  · refine mem_cons.2 ⟨⟨by simp, by simp⟩, hm, ?_⟩
    intro c hc h
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact lt_irrefl _ h.2
    · exact absurd h.1 (not_lt.2 (top c hc))
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_cons.1 h
    refine mem_cons.2 ⟨⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩, h3, ?_⟩
    intro c hc h
    rcases Finset.mem_insert.1 hc with rfl | hc
    · have := top _ h2; linarith [h.2]
    · exact h4 c hc h

/-! ### One gap -/

lemma one_gap {g : ℝ → ℝ} (cg : Continuous g) {a m : ℝ} (ham : a ≤ m) (hπ : m - a ≤ π)
    (H : ∀ u, a ≤ u → u ≤ m → g u ≤ wave 1 (u - a) ∨ g u ≤ wave 1 (m - u)) :
    ∫ u in a..m, g u ≤ π * gapf (m - a) := by
  set d := (a + m) / 2 with hd
  have cw := continuous_wave 1
  have i1 : ∫ u in a..d, g u ≤ ∫ u in a..d, wave 1 (u - a) := by
    refine intervalIntegral.integral_mono_on (by linarith) (cg.intervalIntegrable _ _)
      ((cw.comp (by fun_prop)).intervalIntegrable _ _) fun u hu => ?_
    rcases H u hu.1 (by linarith [hu.2]) with h | h
    · exact h
    · exact h.trans (wave_mono (cos_le_cos_of_nonneg_of_le_pi (by linarith [hu.1]) (by linarith [hu.1]) (by linarith [hu.2])))
  have i2 : ∫ u in d..m, g u ≤ ∫ u in d..m, wave 1 (m - u) := by
    refine intervalIntegral.integral_mono_on (by linarith) (cg.intervalIntegrable _ _)
      ((cw.comp (by fun_prop)).intervalIntegrable _ _) fun u hu => ?_
    rcases H u (by linarith [hu.1]) hu.2 with h | h
    · exact h.trans (wave_mono (cos_le_cos_of_nonneg_of_le_pi (by linarith [hu.2]) (by linarith [hu.2]) (by linarith [hu.1])))
    · exact h
  rw [intervalIntegral.integral_comp_sub_right (fun u => wave 1 u) a] at i1
  rw [intervalIntegral.integral_comp_sub_left (fun u => wave 1 u) m] at i2
  rw [← intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable a d) (cg.intervalIntegrable d m)]
  have e1 : d - a = (m - a) / 2 := by rw [hd]; ring
  have e2 : m - d = (m - a) / 2 := by rw [hd]; ring
  rw [sub_self, e1] at i1
  rw [sub_self, e2] at i2
  unfold gapf
  have := pi_pos
  have e : π * (2 / π * ∫ s in (0:ℝ)..(m - a) / 2, wave 1 s) = 2 * ∫ s in (0:ℝ)..(m - a) / 2, wave 1 s := by field_simp
  rw [e]; linarith

/-! ### A quarter -/

lemma closer {u a m : ℝ} (h1 : u ≤ a) (h2 : a ≤ m) (h3 : m - u ≤ π) : wave 1 (u - m) ≤ wave 1 (u - a) := by
  rw [← wave_neg (u - m), ← wave_neg (u - a)]
  exact wave_mono (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))

lemma closer' {u a c : ℝ} (h1 : c ≤ a) (h2 : a ≤ u) (h3 : u - c ≤ π) : wave 1 (u - c) ≤ wave 1 (u - a) :=
  wave_mono (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))

/-- The centres `insert 0 (insert m s)` with largest mark `a`: the two parts. -/
lemma parts {g : ℝ → ℝ} {s : Finset ℝ} {a m : ℝ} (h0 : 0 ≤ a) (ha : ∀ x ∈ s, x < a) (hs : ∀ x ∈ s, 0 < x) (hm : a < m)
    (h1 : m ≤ π / 2) (H : ∀ u, 0 ≤ u → u ≤ m → ∃ c ∈ insert 0 (insert m (insert a s)), g u ≤ wave 1 (u - c)) :
    (∀ u, 0 ≤ u → u ≤ a → ∃ c ∈ insert 0 (insert a s), g u ≤ wave 1 (u - c)) ∧
      ∀ u, a ≤ u → u ≤ m → g u ≤ wave 1 (u - a) ∨ g u ≤ wave 1 (m - u) := by
  have := pi_pos
  constructor
  · intro u u0 u1
    obtain ⟨c, hc, h⟩ := H u u0 (by linarith)
    by_cases e : c = m
    · subst e; exact ⟨a, by simp, h.trans (closer u1 hm.le (by linarith))⟩
    · refine ⟨c, ?_, h⟩
      simp only [Finset.mem_insert] at hc ⊢; tauto
  · intro u u0 u1
    obtain ⟨c, hc, h⟩ := H u (by linarith) u1
    simp only [Finset.mem_insert] at hc
    rcases hc with rfl | rfl | hc
    · exact Or.inl (h.trans (closer' h0 u0 (by linarith)))
    · right; rwa [← wave_neg, neg_sub] at h
    · left
      have : c ≤ a ∧ 0 ≤ c := by
        rcases hc with rfl | hc
        · exact ⟨le_rfl, h0⟩
        · exact ⟨(ha c hc).le, (hs c hc).le⟩
      exact h.trans (closer' this.1 u0 (by linarith))

/-- Up to a mark `m`. -/
lemma prefix_bound {g : ℝ → ℝ} (cg : Continuous g) (s : Finset ℝ) : ∀ m, (∀ x ∈ s, 0 < x ∧ x < m) → 0 < m → m ≤ π / 2 →
    (∀ u, 0 ≤ u → u ≤ m → ∃ c ∈ insert 0 (insert m s), g u ≤ wave 1 (u - c)) →
    ∫ u in (0:ℝ)..m, g u ≤ π * (Qf m - ∑ a ∈ s, Gf a + ∑ q ∈ cons (insert m s), pen q + (s.card + 1) * eps) := by
  have hπ := pi_pos
  induction s using Finset.induction_on_max with
  | empty =>
    intro m _ m0 m1 H
    have h := one_gap cg m0.le (by linarith) (fun u u0 u1 => by
      obtain ⟨c, hc, h⟩ := H u u0 u1
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inl h
      · right; rwa [← wave_neg, neg_sub] at h)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hπ.le)
    have := step_first m0.le m1
    have : 0 ≤ ∑ q ∈ cons (insert m ∅), pen q := Finset.sum_nonneg fun q _ => bump_nonneg _
    simp only [Finset.sum_empty, Finset.card_empty, sub_zero, Nat.cast_zero]
    linarith
  | insert a s ha ih =>
    intro m hs m0 m1 H
    have a0 := (hs a (Finset.mem_insert_self a s)).1
    have a1 := (hs a (Finset.mem_insert_self a s)).2
    have s0 : ∀ x ∈ s, 0 < x := fun x hx => (hs x (Finset.mem_insert_of_mem hx)).1
    obtain ⟨p1, p2⟩ := parts a0.le ha s0 a1 m1 H
    have h1 := ih a (fun x hx => ⟨s0 x hx, ha x hx⟩) a0 (a1.le.trans m1) p1
    have h2 := one_gap cg a1.le (by linarith) p2
    rw [← intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable 0 a) (cg.intervalIntegrable a m)]
    have st := step a0.le a1 m1
    have cs := cons_step ha a1
    have na : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert na, Finset.card_insert_of_notMem na]
    refine (add_le_add h1 h2).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hπ.le
    unfold pen at cs ⊢
    push_cast
    simp only at cs ⊢
    linarith

/-- **A quarter.** -/
theorem quarter {g : ℝ → ℝ} (cg : Continuous g) (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x ∧ x < π / 2)
    (H : ∀ u, 0 ≤ u → u ≤ π / 2 → ∃ c ∈ insert 0 (insert (π / 2) s), g u ≤ wave 1 (u - c)) :
    ∫ u in (0:ℝ)..(π / 2), g u ≤ π * (qv 240 - ∑ a ∈ s, Gf a + ∑ q ∈ cons s, pen q + (s.card + 1) * eps) := by
  have hπ := pi_pos
  have e0 : 0 ≤ eps := by
    unfold eps; have : 0 ≤ acc := by norm_num [acc]
    positivity
  rcases s.eq_empty_or_nonempty with rfl | ne
  · have h := one_gap cg (show 0 ≤ π / 2 by linarith) (by linarith) (fun u u0 u1 => by
      obtain ⟨c, hc, h⟩ := H u u0 u1
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inl h
      · right; rwa [← wave_neg, neg_sub] at h)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hπ.le)
    rw [sub_zero, gapf_half]
    have : 0 ≤ ∑ q ∈ cons ∅, pen q := Finset.sum_nonneg fun q _ => bump_nonneg _
    simp only [Finset.sum_empty, Finset.card_empty, sub_zero, Nat.cast_zero]
    linarith [no_mark]
  · obtain ⟨a, s', ha, rfl⟩ : ∃ a s', (∀ x ∈ s', x < a) ∧ s = insert a s' := by
      refine ⟨s.max' ne, s.erase (s.max' ne), fun x hx => ?_, (Finset.insert_erase (s.max'_mem ne)).symm⟩
      exact lt_of_le_of_ne (s.le_max' x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
    have a0 := (hs a (Finset.mem_insert_self a s')).1
    have a1 := (hs a (Finset.mem_insert_self a s')).2
    have s0 : ∀ x ∈ s', 0 < x := fun x hx => (hs x (Finset.mem_insert_of_mem hx)).1
    obtain ⟨p1, p2⟩ := parts a0.le ha s0 a1 le_rfl H
    have h1 := prefix_bound cg s' a (fun x hx => ⟨s0 x hx, ha x hx⟩) a0 a1.le p1
    have h2 := one_gap cg a1.le (by linarith) p2
    rw [← intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable 0 a) (cg.intervalIntegrable a (π / 2))]
    have st := step_last a0.le a1.le
    have na : a ∉ s' := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert na, Finset.card_insert_of_notMem na]
    refine (add_le_add h1 h2).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hπ.le
    push_cast
    linarith

/-! ### The circle -/

lemma far {v δ : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ π / 2) (d0 : 0 ≤ δ) (d1 : δ ≤ π / 2) :
    |cos (v + δ)| ≤ cos v ∨ |cos (v + δ)| ≤ cos (v - π / 2) := by
  have hπ := pi_pos
  rcases le_total (v + δ) (π / 2) with h | h
  · left
    rw [abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h)]
    exact cos_le_cos_of_nonneg_of_le_pi v0 (by linarith) (by linarith)
  · right
    rw [abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le h (by linarith)), ← cos_pi_sub, ← cos_neg (v - π / 2)]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

lemma low_int : π / 3 ≤ ∫ u in (0:ℝ)..(π / 2), low u := by
  have hπ := pi_pos
  have cl := continuous_low
  have cw := continuous_wave 1
  rw [← intervalIntegral.integral_add_adjacent_intervals (cl.intervalIntegrable 0 (π / 4)) (cl.intervalIntegrable _ (π / 2))]
  have i1 : ∫ u in (0:ℝ)..(π / 4), wave 1 u ≤ ∫ u in (0:ℝ)..(π / 4), low u :=
    intervalIntegral.integral_mono_on (by linarith) (cw.intervalIntegrable _ _) (cl.intervalIntegrable _ _)
      fun u _ => (le_abs_self _).trans (le_max_left _ _)
  have i2 : ∫ u in (π / 4)..(π / 2), wave 1 (π / 2 - u) ≤ ∫ u in (π / 4)..(π / 2), low u := by
    refine intervalIntegral.integral_mono_on (by linarith) ((cw.comp (by fun_prop)).intervalIntegrable _ _)
      (cl.intervalIntegrable _ _) fun u _ => ?_
    refine (le_abs_self _).trans (le_trans (le_of_eq ?_) (le_max_right _ _))
    exact wave_congr 1 (by rw [cos_pi_div_two_sub, cos_add_pi_div_two, abs_neg])
  rw [intervalIntegral.integral_comp_sub_left (fun u => wave 1 u), sub_self, show π / 2 - π / 4 = π / 4 by ring] at i2
  have h := gapf_half
  unfold gapf at h
  rw [show π / 2 / 2 = π / 4 by ring] at h
  have : ∫ s in (0:ℝ)..(π / 4), wave 1 s = π / 6 := by
    field_simp at h; linarith
  linarith

/-- The bound for one quarter with the marks `s`. -/
noncomputable def qcost (s : Finset ℝ) : ℝ :=
  qv 240 - 1 / 3 - ∑ a ∈ s, Gf a + ∑ q ∈ cons s, pen q + (s.card + 1) * eps

/-- **The share lost by a ray `a` in the base `a, b, c`**, with marks at the angles `Θ k` from `b`: `s₀` contains the
angles below `π/2`, `s₁` those above, minus `π/2`. -/
theorem lost {κ : Type} [Fintype κ] {a b c : TriangleRules.E} (h : Polygon.Frame a b c) (Θ : κ → ℝ) (s₀ s₁ : Finset ℝ)
    (h0 : ∀ x ∈ s₀, 0 < x ∧ x < π / 2) (h1 : ∀ x ∈ s₁, 0 < x ∧ x < π / 2)
    (hΘ : ∀ k, Θ k ∈ s₀ ∨ ∃ x ∈ s₁, Θ k = π / 2 + x) :
    PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) Θ fun _ => 1) ≤ qcost s₀ + qcost s₁ := by
  have hπ := pi_pos
  let Θ' : Option κ → ℝ := fun o => o.elim 0 Θ
  let B : ℝ → ℝ := top (fun _ : Option κ => 1) Θ'
  have cB : Continuous B := continuous_top _ _
  have cl := continuous_low
  have sub : WLoss a b c (fun _ : Fin 1 => 0) Θ (fun _ => 1) ⊆ WLoss a b c (fun _ : Fin 1 => 0) Θ' fun _ => 1 :=
    fun p ⟨h1, k, hk⟩ => ⟨h1, some k, hk⟩
  have main := wloss_le h (fun _ : Fin 1 => 0) Θ' (fun _ => 1) cB cl (top_per _ _) low_per'
    (fun u i => by rw [sub_zero])
    (fun u k => Finset.le_sup' (fun k => |wave 1 (u - Θ' k)|) (Finset.mem_univ k))
  have mono := measureReal_mono (μ := PatternRule.dir) sub
  -- the two quarters
  let g : ℝ → ℝ := fun u => max (B u) (low u)
  have cg : Continuous g := cB.max cl
  have r : ∀ k, (Θ' k = 0 ∨ Θ' k ∈ s₀) ∨ ∃ x ∈ s₁, Θ' k = π / 2 + x := by
    intro k; cases k with
    | none => exact Or.inl (Or.inl rfl)
    | some k => exact (hΘ k).imp_left Or.inr
  have q0 : ∫ u in (0:ℝ)..(π / 2), g u ≤ _ := quarter cg s₀ h0 fun u u0 u1 => by
    have cu : 0 ≤ cos u := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) u1
    have cu' : 0 ≤ cos (u - π / 2) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    rcases max_choice (B u) (low u) with e | e
    · simp only [g, e]
      obtain ⟨k, hk⟩ := top_att (fun _ : Option κ => 1) Θ' u
      rcases r k with (h2 | h2) | ⟨x, hx, h2⟩
      · refine ⟨0, by simp, hk.trans (abs_wave_le ?_)⟩
        rw [h2, sub_zero, abs_of_nonneg cu]
      · refine ⟨Θ' k, by simp [h2], hk.trans (abs_wave_le (le_of_eq (abs_of_nonneg ?_)))⟩
        exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(h0 _ h2).2]) (by linarith [(h0 _ h2).1])
      · have e2 : |cos (u - Θ' k)| = |cos (π / 2 - u + x)| := by rw [h2, ← cos_neg]; congr 2; ring
        rcases far (v := π / 2 - u) (δ := x) (by linarith) (by linarith) (h1 x hx).1.le (h1 x hx).2.le with f | f
        · refine ⟨π / 2, by simp, hk.trans (abs_wave_le ?_)⟩
          rw [e2, ← cos_neg (u - π / 2), neg_sub]; exact f
        · refine ⟨0, by simp, hk.trans (abs_wave_le ?_)⟩
          rw [e2, sub_zero]
          rw [show π / 2 - u - π / 2 = -u by ring, cos_neg] at f; exact f
    · simp only [g, e]
      rcases max_choice |wave 1 u| |wave 1 (u + π / 2)| with e' | e'
      · refine ⟨0, by simp, ?_⟩
        unfold low; rw [e']
        exact abs_wave_le (by rw [sub_zero, abs_of_nonneg cu])
      · refine ⟨π / 2, by simp, ?_⟩
        unfold low; rw [e']
        refine abs_wave_le ?_
        rw [cos_add_pi_div_two, abs_neg, ← cos_pi_div_two_sub, ← cos_neg (π / 2 - u), neg_sub, abs_of_nonneg cu']
  have q1 : ∫ v in (0:ℝ)..(π / 2), g (v + π / 2) ≤ _ := quarter (cg.comp (by fun_prop)) s₁ h1 fun v v0 v1 => by
    have cv : 0 ≤ cos v := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) v1
    have cv' : 0 ≤ cos (v - π / 2) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have key : ∀ δ, 0 ≤ δ → δ ≤ π / 2 → |wave 1 (v + π / 2)| ≤ |wave 1 (v + π / 2)| := fun _ _ _ => le_rfl
    rcases max_choice (B (v + π / 2)) (low (v + π / 2)) with e | e
    · simp only [g, Function.comp, e]
      obtain ⟨k, hk⟩ := top_att (fun _ : Option κ => 1) Θ' (v + π / 2)
      have near : 0 ≤ Θ' k → Θ' k ≤ π / 2 → ∃ c ∈ insert 0 (insert (π / 2) s₁), B (v + π / 2) ≤ wave 1 (v - c) := by
        intro t0 t1
        have e2 : v + π / 2 - Θ' k = v + (π / 2 - Θ' k) := by ring
        rcases far v0 v1 (δ := π / 2 - Θ' k) (by linarith) (by linarith) with f | f
        · exact ⟨0, by simp, hk.trans (abs_wave_le (by rw [e2, sub_zero]; exact f))⟩
        · exact ⟨π / 2, by simp, hk.trans (abs_wave_le (by rw [e2]; exact f))⟩
      rcases r k with (h2 | h2) | ⟨x, hx, h2⟩
      · exact near h2.ge (by rw [h2]; linarith)
      · exact near (h0 _ h2).1.le (h0 _ h2).2.le
      · refine ⟨x, by simp [hx], hk.trans (abs_wave_le (le_of_eq ?_))⟩
        rw [h2, show v + π / 2 - (π / 2 + x) = v - x by ring]
        exact abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(h1 x hx).2]) (by linarith [(h1 x hx).1]))
    · simp only [g, Function.comp, e]
      rw [low_per]
      rcases max_choice |wave 1 v| |wave 1 (v + π / 2)| with e' | e'
      · refine ⟨0, by simp, ?_⟩
        unfold low; rw [e']
        exact abs_wave_le (by rw [sub_zero, abs_of_nonneg cv])
      · refine ⟨π / 2, by simp, ?_⟩
        unfold low; rw [e']
        refine abs_wave_le ?_
        rw [cos_add_pi_div_two, abs_neg, ← cos_pi_div_two_sub, ← cos_neg (π / 2 - v), neg_sub, abs_of_nonneg cv']
  have sp : ∫ u in (0:ℝ)..π, max (B u - low u) 0 =
      (∫ u in (0:ℝ)..(π / 2), g u) + (∫ v in (0:ℝ)..(π / 2), g (v + π / 2)) - 2 * ∫ u in (0:ℝ)..(π / 2), low u := by
    have e : ∀ u, max (B u - low u) 0 = g u - low u := fun u => by
      simp only [g]; rw [← max_sub_sub_right, sub_self]
    simp only [e]
    rw [intervalIntegral.integral_sub (cg.intervalIntegrable _ _) (cl.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable 0 (π / 2)) (cg.intervalIntegrable _ π),
      ← intervalIntegral.integral_add_adjacent_intervals (cl.intervalIntegrable 0 (π / 2)) (cl.intervalIntegrable _ π),
      intervalIntegral.integral_comp_add_right (fun u => g u)]
    have : ∫ u in (π / 2)..π, low u = ∫ u in (0:ℝ)..(π / 2), low u := by
      have h := intervalIntegral.integral_comp_add_right (a := 0) (b := π / 2) (fun u => low u) (π / 2)
      simp only [low_per, zero_add, add_halves] at h
      exact h.symm
    rw [this, zero_add, add_halves]; ring
  have li := low_int
  have fin : π * PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) Θ fun _ => 1) ≤ π * (qcost s₀ + qcost s₁) := by
    refine (mul_le_mul_of_nonneg_left mono hπ.le).trans (main.trans ?_)
    rw [sp]
    unfold qcost
    linarith
  exact le_of_mul_le_mul_left fin hπ

end TenRequired
