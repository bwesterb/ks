import ThreeStars.Main

/-!
# The symmetries of section 5: the positions checked by the program suffice

`CheckedBound m cap → CentreBound m cap`: turning by a multiple of 90 degrees, permuting the three bases or the extra neighbours,
turning and reflecting the frame.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeStars

open TurnsHarmonic (F2 js jc Pairing)
open MarkedComparisons (pen rew pn gg)
open WeightedWinners (WLoss)
open Mates (at' inner_at)
open Polygon (Frame)
open Real (pi)

variable {m : ℕ} {cap : ℝ}

/-- The bound at the position `φ`, `θ`, for all frames. -/
def At (m : ℕ) (cap : ℝ) (φ : Fin 3 → ℝ) (θ : Fin m → ℝ) : Prop :=
  ∀ a b c : E, Frame a b c → ∃ M, Pairing M ∧ centreCost a b c φ θ M ≤ cap

/-! ### The functions -/

/-- `t` and `s` differ by a multiple of `p`. -/
def Cong (p t s : ℝ) : Prop := ∃ n : ℤ, t = s + n * p

theorem cos4 {t s : ℝ} (h : Cong (pi / 2) t s ∨ Cong (pi / 2) t (-s)) : Real.cos (4 * t) = Real.cos (4 * s) := by
  rcases h with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [show 4 * (s + n * (pi / 2)) = 4 * s + n * (2 * pi) by ring, Real.cos_add_int_mul_two_pi]
  · rw [show 4 * (-s + n * (pi / 2)) = -(4 * s) + n * (2 * pi) by ring, Real.cos_add_int_mul_two_pi, Real.cos_neg]

theorem F2_eq (t : ℝ) : F2 t = (1 + Real.cos (4 * t)) / 2 := by
  rw [F2, Real.cos_sq, show 2 * (2 * t) = 4 * t by ring]; ring

theorem F2_cong {t s : ℝ} (h : Cong (pi / 2) t s ∨ Cong (pi / 2) t (-s)) : F2 t = F2 s := by rw [F2_eq, F2_eq, cos4 h]

theorem F2_neg (t : ℝ) : F2 (-t) = F2 t := F2_cong (Or.inr ⟨0, by simp⟩)

theorem pen_cong {t s : ℝ} (h : Cong (pi / 2) t s ∨ Cong (pi / 2) t (-s)) : pen t = pen s := by
  have h1 := F2_cong h
  unfold F2 at h1
  unfold pen
  rw [(sq_eq_sq_iff_abs_eq_abs _ _).1 h1]

theorem abs_cos_cong {t s : ℝ} (h : Cong pi t s ∨ Cong pi t (-s)) : |Real.cos t| = |Real.cos s| := by
  have key : ∀ (s : ℝ) (n : ℤ), |Real.cos (s + n * pi)| = |Real.cos s| := fun s n => by
    rw [Real.cos_add_int_mul_pi, abs_mul, abs_zpow]; simp
  rcases h with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact key s n
  · rw [key, Real.cos_neg]

theorem rew_cong {t t' s s' : ℝ} (h : Cong pi (t - t') (s - s') ∨ Cong pi (t - t') (-(s - s'))) : rew t t' = rew s s' := by
  unfold rew; rw [abs_cos_cong h]

/-! ### The event -/

theorem sq_at_cong (b c p : E) {t s : ℝ} (h : Cong pi t s) : ⟪p, at' b c t⟫_ℝ ^ 2 = ⟪p, at' b c s⟫_ℝ ^ 2 := by
  obtain ⟨n, rfl⟩ := h
  have : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← zpow_natCast, zpow_comm]; simp
  rw [inner_at, inner_at, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  linear_combination (Real.cos s * ⟪p, b⟫_ℝ + Real.sin s * ⟪p, c⟫_ℝ) ^ 2 * this

/-- The two mates at the azimuths `t`, `t + 90°`, as a set. -/
theorem mates_cong (b c p a : E) {t s : ℝ} (h : Cong (pi / 2) t s) :
    (⟪p, at' b c t⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, at' b c (t + pi / 2)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ↔
      (⟪p, at' b c s⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, at' b c (s + pi / 2)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) := by
  obtain ⟨n, rfl⟩ := h
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [sq_at_cong b c p (t := s + ((2 * k : ℤ) : ℝ) * (pi / 2)) (s := s) ⟨k, by push_cast; ring⟩,
      sq_at_cong b c p (t := s + ((2 * k : ℤ) : ℝ) * (pi / 2) + pi / 2) (s := s + pi / 2) ⟨k, by push_cast; ring⟩]
  · rw [sq_at_cong b c p (t := s + ((2 * k + 1 : ℤ) : ℝ) * (pi / 2)) (s := s + pi / 2) ⟨k, by push_cast; ring⟩,
      sq_at_cong b c p (t := s + ((2 * k + 1 : ℤ) : ℝ) * (pi / 2) + pi / 2) (s := s) ⟨k + 1, by push_cast; ring⟩, and_comm]

/-- The event does not change if every mate turns by a multiple of 90, every blocker by one of 180 degrees, and the indices are
permuted. -/
theorem wloss_cong {a b c : E} {φ φ' : Fin 3 → ℝ} {θ θ' : Fin m → ℝ} (σ : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin m))
    (h1 : ∀ i, Cong (pi / 2) (φ' i) (φ (σ i))) (h2 : ∀ i, Cong pi (θ' i) (θ (τ i))) (r : ℝ) :
    WLoss a b c φ' θ' (fun _ => r) = WLoss a b c φ θ fun _ => r := by
  ext p
  refine and_congr ?_ ?_
  · exact (exists_congr fun i => mates_cong b c p a (h1 i)).trans (σ.surjective.exists (p := fun i =>
      ⟪p, at' b c (φ i)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, at' b c (φ i + pi / 2)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2)).symm
  · exact (exists_congr fun i => by rw [sq_at_cong b c p (h2 i)]).trans
      (τ.surjective.exists (p := fun k => ⟪p, a⟫_ℝ ^ 2 < r ^ 2 * ⟪p, at' b c (θ k)⟫_ℝ ^ 2)).symm

theorem at_turn (b c : E) (t s : ℝ) : at' (at' b c t) (at' b c (t + pi / 2)) s = at' b c (s + t) := by
  unfold at'
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add, Real.sin_add]
  module

theorem at_neg (b c : E) (s : ℝ) : at' b (-c) s = at' b c (-s) := by
  unfold at'; rw [Real.cos_neg, Real.sin_neg]; module

theorem wloss_turn (a b c : E) (φ : Fin 3 → ℝ) (θ : Fin m → ℝ) (r : Fin m → ℝ) (t : ℝ) :
    WLoss a (at' b c t) (at' b c (t + pi / 2)) φ θ r = WLoss a b c (fun i => φ i + t) (fun i => θ i + t) r := by
  ext p
  simp only [WLoss, at_turn, Set.mem_ofPred_eq, add_right_comm]

theorem frame_neg {a b c : E} (h : Frame a b c) : Frame a b (-c) :=
  ⟨h.na, h.nb, by rw [norm_neg]; exact h.nc, h.ab, by rw [inner_neg_right, h.ac, neg_zero], by rw [inner_neg_right, h.bc, neg_zero]⟩

theorem wloss_neg (a b c : E) (φ : Fin 3 → ℝ) (θ : Fin m → ℝ) (r : ℝ) :
    WLoss a b (-c) φ θ (fun _ => r) = WLoss a b c (fun i => -φ i) (fun i => -θ i) fun _ => r := by
  ext p
  simp only [WLoss, at_neg, Set.mem_ofPred_eq]
  refine and_congr (exists_congr fun i => and_congr Iff.rfl ?_) Iff.rfl
  rw [show -(φ i + pi / 2) = -φ i + pi / 2 + ((-1 : ℤ) : ℝ) * pi by push_cast; ring,
    sq_at_cong b c p (s := -φ i + pi / 2) ⟨-1, rfl⟩]

/-! ### The moves -/

/-- The sum over the three pairs of bases, for any order. -/
theorem three_pairs (f : ℝ → ℝ) (hf : ∀ t, f (-t) = f t) (φ : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    f (φ (σ 1) - φ (σ 0)) + f (φ (σ 2) - φ (σ 0)) + f (φ (σ 2) - φ (σ 1)) =
      f (φ 1 - φ 0) + f (φ 2 - φ 0) + f (φ 2 - φ 1) := by
  have h1 : ∀ g : Fin 3 → Fin 3 → ℝ, (∀ i j, g i j = g j i) → ∀ σ : Equiv.Perm (Fin 3),
      g (σ 1) (σ 0) + g (σ 2) (σ 0) + g (σ 2) (σ 1) = g 1 0 + g 2 0 + g 2 1 := by
    intro g hg σ
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    have e1 := hg 0 1; have e2 := hg 0 2; have e3 := hg 1 2
    generalize σ 0 = i at *
    generalize σ 1 = j at *
    generalize σ 2 = k at *
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first
      | exact absurd rfl h01
      | exact absurd rfl h02
      | exact absurd rfl h12
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at * <;> linarith)
  exact h1 (fun i j => f (φ i - φ j)) (fun i j => by rw [← hf, neg_sub]) σ

theorem min_three (f : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    min (f (σ 0)) (min (f (σ 1)) (f (σ 2))) = min (f 0) (min (f 1) (f 2)) := by
  have h : ∀ g : Fin 3 → ℝ, ∀ i, min (g 0) (min (g 1) (g 2)) ≤ g i := by
    intro g i; fin_cases i
    exacts [min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)]
  apply le_antisymm
  · refine le_min ?_ (le_min ?_ ?_)
    · have := h (fun i => f (σ i)) (σ.symm 0); simpa using this
    · have := h (fun i => f (σ i)) (σ.symm 1); simpa using this
    · have := h (fun i => f (σ i)) (σ.symm 2); simpa using this
  · exact le_min (h f _) (le_min (h f _) (h f _))

theorem sum_three (f : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) : f (σ 0) + f (σ 1) + f (σ 2) = f 0 + f 1 + f 2 := by
  have := Equiv.sum_comp σ f
  rwa [Fin.sum_univ_three, Fin.sum_univ_three] at this

theorem cong_sub {t t' s s' : ℝ} (h : Cong (pi / 2) t s) (h' : Cong (pi / 2) t' s') : Cong (pi / 2) (t - t') (s - s') := by
  obtain ⟨n, rfl⟩ := h; obtain ⟨n', rfl⟩ := h'
  exact ⟨n - n', by push_cast; ring⟩

theorem cong_pi {t s : ℝ} (h : Cong pi t s) : Cong (pi / 2) t s := by
  obtain ⟨n, rfl⟩ := h; exact ⟨2 * n, by push_cast; ring⟩

theorem pairing_map {M : Finset (Fin m × Fin m)} (hM : Pairing M) (τ : Equiv.Perm (Fin m)) :
    Pairing (M.map (τ.prodCongr τ).toEmbedding) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · obtain ⟨p', h, rfl⟩ := Finset.mem_map.1 hp
    exact τ.injective.ne (hM.1 p' h)
  · obtain ⟨p', h, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨q', h', rfl⟩ := Finset.mem_map.1 hq
    obtain ⟨h1, h2, h3, h4⟩ := hM.2 p' h q' h' fun e => hpq (by rw [e])
    exact ⟨τ.injective.ne h1, τ.injective.ne h2, τ.injective.ne h3, τ.injective.ne h4⟩

/-- **Permutations, and turns by multiples of 90 (bases) and 180 degrees (blockers).** -/
theorem At.move {φ φ' : Fin 3 → ℝ} {θ θ' : Fin m → ℝ} (σ : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin m))
    (h1 : ∀ i, Cong (pi / 2) (φ' i) (φ (σ i))) (h2 : ∀ i, Cong pi (θ' i) (θ (τ i))) (h : At m cap φ' θ') : At m cap φ θ := by
  intro a b c hF
  obtain ⟨M, hM, hle⟩ := h a b c hF
  refine ⟨_, pairing_map hM τ, le_trans (le_of_eq ?_) hle⟩
  unfold centreCost
  rw [wloss_cong σ τ h1 h2]
  have s1 := three_pairs (fun t => js (F2 t)) (fun t => by simp only [F2_neg]) φ σ
  have e1 : ∀ i j, F2 (φ' i - φ' j) = F2 (φ (σ i) - φ (σ j)) := fun i j => F2_cong (Or.inl (cong_sub (h1 i) (h1 j)))
  have e2 : ∀ i j, F2 (θ' i - φ' j) = F2 (θ (τ i) - φ (σ j)) := fun i j => F2_cong (Or.inl (cong_sub (cong_pi (h2 i)) (h1 j)))
  have e3 : ∀ i j, pen (θ' i - φ' j) = pen (θ (τ i) - φ (σ j)) := fun i j => pen_cong (Or.inl (cong_sub (cong_pi (h2 i)) (h1 j)))
  simp only [e1, e2, e3, s1]
  congr 1
  · congr 1
    rw [← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [min_three (fun j => pen (θ (τ i) - φ j)) σ, sum_three (fun j => jc (F2 (θ (τ i) - φ j))) σ]
  · congr 1
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun p _ => (rew_cong (Or.inl ?_)).symm
    obtain ⟨n, hn⟩ := h2 p.1; obtain ⟨n', hn'⟩ := h2 p.2
    exact ⟨n - n', by rw [hn, hn']; push_cast; simp; ring⟩

/-- **Turning the frame.** -/
theorem At.turn {φ : Fin 3 → ℝ} {θ : Fin m → ℝ} (t : ℝ) (h : At m cap (fun i => φ i - t) fun i => θ i - t) : At m cap φ θ := by
  intro a b c hF
  obtain ⟨M, hM, hle⟩ := h a _ _ (hF.turn t)
  refine ⟨M, hM, le_trans (le_of_eq ?_) hle⟩
  unfold centreCost
  rw [wloss_turn]
  simp only [sub_add_cancel, sub_sub_sub_cancel_right, rew]

/-- **Reflecting the frame.** -/
theorem At.reflect {φ : Fin 3 → ℝ} {θ : Fin m → ℝ} (h : At m cap (fun i => -φ i) fun i => -θ i) : At m cap φ θ := by
  intro a b c hF
  obtain ⟨M, hM, hle⟩ := h a _ _ (frame_neg hF)
  refine ⟨M, hM, le_trans (le_of_eq ?_) hle⟩
  unfold centreCost
  rw [wloss_neg]
  have n1 : ∀ s t : ℝ, -s - -t = -(s - t) := fun s t => by ring
  have n3 : ∀ t : ℝ, pen (-t) = pen t := fun t => pen_cong (Or.inr ⟨0, by simp⟩)
  have n4 : ∀ s t : ℝ, rew (-s) (-t) = rew s t := fun s t => rew_cong (Or.inr ⟨0, by push_cast; ring⟩)
  simp only [neg_neg, n1, F2_neg, n3, n4]

/-! ### The reduction -/

/-- The three gaps between the bases. -/
def Gaps (m : ℕ) (cap g h : ℝ) : Prop := ∀ θ : Fin m → ℝ, At m cap ![0, g, g + h] θ

theorem Gaps.next {g h k : ℝ} (e : g + h + k = pi / 2) (H : Gaps m cap h k) : Gaps m cap g h := by
  intro θ
  refine At.turn g ((H fun i => θ i - g).move (finRotate 3) (Equiv.refl _) (fun i => ?_) fun i => ⟨0, by simp⟩)
  fin_cases i
  · exact ⟨0, by simp [finRotate_succ_apply]⟩
  · exact ⟨0, by simp [finRotate_succ_apply]⟩
  · refine ⟨1, ?_⟩
    simp [finRotate_succ_apply]
    linarith

theorem Gaps.swap {g h : ℝ} (H : Gaps m cap h g) : Gaps m cap g h := by
  intro θ
  refine At.turn (g + h) (At.reflect ((H _).move (Equiv.swap 0 2) (Equiv.refl _) (fun i => ⟨0, ?_⟩) fun i => ⟨0, by simp; rfl⟩))
  fin_cases i <;> simp [Equiv.swap_apply_def] <;> ring

/-- Sorted gaps suffice. -/
theorem gaps_all (H : ∀ g h, 0 ≤ g → g ≤ h → h ≤ pi / 2 - (g + h) → Gaps m cap g h) {g h k : ℝ} (e : g + h + k = pi / 2)
    (g0 : 0 ≤ g) (h0 : 0 ≤ h) (k0 : 0 ≤ k) : Gaps m cap g h := by
  rcases le_total g h with a | a <;> rcases le_total h k with b | b <;> rcases le_total g k with c | c
  · exact H g h g0 a (by linarith)
  · exact H g h g0 a (by linarith)
  · -- g ≤ k ≤ h
    exact Gaps.next e (Gaps.next (k := g) (by linarith) (Gaps.swap (H g k g0 c (by linarith))))
  · -- k ≤ g ≤ h
    exact Gaps.next e (Gaps.next (k := g) (by linarith) (H k g k0 c (by linarith)))
  · -- h ≤ g ≤ k
    exact Gaps.swap (H h g h0 a (by linarith))
  · -- h ≤ k ≤ g
    exact Gaps.next e (H h k h0 b (by linarith))
  · -- k ≤ h ≤ g
    exact Gaps.next e (Gaps.swap (H k h k0 b (by linarith)))
  · exact Gaps.next e (Gaps.swap (H k h k0 b (by linarith)))

theorem exists_rep {p : ℝ} (hp : 0 < p) (t : ℝ) : ∃ s, Cong p s t ∧ 0 ≤ s ∧ s < p := by
  refine ⟨toIcoMod hp 0 t, ⟨-toIcoDiv hp 0 t, ?_⟩, ?_, ?_⟩
  · have := toIcoMod_add_toIcoDiv_zsmul hp 0 t
    rw [zsmul_eq_mul] at this; push_cast; linarith
  · exact (toIcoMod_mem_Ico hp 0 t).1
  · have := (toIcoMod_mem_Ico hp 0 t).2; linarith

/-- Any three bases: gaps. -/
theorem at_of_gaps (H : ∀ g h k, g + h + k = pi / 2 → 0 ≤ g → 0 ≤ h → 0 ≤ k → Gaps m cap g h) (φ : Fin 3 → ℝ) (θ : Fin m → ℝ) :
    At m cap φ θ := by
  choose s s1 s2 s3 using fun i => exists_rep (show 0 < pi / 2 by positivity) (φ i)
  let σ := Tuple.sort s
  have mono : Monotone (s ∘ σ) := Tuple.monotone_sort s
  have h01 : s (σ 0) ≤ s (σ 1) := mono (by decide)
  have h12 : s (σ 1) ≤ s (σ 2) := mono (by decide)
  have h2 := s3 (σ 2)
  have h0 := s2 (σ 0)
  refine At.move (φ' := s ∘ σ) (θ' := θ) σ (Equiv.refl _) (fun i => s1 (σ i)) (fun i => ⟨0, by simp⟩) ?_
  refine At.turn (s (σ 0)) ?_
  have := H (s (σ 1) - s (σ 0)) (s (σ 2) - s (σ 1)) (pi / 2 - (s (σ 2) - s (σ 0))) (by ring) (by linarith) (by linarith)
    (by linarith) fun i => θ i - s (σ 0)
  convert this using 1
  funext i; fin_cases i <;> simp

/-- The extra neighbours in the order of the program. -/
theorem order_nbrs {α β : ℝ} (H : ∀ θ : Fin m → ℝ, Monotone θ → (∀ i, 0 ≤ θ i ∧ θ i ≤ pi) →
    (∀ i : Fin m, (i : ℕ) = 0 → θ i ≤ pi / 2) → At m cap ![0, α, β] θ) (θ : Fin m → ℝ) : At m cap ![0, α, β] θ := by
  choose s s1 s2 s3 using fun i => exists_rep Real.pi_pos (θ i)
  let τ := Tuple.sort s
  have mono : Monotone (s ∘ τ) := Tuple.monotone_sort s
  refine At.move (φ' := ![0, α, β]) (θ' := s ∘ τ) (Equiv.refl _) τ (fun i => ⟨0, by simp⟩) (fun i => s1 (τ i)) ?_
  by_cases h : ∀ i : Fin m, (i : ℕ) = 0 → (s ∘ τ) i ≤ pi / 2
  · exact H _ mono (fun i => ⟨s2 _, (s3 _).le⟩) h
  push Not at h
  obtain ⟨z, hz, hlt⟩ := h
  have all : ∀ i, pi / 2 < (s ∘ τ) i := fun i => hlt.trans_le (mono (Fin.le_def.2 (by omega)))
  refine At.turn (pi / 2) (At.move (φ' := ![0, α, β]) (θ' := fun i => (s ∘ τ) i - pi / 2) (Equiv.refl _) (Equiv.refl _)
    (fun i => ⟨1, by simp⟩) (fun i => ⟨0, by simp⟩) (H _ (fun i j hij => by have := mono hij; linarith)
      (fun i => ?_) fun i _ => ?_))
  · have := all i; have := s3 (τ i); simp only [Function.comp] at *; constructor <;> linarith
  · have := s3 (τ i); simp only [Function.comp] at *; linarith

/-- **The positions of the program suffice.** -/
theorem CheckedBound.all (H : CheckedBound m cap) : CentreBound m cap := by
  have key : ∀ φ θ, At m cap φ θ := at_of_gaps fun g h k e g0 h0 k0 => gaps_all (fun g h g0 gh hk θ =>
    order_nbrs (fun θ t1 t2 t3 a b c hF => H a b c hF g (g + h) θ g0 (by linarith) (by linarith) t1 t2 t3) θ) e g0 h0 k0
  exact fun a b c hF φ θ => key φ θ a b c hF

/-- **The theorem of 056q.**  Hypotheses: 047c, the searches of 056e and 056n, and the two rows of `threefold.cpp`. -/
theorem atMostTwo (H : SevenApart30.FourteenInterior) (S₇ : SevenApart30.SevenSearch) (S : TwoThreefold.HighSearch)
    (T : CentreTable) : AtMostTwo := atMostTwo_all H S₇ S T.two.all T.three.all

end ThreeStars
