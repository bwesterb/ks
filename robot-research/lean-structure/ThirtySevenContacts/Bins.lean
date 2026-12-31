import ThirtySevenContacts.Fold

/-! # From the three rectangle bounds to rows at any angles -/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
open Classical TriangleRules

namespace ThirtySevenContacts
open ThirtyFiveContacts hiding InBin
open Polygon (Frame)
open PatternRule (dir)

variable {x y z : E} {ι : Type*}

/-! ### Shares -/

lemma share_nonneg (K : ℝ → ℝ → ℝ → Prop) : 0 ≤ share K := div_nonneg measureReal_nonneg (sq_nonneg _)

lemma share_mono {K K' : ℝ → ℝ → ℝ → Prop} (h : ∀ t ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioo (0:ℝ) (Real.pi / 2), ∀ ψ, K t s ψ → K' t s ψ) :
    share K ≤ share K' :=
  div_le_div_of_nonneg_right (measureReal_mono (μ := volume) (s₁ := solidK K) (s₂ := solidK K')
    (fun w q => ⟨q.1, q.2.1, q.2.2.1, h _ q.1 _ q.2.1 _ q.2.2.2⟩) (solidK_fin K')) (sq_nonneg _)

lemma share_sum (I : Finset ι) {K : ℝ → ℝ → ℝ → Prop} (K' : ι → ℝ → ℝ → ℝ → Prop) (h : ∀ t s ψ, K t s ψ → ∃ i ∈ I, K' i t s ψ) :
    share K ≤ ∑ i ∈ I, share (K' i) := by
  unfold share
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have sub : solidK K ⊆ ⋃ i ∈ I, solidK (K' i) := fun w q => by
    obtain ⟨i, hi, k⟩ := h _ _ _ q.2.2.2
    exact mem_iUnion₂.2 ⟨i, hi, q.1, q.2.1, q.2.2.1, k⟩
  refine (measureReal_mono (μ := volume) sub ?_).trans (measureReal_biUnion_finset_le (μ := volume) I fun i => solidK (K' i))
  exact ((measure_biUnion_lt_top I.finite_toSet fun i _ => (solidK_fin (K' i)).lt_top)).ne

/-! ### The angles count up to sign and up to multiples of `π/2` -/

/-- `a` and `b` differ by a multiple of `π/2`. -/
def Same (a b : ℝ) : Prop := ∃ n : ℤ, a = b + n • (Real.pi / 2)

lemma red_same {a b : ℝ} (h : Same a b) (c : ℝ) : red (a - c) = red (b - c) := by
  obtain ⟨n, rfl⟩ := h
  unfold red
  rw [show b + n • (Real.pi / 2) - c = b - c + n • (Real.pi / 2) by ring, toIcoMod_add_zsmul]

lemma testX_same {a b : ℝ} (h : Same a b) : TestX a = TestX b := by
  funext t s ψ; unfold TestX; rw [red_same h]
lemma testY_same {a b : ℝ} (h : Same a b) : TestY a = TestY b := by
  funext t s ψ; unfold TestY; rw [red_same h]
lemma Same.neg {a b : ℝ} (h : Same a b) : Same (-a) (-b) := by
  obtain ⟨n, rfl⟩ := h; exact ⟨-n, by rw [neg_zsmul]; ring⟩

/-- `a` is on no border of the bins. -/
def Off (M : ℕ) (a : ℝ) : Prop := a ∉ range fun k : ℤ => (k : ℝ) * (Real.pi / (2 * M))

lemma exists_bin {M : ℕ} (hM : 0 < M) {a : ℝ} (h : Off M a) : ∃ k < M, ∃ b, InBin M k b ∧ Same a b := by
  have hπ := Real.pi_pos
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have w : 0 < Real.pi / (2 * M) := by positivity
  set b := toIcoMod (half_pos hπ) 0 a with hb
  have m := toIcoMod_mem_Ico (half_pos hπ) 0 a
  rw [zero_add, ← hb] at m
  have e : a = b + toIcoDiv (half_pos hπ) 0 a • (Real.pi / 2) := (toIcoMod_add_toIcoDiv_zsmul _ _ _).symm
  set n := toIcoDiv (half_pos hπ) 0 a
  set i := ⌊b / (Real.pi / (2 * M))⌋₊ with hi
  have h1 : (i : ℝ) ≤ b / (Real.pi / (2 * M)) := Nat.floor_le (div_nonneg m.1 w.le)
  have h2 : b / (Real.pi / (2 * M)) < i + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ w] at h1
  rw [div_lt_iff₀ w] at h2
  have full : (M : ℝ) * (Real.pi / (2 * M)) = Real.pi / 2 := by field_simp
  refine ⟨i, ?_, b, ⟨lt_of_le_of_ne h1 fun q => h ⟨i + n * M, ?_⟩, h2⟩, n, e⟩
  · by_contra hc
    have : (M:ℝ) ≤ i := by exact_mod_cast not_lt.1 hc
    have := mul_le_mul_of_nonneg_right this w.le
    linarith [m.2]
  · simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [add_mul, q, mul_assoc, full, e, zsmul_eq_mul]

/-- With the sign, the lower half of the bins is enough. -/
lemma exists_half {M : ℕ} (hM : 0 < M) {a : ℝ} (h : Off (2 * M) a) : ∃ k < M, ∃ b, InBin (2 * M) k b ∧ (Same a b ∨ Same a (-b)) := by
  obtain ⟨k, hk, b, hb, hs⟩ := exists_bin (by omega) h
  by_cases q : k < M
  · exact ⟨k, q, b, hb, .inl hs⟩
  · refine ⟨2 * M - 1 - k, by omega, Real.pi / 2 - b, ?_, .inr ?_⟩
    · have M0 : (0:ℝ) < M := by exact_mod_cast hM
      have full : (2 * M : ℝ) * (Real.pi / (2 * (2 * M))) = Real.pi / 2 := by field_simp
      have e : ((2 * M - 1 - k : ℕ) : ℝ) = 2 * M - 1 - k := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      unfold InBin at hb ⊢
      rw [e]; push_cast at hb ⊢
      constructor <;> nlinarith [hb.1, hb.2]
    · obtain ⟨n, hn⟩ := hs
      exact ⟨n + 1, by rw [hn, add_zsmul, one_zsmul]; ring⟩

/-! ### Rows of two -/

lemma share_congr {K K' : ℝ → ℝ → ℝ → Prop} (h : ∀ t s ψ, K t s ψ ↔ K' t s ψ) : share K = share K' := by
  congr 1; funext t s ψ; exact propext (h t s ψ)

lemma probU_pair [DecidableEq ι] (i j : ι) (a : ℝ) (b : ι → ℝ) : probU {i, j} a b = prob2 a (b i) (b j) := by
  have k : ∀ a (b : ι → ℝ), share (KU {i, j} a b) = share (K2 a (b i) (b j)) := fun a b =>
    share_congr fun t s ψ => by unfold KU K2; simp
  unfold probU prob2; simp only [k]

lemma K2_same {a a' b b' c c' : ℝ} (h1 : Same a a') (h2 : Same b b') (h3 : Same c c') : K2 a b c = K2 a' b' c' := by
  funext t s ψ; unfold K2; rw [testX_same h1, testY_same h2, testY_same h3]

lemma prob2_same {a a' b b' c c' : ℝ} (h1 : Same a a') (h2 : Same b b') (h3 : Same c c') : prob2 a b c = prob2 a' b' c' := by
  unfold prob2
  rw [K2_same h1 h2 h3, K2_same h1.neg h2 h3, K2_same h1 h2.neg h3.neg, K2_same h1.neg h2.neg h3.neg]

lemma prob2_neg_left (a b c : ℝ) : prob2 (-a) b c = prob2 a b c := by unfold prob2; rw [neg_neg]; ring
lemma prob2_neg_right (a b c : ℝ) : prob2 a (-b) (-c) = prob2 a b c := by unfold prob2; rw [neg_neg, neg_neg]; ring

lemma two_off {c : ℝ} (H : TwoBound c) {a b₁ b₂ : ℝ} (ha : Off 512 a) (h1 : Off 512 b₁) (h2 : Off 512 b₂) : prob2 a b₁ b₂ ≤ c := by
  obtain ⟨i, hi, α, bα, sα⟩ := exists_half (M := 256) (by norm_num) ha
  obtain ⟨j, hj, β, bβ, sβ⟩ := exists_half (M := 256) (by norm_num) h1
  have rfl' : ∀ u : ℝ, Same u u := fun u => ⟨0, by simp⟩
  have e : prob2 a b₁ b₂ = prob2 α b₁ b₂ := by
    rcases sα with q | q
    · exact prob2_same q (rfl' _) (rfl' _)
    · rw [prob2_same q (rfl' _) (rfl' _), prob2_neg_left]
  rw [e]
  rcases sβ with q | q
  · obtain ⟨k, hk, γ, bγ, sγ⟩ := exists_bin (M := 512) (by norm_num) h2
    rw [prob2_same (rfl' _) q sγ]
    exact H i hi j hj k hk α β γ bα bβ bγ
  · have h2' : Off 512 (-b₂) := fun ⟨k, hk⟩ => h2 ⟨-k, by push_cast; dsimp only at hk; push_cast at hk; linarith⟩
    obtain ⟨k, hk, γ, bγ, sγ⟩ := exists_bin (M := 512) (by norm_num) h2'
    rw [← prob2_neg_right]
    have q' := q.neg; rw [neg_neg] at q'
    rw [prob2_same (rfl' _) q' sγ]
    exact H i hi j hj k hk α β γ bα bβ bγ

/-! ### Rows of `k` -/

lemma high_of_test {b t s ψ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) (Real.pi / 2)) (h : TestY b t s ψ) : High t s := by
  obtain ⟨Y0, -, -⟩ := height_y ht hs
  exact winner_high _ _ _ Y0.1.le Y0.2.le (Ico_subset_Icc_self (red_mem _)) h

lemma capG_same {a a' : ℝ} (g : ℕ → ℕ → Fin 128) (q : Fin 128) (h : Same a a' ∨ Same a (-a')) : capG g q a = capG g q a' := by
  unfold capG
  rcases h with h | h
  · rw [testX_same h, testX_same h.neg]
  · have h' := h.neg; rw [neg_neg] at h'
    rw [testX_same h, testX_same h', add_comm]

lemma probG_same {a a' b b' : ℝ} (g : ℕ → ℕ → Fin 128) (q : Fin 128) (h1 : Same a a' ∨ Same a (-a')) (h2 : Same b b' ∨ Same b (-b')) :
    probG g q a b = probG g q a' b' := by
  unfold probG
  have n : ∀ {a a' : ℝ}, Same a (-a') → Same (-a) a' := fun h => by have h' := h.neg; rwa [neg_neg] at h'
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [testX_same h1, testX_same h1.neg, testY_same h2, testY_same h2.neg]
  · rw [testX_same h1, testX_same h1.neg, testY_same h2, testY_same (n h2)]; ring
  · rw [testX_same h1, testX_same (n h1), testY_same h2, testY_same h2.neg]; ring
  · rw [testX_same h1, testX_same (n h1), testY_same h2, testY_same (n h2)]; ring

/-- **Section 4, one base against `k`**: grouping, then the smaller of two bounds in each group. -/
theorem height_off {k : ℕ} {c : ℝ} (H : HeightBound k c) {I : Finset ι} (hI : I.Nonempty) (hk : I.card = k) {a : ℝ} {b : ι → ℝ}
    (ha : Off 128 a) (hb : ∀ l, Off 128 (b l)) : probU I a b ≤ c := by
  obtain ⟨g, H⟩ := H
  obtain ⟨i, hi, α, bα, sα⟩ := exists_half (M := 64) (by norm_num) ha
  choose j hj β bβ sβ using fun l => exists_half (M := 64) (by norm_num) (hb l)
  -- the best member of the row in every group
  choose m hm best using fun q => I.exists_max_image (fun l => probG g q a (b l)) hI
  refine le_trans ?_ (H i hi α bα (fun q => β (m q)) fun q => ⟨_, hj _, bβ _⟩)
  let A : Fin 128 → ℝ := fun q => (share (fun t s ψ => KU I a b t s ψ ∧ InGroup g q t s) + share (fun t s ψ => KU I (-a) b t s ψ ∧ InGroup g q t s) +
    share (fun t s ψ => KU I a (fun l => -b l) t s ψ ∧ InGroup g q t s) + share (fun t s ψ => KU I (-a) (fun l => -b l) t s ψ ∧ InGroup g q t s)) / 4
  have s1 : probU I a b ≤ ∑ q, A q := by
    have k : ∀ K : ℝ → ℝ → ℝ → Prop, share K ≤ ∑ q, share fun t s ψ => K t s ψ ∧ InGroup g q t s := fun K =>
      share_sum _ _ fun t s ψ h => ⟨_, Finset.mem_univ _, h, rfl⟩
    simp only [A]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    unfold probU
    linarith [k (KU I a b), k (KU I (-a) b), k (KU I a fun l => -b l), k (KU I (-a) fun l => -b l)]
  refine s1.trans (Finset.sum_le_sum fun q _ => le_min ?_ ?_)
  · rw [← capG_same g q sα]
    have k : ∀ a (b : ι → ℝ), share (fun t s ψ => KU I a b t s ψ ∧ InGroup g q t s) ≤ share fun t s ψ => (TestX a t s ψ ∧ High t s) ∧ InGroup g q t s :=
      fun a b => share_mono fun t ht s hs ψ ⟨⟨h1, l, _, h2⟩, h3⟩ => ⟨⟨h1, high_of_test ht hs h2⟩, h3⟩
    simp only [A]; unfold capG
    linarith [k a b, k (-a) b, k a fun l => -b l, k (-a) fun l => -b l]
  · rw [← probG_same g q sα (sβ (m q))]
    have k : ∀ a (b : ι → ℝ), share (fun t s ψ => KU I a b t s ψ ∧ InGroup g q t s) ≤
        ∑ l ∈ I, share fun t s ψ => (TestX a t s ψ ∧ TestY (b l) t s ψ) ∧ InGroup g q t s := fun a b =>
      share_sum _ _ fun t s ψ ⟨⟨h1, l, hl, h2⟩, h3⟩ => ⟨l, hl, ⟨h1, h2⟩, h3⟩
    calc A q ≤ ∑ l ∈ I, probG g q a (b l) := by
          simp only [A, probG]
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          linarith [k a b, k (-a) b, k a fun l => -b l, k (-a) fun l => -b l]
      _ ≤ ∑ l ∈ I, probG g q a (b (m q)) := Finset.sum_le_sum fun l hl => best q l hl
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hk]

lemma any_off {c : ℝ} (H : AnyBound c) {a : ℝ} (ha : Off 512 a) : probAny a ≤ c := by
  obtain ⟨i, hi, α, bα, sα⟩ := exists_half (M := 256) (by norm_num) ha
  have : probAny a = probAny α := by
    unfold probAny
    rcases sα with h | h
    · rw [testX_same h, testX_same h.neg]
    · have h' := h.neg; rw [neg_neg] at h'
      rw [testX_same h, testX_same h', add_comm]
  rw [this]; exact H i hi α bα

/-! ### The borders of the bins -/

lemma exists_seq_off (M : ℕ) (a : ℝ) : ∃ A : ℕ → ℝ, (∀ n, Off M (A n)) ∧ Tendsto A atTop (𝓝 a) := by
  have d : Dense ((range fun k : ℤ => (k : ℝ) * (Real.pi / (2 * M)))ᶜ) := (countable_range _).dense_compl ℝ
  obtain ⟨A, hA, t⟩ := mem_closure_iff_seq_limit.1 (d a)
  exact ⟨A, hA, t⟩

/-- Winning is an open condition: at almost every frame a win at the limit angle is a win at all late angles. -/
lemma won_eventually (h : Frame x y z) {a : ℝ} {A : ℕ → ℝ} (hA : Tendsto A atTop (𝓝 a)) :
    ∀ᵐ f ∂frames, f ∈ won x y z a → ∀ᶠ n in atTop, f ∈ won x y z (A n) := by
  have : ∀ᵐ p ∂dir, ⟪p, x⟫_ℝ ≠ 0 := by rw [ae_iff]; simpa using plane_null (frame_ne h)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := dir) (ν := dir)).ae this] with f fx hf
  have f0 : f.1 ≠ 0 := fun q => fx (by show ⟪f.1, x⟫_ℝ = 0; rw [q, inner_zero_left])
  have lim : ∀ {c c' : ℝ} {D : ℕ → ℝ}, Tendsto D atTop (𝓝 c) → perp f.1 (mx y z c) ≠ 0 →
      score f.1 f.2 (mx y z c) < c' → ∀ᶠ n in atTop, score f.1 f.2 (mx y z (D n)) < c' := fun hD hp hl => by
    have t := (ContinuousAt.tendsto (score_cont f.2 f0 hp)).comp (((mx_cont _ _).tendsto _).comp hD)
    exact t.eventually (gt_mem_nhds hl)
  exact (lim hA (off_mates h fx a) hf.1).and (lim (hA.sub_const _) (off_mates h fx _) hf.2)

lemma fatou {U : Set (E × E)} {W : ℕ → Set (E × E)} {c : ℝ} (h : ∀ᵐ f ∂frames, f ∈ U → ∀ᶠ n in atTop, f ∈ W n)
    (le : ∀ n, frames.real (W n) ≤ c) : frames.real U ≤ c := by
  let S : ℕ → Set (E × E) := fun N => ⋂ n ≥ N, W n
  have mono : Monotone S := fun N M hNM f hf => mem_iInter₂.2 fun n hn => mem_iInter₂.1 hf n (le_trans hNM hn)
  have c0 : 0 ≤ c := measureReal_nonneg.trans (le 0)
  have bound : ∀ N, frames (S N) ≤ ENNReal.ofReal c := fun N =>
    calc frames (S N) ≤ frames (W N) := measure_mono fun f hf => mem_iInter₂.1 hf N le_rfl
      _ = ENNReal.ofReal (frames.real (W N)) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le N)
  have sub : ∀ᵐ f ∂frames, f ∈ U → f ∈ ⋃ N, S N := by
    filter_upwards [h] with f hf hU
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hf hU)
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => hN n hn⟩
  refine ENNReal.toReal_le_of_le_ofReal c0 ((measure_mono_ae sub).trans ?_)
  rw [mono.measure_iUnion]
  exact iSup_le bound

/-- **Rows at all angles**, from a bound off the borders. -/
theorem row_all (h : Frame x y z) {M : ℕ} {c : ℝ} (I : Finset ι) (H : ∀ a (b : ι → ℝ), Off M a → (∀ l, Off M (b l)) → probU I a b ≤ c)
    (a : ℝ) (b : ι → ℝ) : frames.real (won x y z a ∩ ⋃ l ∈ I, won y x z (b l)) ≤ c := by
  have h' : Frame y x z := ⟨h.nb, h.na, h.nc, (real_inner_comm x y).trans h.ab, h.bc, h.ac⟩
  obtain ⟨A, hA, tA⟩ := exists_seq_off M a
  choose B hB tB using fun l => exists_seq_off M (b l)
  refine fatou (W := fun n => won x y z (A n) ∩ ⋃ l ∈ I, won y x z (B l n)) ?_ fun n => ?_
  · have k : ∀ᵐ f ∂frames, ∀ l ∈ I, f ∈ won y x z (b l) → ∀ᶠ n in atTop, f ∈ won y x z (B l n) :=
      (ae_ball_iff I.countable_toSet).2 fun l _ => won_eventually h' (tB l)
    filter_upwards [won_eventually h tA, k] with f h1 h2 ⟨g1, g2⟩
    obtain ⟨l, hl, g2⟩ := mem_iUnion₂.1 g2
    filter_upwards [h1 g1, h2 l hl g2] with n q1 q2
    exact ⟨q1, mem_iUnion₂.2 ⟨l, hl, q2⟩⟩
  · rw [frames_row h]; exact H _ _ (hA n) fun l => hB l n

theorem any_all (h : Frame x y z) {c : ℝ} (H : AnyBound c) (a : ℝ) : frames.real (won x y z a ∩ high y) ≤ c := by
  obtain ⟨A, hA, tA⟩ := exists_seq_off 512 a
  refine fatou (W := fun n => won x y z (A n) ∩ high y) ?_ fun n => ?_
  · filter_upwards [won_eventually h tA] with f h1 ⟨g1, g2⟩
    filter_upwards [h1 g1] with n q1 using ⟨q1, g2⟩
  · rw [frames_any h]; exact any_off H (hA n)

/-- Almost every winner is high, in the frame. -/
theorem won_high (h : Frame x y z) (b : ℝ) : ∀ᵐ f ∂frames, f ∈ won y x z b → f ∈ high y := by
  have e := frames_fold h (fun i j => won y x z (sgn j b) \ high y) (fun i j t s ψ => TestY (sgn j b) t s ψ ∧ ¬High t s)
    (fun i j => by
      have s1 := sc_y h (sgn j b)
      have s2 := sc_high h
      exact ⟨s1.meas.diff s2.meas, fun r p q hr => and_congr (s1.pole r p q hr) (not_congr (s2.pole r p q hr)),
        fun r p q hr => and_congr (s1.ref r p q hr) (not_congr (s2.ref r p q hr)),
        fun t ht s hs q k θ hk qb qc => and_congr (s1.iff t ht s hs q k θ hk qb qc) (not_congr (s2.iff t ht s hs q k θ hk qb qc)),
        fun t s ψ => and_congr (s1.per t s ψ) Iff.rfl⟩)
    (fun L h1 h2 h3 i j f => by
      simp only [mem_diff, sgn_not, won_flip L (.inl h2) (.inl ⟨h1, h3⟩), high_mir L (.inl h2)])
    (fun L h1 h2 h3 i j f => by
      simp only [mem_diff, won_same L (.inr h2) h1 h3, high_mir L (.inr h2)])
  have z0 : ∀ b, share (fun t s ψ => TestY b t s ψ ∧ ¬High t s) = 0 := fun b => by
    refine le_antisymm ((share_mono (K' := fun _ _ _ => False) fun t ht s hs ψ h => h.2 (high_of_test ht hs h.1)).trans ?_) (share_nonneg _)
    unfold share; simp
  simp only [z0, add_zero, zero_div] at e
  have : frames (won y x z b \ high y) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e
  rw [ae_iff]; refine measure_mono_null (fun f hf => ?_) this
  simp only [mem_setOf_eq, Classical.not_imp] at hf; exact hf

end ThirtySevenContacts
