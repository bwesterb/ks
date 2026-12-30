import SharedWinner.Share

/-!
# The centre with two extra neighbours (math-model 024, "The centre and its six leaves")

Three bases about one ray, `a, b, c` the gaps between them (`a + b + c = π/2`, `c` the largest).  `arc_le`: the part of
one beating arc in which a base is won.  `centre_le_affine`: the integral over the height, with cut heights `q`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace SharedMate

open TriangleRules (E)
open StarBases PatternRule Polygon Mates SharedWinner

/-- One of three bases is won; gaps `a`, `b` between them. -/
def Three (η φ a b : ℝ) : Set C := {z | z ∈ Won η φ ∨ z ∈ Won η (φ + a) ∨ z ∈ Won η (φ + a + b)}

lemma vol_im' (a b : ℝ) : volume.real (im (Icc a b)) ≤ max 0 (b - a) := by
  rcases le_total a b with h | h
  · exact (vol_im h).trans (le_max_right _ _)
  · rcases h.eq_or_lt with h | h
    · subst h; exact (vol_im le_rfl).trans (le_max_right _ _)
    · rw [Icc_eq_empty (not_le.2 h)]; simp [im]

/-- The bound of the text for one arc; `l = π/2 - 2η` the length of a winning interval, `m` the largest gap. -/
noncomputable def arcB (l a b c m : ℝ) : ℝ := min l a + min l b + min l c - l + max 0 (min l (m - l))

/-- The inequality between lengths. -/
lemma lengths {l α β γ u m : ℝ} (l0 : 0 ≤ l) (a0 : 0 ≤ α) (b0 : 0 ≤ β) (g0 : 0 ≤ γ) (u0 : 0 ≤ u) (hl : l ≤ α + β + γ + u)
    (m1 : α + u ≤ m) (m2 : β ≤ m) (m3 : γ ≤ m) :
    max 0 (min (α + l) (α + β) - max α l) + max 0 (min (α + β + l) (α + β + γ) - max (α + β) l) +
      max 0 (min (α + β + γ + l) (α + β + γ + u) - max (α + β + γ) l) ≤ arcB l (α + u) β γ m := by
  have E0 : 0 ≤ max 0 (min l (m - l)) := le_max_left _ _
  have E1 : min l (m - l) ≤ max 0 (min l (m - l)) := le_max_right _ _
  have En : ∀ g ≤ m, g ≤ 2 * l → g - l ≤ max 0 (min l (m - l)) := fun g hg h => by
    refine le_trans ?_ E1; exact le_min (by linarith) (by linarith)
  have Ef : ∀ g ≤ m, 2 * l ≤ g → l ≤ max 0 (min l (m - l)) := fun g hg h => by
    refine le_trans ?_ E1; exact le_min le_rfl (by linarith)
  have x1 := En _ m1; have x2 := En _ m2; have x3 := En _ m3
  have y1 := Ef _ m1; have y2 := Ef _ m2; have y3 := Ef _ m3
  unfold arcB
  set E := max 0 (min l (m - l))
  have p : ∀ {s t r w : ℝ}, max 0 (min s t - max r w) = 0 ∨
      (max 0 (min s t - max r w) ≤ s - r ∧ max 0 (min s t - max r w) ≤ s - w ∧ max 0 (min s t - max r w) ≤ t - r ∧
        max 0 (min s t - max r w) ≤ t - w) := fun {s t r w} => by
    rcases le_total (min s t - max r w) 0 with h | h
    · exact Or.inl (max_eq_left h)
    · right
      rw [max_eq_right h]
      have := min_le_left s t; have := min_le_right s t; have := le_max_left r w; have := le_max_right r w
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have A := p (s := α + l) (t := α + β) (r := α) (w := l)
  have B := p (s := α + β + l) (t := α + β + γ) (r := α + β) (w := l)
  have D := p (s := α + β + γ + l) (t := α + β + γ + u) (r := α + β + γ) (w := l)
  have A' : max 0 (min (α + l) (α + β) - max α l) = 0 ∨ l ≤ α + β := by
    rcases le_total l (α + β) with h | h
    · exact Or.inr h
    · exact Or.inl (max_eq_left (by have := min_le_right (α + l) (α + β); have := le_max_right α l; linarith))
  have B' : max 0 (min (α + β + l) (α + β + γ) - max (α + β) l) = 0 ∨ l ≤ α + β + γ := by
    rcases le_total l (α + β + γ) with h | h
    · exact Or.inr h
    · exact Or.inl (max_eq_left (by have := min_le_right (α + β + l) (α + β + γ); have := le_max_right (α + β) l; linarith))
  set X := max 0 (min (α + l) (α + β) - max α l)
  set Y := max 0 (min (α + β + l) (α + β + γ) - max (α + β) l)
  set Z := max 0 (min (α + β + γ + l) (α + β + γ + u) - max (α + β + γ) l)
  have X0 : 0 ≤ X := le_max_left _ _
  have Y0 : 0 ≤ Y := le_max_left _ _
  have Z0 : 0 ≤ Z := le_max_left _ _
  have three : ∀ g ≤ m, (min l g = g ∧ g ≤ l) ∨ (min l g = l ∧ l ≤ g ∧ g - l ≤ E) ∨ (min l g = l ∧ l ≤ g ∧ l ≤ E) := fun g hg => by
    rcases le_total g l with h | h
    · exact Or.inl ⟨min_eq_right h, h⟩
    rcases le_total g (2 * l) with h' | h'
    · exact Or.inr (Or.inl ⟨min_eq_left h, h, En g hg h'⟩)
    · exact Or.inr (Or.inr ⟨min_eq_left h, h, Ef g hg h'⟩)
  clear x1 x2 x3 y1 y2 y3 p En Ef E1
  rcases three _ m1 with ⟨e1, f1⟩ | ⟨e1, f1, k1⟩ | ⟨e1, f1, k1⟩ <;> rcases three _ m2 with ⟨e2, f2⟩ | ⟨e2, f2, k2⟩ | ⟨e2, f2, k2⟩ <;>
    rcases three _ m3 with ⟨e3, f3⟩ | ⟨e3, f3, k3⟩ | ⟨e3, f3, k3⟩ <;> rw [e1, e2, e3] <;> clear e1 e2 e3 three <;>
    rcases A with A | ⟨A1, A2, A3, A4⟩ <;> rcases B with B | ⟨B1, B2, B3, B4⟩ <;> rcases D with D | ⟨D1, D2, D3, D4⟩ <;>
    linarith

variable {η φ a b c m : ℝ}

lemma arc_core (h0 : 0 ≤ η) (h1 : η ≤ Real.pi / 4) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (s : a + b + c = Real.pi / 2) (ma : a ≤ m) (mb : b ≤ m) (mc : c ≤ m) {t : ℝ} (t0 : φ + Real.pi / 2 ≤ t)
    (t1 : t ≤ φ + Real.pi / 2 + a) : volume.real (Bt η t ∩ Three η φ a b) ≤ arcB (Real.pi / 2 - 2 * η) a b c m := by
  set l := Real.pi / 2 - 2 * η with hl
  have hc : Bt η t ∩ Three η φ a b ⊆
      im (Icc (max (φ + a + η) (t - η)) (min (φ + a + η + l) (φ + a + b + η))) ∪
      im (Icc (max (φ + a + b + η) (t - η)) (min (φ + a + b + η + l) (φ + Real.pi / 2 + η))) ∪
      im (Icc (max (φ + Real.pi / 2 + η) (t - η)) (min (φ + Real.pi / 2 + η + l) (t + η))) := by
    rintro _ ⟨⟨s', ⟨h3, h4⟩, rfl⟩, hs⟩
    have put : ∀ {p q r : ℝ}, p ≤ s' → t - η ≤ s' → s' ≤ q → s' ≤ r → (s' : C) ∈ im (Icc (max p (t - η)) (min q r)) :=
      fun h1 h2 h3 h4 => ⟨s', ⟨max_le h1 h2, le_min h3 h4⟩, rfl⟩
    have third : φ + Real.pi / 2 + η ≤ s' → s' ≤ φ + Real.pi / 2 + η + l → (s' : C) ∈ im (Icc (max (φ + Real.pi / 2 + η) (t - η)) (min (φ + Real.pi / 2 + η + l) (t + η))) :=
      fun k1 k2 => put k1 h3.le k2 h4.le
    have second : φ + a + b + η ≤ s' → s' ≤ φ + a + b + η + l → (s' : C) ∈ im (Icc (max (φ + a + b + η) (t - η)) (min (φ + a + b + η + l) (φ + Real.pi / 2 + η))) ∨
        (s' : C) ∈ im (Icc (max (φ + Real.pi / 2 + η) (t - η)) (min (φ + Real.pi / 2 + η + l) (t + η))) := fun k1 k2 => by
      rcases le_total s' (φ + Real.pi / 2 + η) with k | k
      · exact Or.inl (put k1 h3.le k2 k)
      · exact Or.inr (third k (by linarith))
    rcases hs with hs | hs | hs
    · refine Or.inr (third ?_ ?_)
      · rcases not_Bt hs.2 with h | h <;> linarith
      · have : (s' : C) ∉ Bt η (φ + Real.pi) := by rw [Bt_pi]; exact hs.1
        rcases not_Bt this with h | h <;> linarith
    · have k1 : φ + a + η ≤ s' := by rcases not_Bt hs.1 with h | h <;> linarith
      have k2 : s' ≤ φ + a + η + l := by rcases not_Bt hs.2 with h | h <;> linarith
      rcases le_total s' (φ + a + b + η) with k | k
      · exact Or.inl (Or.inl (put k1 h3.le k2 k))
      · rcases second k (by linarith) with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    · have k1 : φ + a + b + η ≤ s' := by rcases not_Bt hs.1 with h | h <;> linarith
      have k2 : s' ≤ φ + a + b + η + l := by rcases not_Bt hs.2 with h | h <;> linarith
      rcases second k1 k2 with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  refine (measureReal_mono hc).trans ((measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _) le_rfl).trans ?_))
  refine (add_le_add (add_le_add (vol_im' _ _) (vol_im' _ _)) (vol_im' _ _)).trans ?_
  -- coordinates from `t + η - π/2`
  set y := t + η - Real.pi / 2 with hy
  have k := lengths (l := l) (α := φ + a + η - y) (β := b) (γ := c) (u := y - φ - η) (m := m) (by linarith) (by linarith) b0 c0
    (by linarith) (by linarith) (by linarith) mb mc
  rw [show φ + a + η - y + (y - φ - η) = a by ring] at k
  refine le_trans (le_of_eq ?_) k
  have sh : ∀ p q r w : ℝ, min p q - max r w = min (p - y) (q - y) - max (r - y) (w - y) := fun p q r w => by
    rw [min_sub_sub_right, max_sub_sub_right]; ring
  rw [sh (φ + a + η + l), sh (φ + a + b + η + l), sh (φ + Real.pi / 2 + η + l)]
  have e1 : φ + a + η + l - y = φ + a + η - y + l := by ring
  have e2 : φ + a + b + η - y = φ + a + η - y + b := by ring
  have e3 : t - η - y = l := by rw [hy, hl]; ring
  have e4 : φ + a + b + η + l - y = φ + a + η - y + b + l := by ring
  have e5 : φ + Real.pi / 2 + η - y = φ + a + η - y + b + c := by linarith
  have e6 : φ + Real.pi / 2 + η + l - y = φ + a + η - y + b + c + l := by linarith
  have e7 : t + η - y = φ + a + η - y + b + c + (y - φ - η) := by rw [hy]; linarith
  rw [e1, e2, e3, e4, e5, e6, e7]

/-- **One arc and three bases.** -/
theorem arc_le (h0 : 0 ≤ η) (h1 : η ≤ Real.pi / 4) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (s : a + b + c = Real.pi / 2) (ma : a ≤ m) (mb : b ≤ m) (mc : c ≤ m) (t : ℝ) :
    volume.real (Bt η t ∩ Three η φ a b) ≤ arcB (Real.pi / 2 - 2 * η) a b c m := by
  have hπ := Real.pi_pos
  obtain ⟨n, ⟨h2, h3⟩, -⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < Real.pi / 2 by linarith) t (φ + Real.pi / 2)
  rw [zsmul_eq_mul] at h2 h3
  have sh : Three η φ a b = Three η (φ + n * (Real.pi / 2)) a b := by
    unfold Three
    rw [Won_int, show φ + n * (Real.pi / 2) + a = φ + a + n * (Real.pi / 2) by ring, Won_int,
      show φ + a + n * (Real.pi / 2) + b = φ + a + b + n * (Real.pi / 2) by ring, Won_int]
  rw [sh]
  set ψ := φ + n * (Real.pi / 2) with hψ
  have turn : ∀ (ψ a b c : ℝ), a + b + c = Real.pi / 2 → Three η ψ a b = Three η (ψ + a) b c := fun ψ a b c h => by
    ext z
    unfold Three
    simp only [mem_ofPred_eq]
    rw [show ψ + a + b + c = ψ + Real.pi / 2 by linarith, Won_half]
    tauto
  have cyc : ∀ a b c : ℝ, arcB (Real.pi / 2 - 2 * η) a b c m = arcB (Real.pi / 2 - 2 * η) b c a m := fun a b c => by unfold arcB; ring
  rcases le_total t (ψ + Real.pi / 2 + a) with h | h
  · exact arc_core h0 h1 b0 c0 s ma mb mc (by rw [hψ]; linarith) h
  rcases le_total t (ψ + a + Real.pi / 2 + b) with h' | h'
  · rw [turn ψ a b c s, cyc]
    exact arc_core h0 h1 c0 a0 (by linarith) mb mc ma (by linarith) h'
  · rw [turn ψ a b c s, turn (ψ + a) b c a (by linarith), cyc, cyc]
    exact arc_core h0 h1 a0 b0 (by linarith) mc ma mb (by linarith) (by rw [hψ]; linarith)

/-! ### The integral over the height -/

/-- `∫ (π/2 - 2 eta)` from `1/√3` to `q`. -/
noncomputable def Lam (q : ℝ) : ℝ := Real.pi / 2 * q - 2 * F q - Real.pi / 3

variable {A B D : E}

/-- **The centre**: `c` the largest gap, two rays that may beat; for any cut heights. -/
theorem centre_le_affine {κ : Type*} [Fintype κ] (h : Frame A B D) {Φ : Fin 3 → ℝ} {Θ : κ → ℝ}
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ac : a ≤ c) (bc : b ≤ c) (s : a + b + c = Real.pi / 2)
    (hΦ : ∀ η z, (∃ i, z ∈ Won η (Φ i)) → z ∈ Three η φ a b) (hκ : Fintype.card κ ≤ 2)
    {q₁ q₂ q₃ : ℝ} (h1 : z1 ≤ q₁ ∧ q₁ ≤ z2) (h2 : z1 ≤ q₂ ∧ q₂ ≤ z2) (h3 : z1 ≤ q₃ ∧ q₃ ≤ z2) :
    Real.pi * dir.real (Loss A B D Φ Θ) ≤ 2 * ((Lam q₁ + a * (z2 - q₁)) + (Lam q₂ + b * (z2 - q₂)) +
      (2 * Lam q₃ + c * (z2 - q₃)) - Lam z2) := by
  have hπ := Real.pi_pos
  have p1 := z1_pos
  have s2 := z2_sq
  have p2 := z2_pos
  have s1 := z1_sq
  have z12 : z1 ≤ z2 := h1.1.trans h1.2
  set l : ℝ → ℝ := fun z => Real.pi / 2 - 2 * eta z with hl
  have cl : ContinuousOn l (Icc z1 z2) := continuousOn_const.sub (continuousOn_const.mul (continuousOn_eta p1))
  have cmin : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc z1 z2) → ∀ g : ℝ, ContinuousOn (fun z => min (f z) g) (Icc z1 z2) :=
    fun hf g => (continuous_id.min continuous_const).comp_continuousOn hf
  have l0 : ∀ z ∈ Icc z1 z2, 0 ≤ l z := fun z hz => by
    have := eta_le (p1.trans_le hz.1) (by nlinarith [hz.1]); simp only [hl]; linarith
  set g : ℝ → ℝ := fun z => 2 * (min (l z) a + min (l z) b + min (2 * l z) c - l z) with hg
  have cc := h
  have key := share_le h Φ Θ (n := 1) (fun _ => z1) (fun _ => z2) (fun _ => g) (fun _ => z12)
    (fun _ => continuousOn_const.mul ((((cmin cl _).add (cmin cl _)).add
      (cmin (continuousOn_const.mul cl) _)).sub cl)) ?_ ?_
  · rw [Fin.sum_univ_one] at key
    refine key.trans ?_
    have iI : ∀ {f : ℝ → ℝ} {p q : ℝ}, ContinuousOn f (Icc z1 z2) → z1 ≤ p → p ≤ q → q ≤ z2 → IntervalIntegrable f volume p q :=
      fun hf h1 h2 h3 => (hf.mono (Icc_subset_Icc h1 h3)).intervalIntegrable_of_Icc h2
    have Il : ∀ q, z1 ≤ q → q ≤ z2 → ∫ z in z1..q, l z = Lam q := fun q hq hq' => by
      have := integral_eta p1 hq (by nlinarith [p1.trans_le hq]) (Real.pi / 2) (-2)
      have e : ∀ z, l z = Real.pi / 2 + -2 * eta z := fun z => by simp only [hl]; ring
      simp only [e]; rw [this, F_z1]; unfold Lam; ring
    have part : ∀ (k : ℝ) (g : ℝ) (q : ℝ), z1 ≤ q → q ≤ z2 → ∫ z in z1..z2, min (k * l z) g ≤ k * Lam q + g * (z2 - q) := by
      intro k g q hq hq'
      have cm : ContinuousOn (fun z => min (k * l z) g) (Icc z1 z2) := cmin (continuousOn_const.mul cl) _
      rw [← intervalIntegral.integral_add_adjacent_intervals (iI cm le_rfl hq hq') (iI cm hq hq' le_rfl)]
      refine add_le_add ?_ ?_
      · rw [← Il q hq hq', ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hq (iI cm le_rfl hq hq') (iI (continuousOn_const.mul cl) le_rfl hq hq') fun z _ => min_le_left _ _
      · have := intervalIntegral.integral_mono_on hq' (iI cm hq hq' le_rfl) (intervalIntegrable_const (c := g)) fun z _ => min_le_right _ _
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        linarith
    have P1 := part 1 a q₁ h1.1 h1.2
    have P2 := part 1 b q₂ h2.1 h2.2
    have P3 := part 2 c q₃ h3.1 h3.2
    simp only [one_mul] at P1 P2
    have c1 : ContinuousOn (fun z => min (l z) a) (Icc z1 z2) := cmin cl _
    have c2 : ContinuousOn (fun z => min (l z) b) (Icc z1 z2) := cmin cl _
    have c3 : ContinuousOn (fun z => min (2 * l z) c) (Icc z1 z2) := cmin (continuousOn_const.mul cl) _
    simp only [hg]
    have i1 := iI c1 le_rfl z12 le_rfl
    have i2 := iI c2 le_rfl z12 le_rfl
    have i3 := iI c3 le_rfl z12 le_rfl
    have i4 := iI cl le_rfl z12 le_rfl
    have e : ∫ z in z1..z2, 2 * (min (l z) a + min (l z) b + min (2 * l z) c - l z) = 2 * ((∫ z in z1..z2, min (l z) a) +
        (∫ z in z1..z2, min (l z) b) + (∫ z in z1..z2, min (2 * l z) c) - ∫ z in z1..z2, l z) := by
      rw [intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add (i1.add i2) i3,
        ← intervalIntegral.integral_sub ((i1.add i2).add i3) i4]
    rw [e, Il z2 z12 le_rfl]
    linarith
  · intro _ z hz
    have := l0 z hz
    simp only [hg]
    rcases le_total (l z) a with h | h <;> rcases le_total (l z) b with h' | h' <;> rcases le_total (2 * l z) c with h'' | h'' <;>
      simp only [min_eq_left h, min_eq_left h', min_eq_left h'', min_eq_right h, min_eq_right h', min_eq_right h''] <;> first
        | linarith
        | (have := eta_nonneg (p1.trans_le hz.1); simp only [hl] at *; linarith)
  · intro z z0 h4 h5
    have hz : z ∈ Icc z1 z2 := ⟨z1_le z0 h4, le_z2 z0 h5⟩
    refine ⟨0, hz, ?_⟩
    have e0 := eta_nonneg z0
    have e1 := eta_le z0 h4.le
    have hl0 := l0 z hz
    have M : ∀ t, volume.real (Bt (eta z) t ∩ Three (eta z) φ a b) ≤ g z / 2 := fun t => by
      refine (arc_le e0 e1 a0 b0 (a0.trans ac) s ac bc le_rfl t).trans (le_of_eq ?_)
      simp only [hg]
      unfold arcB
      change min (l z) a + min (l z) b + min (l z) c - l z + max 0 (min (l z) (c - l z)) = _
      have : min (l z) c + max 0 (min (l z) (c - l z)) = min (2 * l z) c := by
        rcases le_total c (l z) with h | h
        · rw [min_eq_right h, min_eq_right (show c ≤ 2 * l z by linarith), max_eq_left, add_zero]
          exact (min_le_right _ _).trans (by linarith)
        · rw [min_eq_left h, max_eq_right (le_min hl0 (by linarith))]
          rcases le_total (2 * l z) c with h' | h'
          · rw [min_eq_left h', min_eq_left (show l z ≤ c - l z by linarith)]; ring
          · rw [min_eq_right h', min_eq_right (show c - l z ≤ l z by linarith)]; ring
      linarith
    have M0 : 0 ≤ g z / 2 := measureReal_nonneg.trans (M 0)
    have hcov : Good (eta z) Φ Θ ⊆ ⋃ k ∈ (Finset.univ : Finset κ), Bt (eta z) (Θ k) ∩ Three (eta z) φ a b := by
      rintro w ⟨h1, k, hk⟩; simpa using ⟨⟨k, hk⟩, hΦ _ w h1⟩
    refine (measureReal_mono hcov (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun k _ => M (Θ k)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have : (Fintype.card κ : ℝ) ≤ 2 := by exact_mod_cast hκ
    nlinarith

end SharedMate
