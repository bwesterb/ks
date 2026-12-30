import Mathlib

/-!
# Arcs on the circle of circumference `π`

`Bt η φ`: the open arc of half-length `η` round `φ`.  A ray at azimuth `φ` beats the vertical ray at
the azimuths in `Bt η φ`.  `Good η Φ Θ`: the azimuths at which the vertical ray wins one of the bases
with horizontal rays at `φ, φ + π/2` (`φ` in `Φ`) and is beaten by a ray at `t` in `Θ`.

`good_three` replaces the matching of gaps in math-model 011: a bound for each height separately.
-/

open MeasureTheory Set

namespace SharedWinner

instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

/-- Lines through the origin in the plane, by their angle. -/
abbrev C := AddCircle Real.pi

/-- Image of an interval. -/
def im (S : Set ℝ) : Set C := (fun t : ℝ => (t : C)) '' S

def Bt (η φ : ℝ) : Set C := im (Ioo (φ - η) (φ + η))

/-- The base with horizontal rays at `φ` and `φ + π/2` is won. -/
def Won (η φ : ℝ) : Set C := {z | z ∉ Bt η φ ∧ z ∉ Bt η (φ + Real.pi / 2)}

def Good {ι κ : Type*} (η : ℝ) (Φ : ι → ℝ) (Θ : κ → ℝ) : Set C :=
  {z | (∃ i, z ∈ Won η (Φ i)) ∧ ∃ k, z ∈ Bt η (Θ k)}

lemma coe_pi (s : ℝ) (n : ℤ) : ((s + n * Real.pi : ℝ) : C) = s := by
  rw [AddCircle.coe_add, add_eq_left]
  exact (AddCircle.coe_eq_zero_iff Real.pi).2 ⟨n, by simp⟩

lemma vol_im {a b : ℝ} (h : a ≤ b) : volume.real (im (Icc a b)) ≤ b - a := by
  have e : im (Icc a b) ⊆ Metric.closedBall (((a + b) / 2 : ℝ) : C) ((b - a) / 2) := by
    rintro _ ⟨s, ⟨h1, h2⟩, rfl⟩
    rw [mem_closedBall_iff_norm]
    show ‖(s : C) - (((a + b) / 2 : ℝ) : C)‖ ≤ _
    rw [← AddCircle.coe_sub]
    refine (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples Real.pi)).trans ?_
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  refine (measureReal_mono e).trans ?_
  rw [Measure.real, AddCircle.volume_closedBall]
  refine ENNReal.toReal_le_of_le_ofReal (by linarith) (ENNReal.ofReal_le_ofReal ?_)
  exact (min_le_right _ _).trans (by linarith)

lemma Bt_shift (η φ : ℝ) (n : ℤ) : Bt η (φ + n * Real.pi) = Bt η φ := by
  ext z; constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    exact ⟨s + (-n : ℤ) * Real.pi, ⟨by push_cast; linarith, by push_cast; linarith⟩, coe_pi _ _⟩
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    exact ⟨s + n * Real.pi, ⟨by linarith, by linarith⟩, coe_pi _ _⟩

lemma Bt_pi (η φ : ℝ) : Bt η (φ + Real.pi) = Bt η φ := by simpa using Bt_shift η φ 1

lemma Won_half (η φ : ℝ) : Won η (φ + Real.pi / 2) = Won η φ := by
  ext z
  have : φ + Real.pi / 2 + Real.pi / 2 = φ + Real.pi := by ring
  simp only [Won, mem_ofPred_eq, this, Bt_pi]; exact and_comm

lemma Won_int (η φ : ℝ) (n : ℤ) : Won η (φ + n * (Real.pi / 2)) = Won η φ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [← ih, ← Won_half η (φ + (n:ℤ) * (Real.pi / 2))]; congr 1; push_cast; ring
  | pred n ih => rw [← ih, ← Won_half η (φ + (-(n:ℤ) - 1 : ℤ) * (Real.pi / 2))]; congr 1; push_cast; ring

lemma vol_Bt {η : ℝ} (h : 0 ≤ η) (φ : ℝ) : volume.real (Bt η φ) ≤ 2 * η := by
  refine (measureReal_mono (image_mono Ioo_subset_Icc_self)).trans ((vol_im (by linarith)).trans ?_)
  linarith

/-- Every point has a representative in a half-open interval of length `π`. -/
lemma rep (a : ℝ) (z : C) : ∃ s, a ≤ s ∧ s < a + Real.pi ∧ (s : C) = z :=
  ⟨AddCircle.equivIco Real.pi a z, (AddCircle.equivIco Real.pi a z).2.1,
    (AddCircle.equivIco Real.pi a z).2.2, AddCircle.coe_equivIco⟩

lemma not_Bt {η φ s : ℝ} (h : (s : C) ∉ Bt η φ) : s ≤ φ - η ∨ φ + η ≤ s := by
  by_contra hc; push Not at hc; exact h ⟨s, ⟨hc.1, hc.2⟩, rfl⟩

lemma vol_Won {η : ℝ} (h1 : η ≤ Real.pi / 4) (φ : ℝ) :
    volume.real (Won η φ) ≤ Real.pi - 4 * η := by
  have hc : Won η φ ⊆ im (Icc (φ + η) (φ + Real.pi / 2 - η)) ∪
      im (Icc (φ + Real.pi / 2 + η) (φ + Real.pi - η)) := by
    rintro z ⟨h2, h3⟩
    obtain ⟨s, h4, h5, rfl⟩ := rep (φ - η) z
    rw [← Bt_pi] at h2
    have h6 := not_Bt h2
    rw [Bt_pi] at h2
    rcases not_Bt h2 with h7 | h7
    · refine Or.inr ⟨s + Real.pi, ?_, by simp⟩
      have : s = φ - η := le_antisymm h7 h4
      constructor <;> linarith
    rcases not_Bt h3 with h8 | h8
    · exact Or.inl ⟨s, ⟨h7, h8⟩, rfl⟩
    · exact Or.inr ⟨s, ⟨h8, by rcases h6 with h | h <;> linarith⟩, rfl⟩
  refine (measureReal_mono hc).trans ((measureReal_union_le _ _).trans ?_)
  have := vol_im (show φ + η ≤ φ + Real.pi / 2 - η by linarith)
  have := vol_im (show φ + Real.pi / 2 + η ≤ φ + Real.pi - η by linarith)
  linarith

/-- The two bounds without any geometry of the positions. -/
lemma good_simple {ι κ : Type*} [Fintype ι] [Fintype κ] {η : ℝ} (h0 : 0 ≤ η)
    (h1 : η ≤ Real.pi / 4) (Φ : ι → ℝ) (Θ : κ → ℝ) :
    volume.real (Good η Φ Θ) ≤ Fintype.card κ * (2 * η) ∧
      volume.real (Good η Φ Θ) ≤ Fintype.card ι * (Real.pi - 4 * η) := by
  constructor
  · have hc : Good η Φ Θ ⊆ ⋃ k ∈ (Finset.univ : Finset κ), Bt η (Θ k) := by
      rintro z ⟨-, k, hk⟩; simpa using ⟨k, hk⟩
    refine (measureReal_mono hc (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    exact (Finset.sum_le_sum fun k _ => vol_Bt h0 _).trans_eq (by simp)
  · have hc : Good η Φ Θ ⊆ ⋃ k ∈ (Finset.univ : Finset ι), Won η (Φ k) := by
      rintro z ⟨⟨k, hk⟩, -⟩; simpa using ⟨k, hk⟩
    refine (measureReal_mono hc (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    exact (Finset.sum_le_sum fun k _ => vol_Won h1 _).trans_eq (by simp [mul_sub])

/-! ### Two bases and three neighbours -/

section Three
variable {η δ φ : ℝ}

/-- One of two bases, `δ` apart, is won. -/
def Two (η φ δ : ℝ) : Set C := Won η φ ∪ Won η (φ + δ)

/-- An arc between the arcs of two rays of different bases loses what these have in common. -/
lemma split (h0 : 0 ≤ η) {x y t : ℝ} {W : Set C} (hW : ∀ z ∈ W, z ∈ Bt η x → z ∉ Bt η y)
    (h1 : x ≤ t) (h2 : t ≤ y) : volume.real (Bt η t ∩ W) ≤ y - x := by
  by_cases hxy : 2 * η ≤ y - x
  · exact (measureReal_mono inter_subset_left).trans ((vol_Bt h0 t).trans hxy)
  push Not at hxy
  have hc : Bt η t ∩ W ⊆ im (Icc (t - η) (y - η)) ∪ im (Icc (x + η) (t + η)) := by
    rintro _ ⟨⟨s, ⟨h3, h4⟩, rfl⟩, hs⟩
    by_cases h5 : s ≤ y - η
    · exact Or.inl ⟨s, ⟨h3.le, h5⟩, rfl⟩
    push Not at h5
    by_cases h6 : x + η ≤ s
    · exact Or.inr ⟨s, ⟨h6, h4.le⟩, rfl⟩
    push Not at h6
    exact absurd ⟨s, ⟨h5, by linarith⟩, rfl⟩ (hW _ hs ⟨s, ⟨by linarith, h6⟩, rfl⟩)
  refine (measureReal_mono hc).trans ((measureReal_union_le _ _).trans ?_)
  have := vol_im (show t - η ≤ y - η by linarith)
  have := vol_im (show x + η ≤ t + η by linarith)
  linarith

/-- Half of the region where a base is won; `ψ = φ` or `φ + π/2`. -/
def Half (η ψ δ : ℝ) : Set C :=
  im (Icc (ψ + η) (ψ + Real.pi / 2 - η)) ∪ im (Icc (ψ + δ + η) (ψ + δ + Real.pi / 2 - η))

lemma vol_half (h1 : η ≤ Real.pi / 4) (d0 : 0 ≤ δ) (ψ : ℝ) :
    volume.real (Half η ψ δ) ≤ Real.pi - 4 * η ∧
      volume.real (Half η ψ δ) ≤ Real.pi / 2 + δ - 2 * η := by
  constructor
  · refine (measureReal_union_le _ _).trans ?_
    have := vol_im (show ψ + η ≤ ψ + Real.pi / 2 - η by linarith)
    have := vol_im (show ψ + δ + η ≤ ψ + δ + Real.pi / 2 - η by linarith)
    linarith
  · have hc : Half η ψ δ ⊆ im (Icc (ψ + η) (ψ + δ + Real.pi / 2 - η)) :=
      union_subset (image_mono (Icc_subset_Icc le_rfl (by linarith)))
        (image_mono (Icc_subset_Icc (by linarith) le_rfl))
    refine (measureReal_mono hc).trans ((vol_im (by linarith)).trans ?_)
    linarith

/-- An arc round a point between `ψ + δ` and `ψ + π/2` stays in one half. -/
lemma in_half (d0 : 0 ≤ δ) {ψ t : ℝ} (h2 : ψ + δ ≤ t)
    (h3 : t ≤ ψ + Real.pi / 2) : Bt η t ∩ Two η ψ δ ⊆ Half η ψ δ := by
  rintro _ ⟨⟨s, ⟨h4, h5⟩, rfl⟩, hs | hs⟩
  · refine Or.inl ⟨s, ⟨?_, ?_⟩, rfl⟩
    · rcases not_Bt hs.1 with h | h <;> linarith
    · rcases not_Bt hs.2 with h | h <;> linarith
  · refine Or.inr ⟨s, ⟨?_, ?_⟩, rfl⟩
    · rcases not_Bt hs.1 with h | h <;> linarith
    · rcases not_Bt hs.2 with h | h <;> linarith

lemma Two_half (η φ δ : ℝ) : Two η (φ + Real.pi / 2) δ = Two η φ δ := by
  unfold Two
  rw [Won_half, show φ + Real.pi / 2 + δ = φ + δ + Real.pi / 2 by ring, Won_half]

/-- The kinds of arcs. -/
lemma kinds (h0 : 0 ≤ η) (h1 : η ≤ Real.pi / 4) (d0 : 0 ≤ δ) (d1 : δ ≤ Real.pi / 4) (t : ℝ) :
    volume.real (Bt η t ∩ Two η φ δ) ≤ Real.pi / 2 - δ ∧
    (volume.real (Bt η t ∩ Two η φ δ) ≤ δ ∨ Bt η t ∩ Two η φ δ ⊆ Half η φ δ ∨
      Bt η t ∩ Two η φ δ ⊆ Half η (φ + Real.pi / 2) δ) := by
  obtain ⟨t', h2, h3, h4⟩ := rep φ (t : C)
  have e : Bt η t = Bt η t' := by
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff Real.pi (x := t - t')).1 (by
      rw [AddCircle.coe_sub, h4, sub_self])
    rw [← Bt_shift η t' n]; congr 1
    rw [zsmul_eq_mul] at hn; linarith
  rw [e]
  have a1 : ∀ z ∈ Two η φ δ, z ∈ Bt η φ → z ∉ Bt η (φ + δ) := by
    rintro z (h | h) h5 h6
    · exact h.1 h5
    · exact h.1 h6
  have a2 : ∀ z ∈ Two η φ δ, z ∈ Bt η (φ + δ) → z ∉ Bt η (φ + Real.pi / 2) := by
    rintro z (h | h) h5 h6
    · exact h.2 h6
    · exact h.1 h5
  have a3 : ∀ z ∈ Two η φ δ, z ∈ Bt η (φ + Real.pi / 2) → z ∉ Bt η (φ + δ + Real.pi / 2) := by
    rintro z (h | h) h5 h6
    · exact h.2 h5
    · exact h.2 h6
  have a4 : ∀ z ∈ Two η φ δ, z ∈ Bt η (φ + δ + Real.pi / 2) → z ∉ Bt η (φ + Real.pi) := by
    rintro z (h | h) h5 h6
    · rw [Bt_pi] at h6; exact h.1 h6
    · exact h.2 h5
  rcases le_total t' (φ + δ) with h5 | h5
  · have := split h0 a1 h2 h5
    exact ⟨by linarith, Or.inl (by linarith)⟩
  rcases le_total t' (φ + Real.pi / 2) with h6 | h6
  · have := split h0 a2 h5 h6
    exact ⟨by linarith, Or.inr (Or.inl (in_half d0 h5 h6))⟩
  rcases le_total t' (φ + δ + Real.pi / 2) with h7 | h7
  · have := split h0 a3 h6 h7
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · have := split h0 a4 h7 h3.le
    refine ⟨by linarith, Or.inr (Or.inr ?_)⟩
    rw [← Two_half]
    exact in_half d0 (by linarith) (by linarith)

/-- Three arcs: the bounds that decide. -/
theorem good_three (h0 : 0 ≤ η) (h1 : η ≤ Real.pi / 4) (d0 : 0 ≤ δ) (d1 : δ ≤ Real.pi / 4)
    (t : Fin 3 → ℝ) {S : Set C} (hS : S ⊆ Two η φ δ) (hS' : ∀ z ∈ S, ∃ k, z ∈ Bt η (t k)) :
    (η ≤ Real.pi / 8 → volume.real S ≤ Real.pi / 2 + δ) ∧
    (Real.pi / 8 ≤ η → volume.real S ≤ 4 * η + δ ∧ volume.real S ≤ Real.pi - δ) := by
  set B : Fin 3 → Set C := fun k => Bt η (t k) ∩ Two η φ δ with hB
  have b1 : ∀ k, volume.real (B k) ≤ 2 * η :=
    fun k => (measureReal_mono inter_subset_left).trans (vol_Bt h0 _)
  have b2 : ∀ k, volume.real (B k) ≤ Real.pi / 2 - δ := fun k => (kinds h0 h1 d0 d1 (t k)).1
  have hc : S ⊆ B 0 ∪ B 1 ∪ B 2 := by
    intro z hz
    obtain ⟨k, hk⟩ := hS' z hz
    fin_cases k
    · exact Or.inl (Or.inl ⟨hk, hS hz⟩)
    · exact Or.inl (Or.inr ⟨hk, hS hz⟩)
    · exact Or.inr ⟨hk, hS hz⟩
  have key : volume.real S ≤ 4 * η + δ ∧ volume.real S ≤ 2 * (Real.pi / 2 - δ) + δ ∨
      volume.real S ≤ Real.pi / 2 + δ ∧ volume.real S ≤ Real.pi - 4 * η + (Real.pi / 2 - δ) := by
    by_cases hI : ∃ k, volume.real (B k) ≤ δ
    · left
      have hs : volume.real S ≤ volume.real (B 0) + volume.real (B 1) + volume.real (B 2) :=
        (measureReal_mono hc).trans ((measureReal_union_le _ _).trans
          (by gcongr; exact measureReal_union_le _ _))
      obtain ⟨k, hk⟩ := hI
      have := b1 0; have := b1 1; have := b1 2; have := b2 0; have := b2 1; have := b2 2
      fin_cases k <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk; constructor <;> linarith)
    · right
      push Not at hI
      have hh : ∀ k, B k ⊆ Half η φ δ ∨ B k ⊆ Half η (φ + Real.pi / 2) δ := fun k =>
        (kinds h0 h1 d0 d1 (t k)).2.resolve_left (hI k).not_ge
      have fin : ∀ (ψ : ℝ) (k : Fin 3), S ⊆ Half η ψ δ ∪ B k →
          volume.real S ≤ Real.pi / 2 + δ ∧
            volume.real S ≤ Real.pi - 4 * η + (Real.pi / 2 - δ) := by
        intro ψ k h
        have := (measureReal_mono h (μ := volume)).trans (measureReal_union_le _ _)
        obtain ⟨h2, h3⟩ := vol_half h1 d0 ψ
        have := b1 k; have := b2 k
        constructor <;> linarith
      rcases hh 0 with h | h <;> rcases hh 1 with h' | h' <;> rcases hh 2 with h'' | h''
      · exact fin φ 2 (hc.trans (by grind))
      · exact fin φ 2 (hc.trans (by grind))
      · exact fin φ 1 (hc.trans (by grind))
      · exact fin (φ + Real.pi / 2) 0 (hc.trans (by grind))
      · exact fin φ 0 (hc.trans (by grind))
      · exact fin (φ + Real.pi / 2) 1 (hc.trans (by grind))
      · exact fin (φ + Real.pi / 2) 2 (hc.trans (by grind))
      · exact fin (φ + Real.pi / 2) 2 (hc.trans (by grind))
  constructor
  · intro h; rcases key with h2 | h2 <;> linarith
  · intro h
    rcases key with h2 | h2 <;> constructor <;> linarith

end Three

/-- Two bases: after a turn by a multiple of a right angle they are at most `π/4` apart. -/
lemma two_apart (Φ : Fin 2 → ℝ) : ∃ φ δ : ℝ, 0 ≤ δ ∧ δ ≤ Real.pi / 4 ∧
    ∀ η (z : C), (∃ i, z ∈ Won η (Φ i)) → z ∈ Two η φ δ := by
  have hπ := Real.pi_pos
  set n := round ((Φ 1 - Φ 0) / (Real.pi / 2)) with hn
  have h := abs_sub_round ((Φ 1 - Φ 0) / (Real.pi / 2))
  rw [← hn, abs_le] at h
  have e : (Φ 1 - Φ 0) = (Φ 1 - Φ 0) / (Real.pi / 2) * (Real.pi / 2) := by field_simp
  set r := (Φ 1 - Φ 0) / (Real.pi / 2)
  have w : ∀ η, Won η (Φ 1 + (-n : ℤ) * (Real.pi / 2)) = Won η (Φ 1) := fun η => Won_int _ _ _
  push_cast at w
  rcases le_total (n * (Real.pi / 2)) (Φ 1 - Φ 0) with h1 | h1
  · refine ⟨Φ 0, Φ 1 - Φ 0 - n * (Real.pi / 2), by linarith, by nlinarith, ?_⟩
    rintro η z ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · right; rw [show Φ 0 + (Φ 1 - Φ 0 - n * (Real.pi / 2)) = Φ 1 + -n * (Real.pi / 2) by ring, w]
      exact hi
  · refine ⟨Φ 1 + -n * (Real.pi / 2), Φ 0 - Φ 1 + n * (Real.pi / 2), by linarith, by nlinarith, ?_⟩
    rintro η z ⟨i, hi⟩
    fin_cases i
    · right; rw [show Φ 1 + -n * (Real.pi / 2) + (Φ 0 - Φ 1 + n * (Real.pi / 2)) = Φ 0 by ring]
      exact hi
    · left; rw [w]; exact hi

/-! ### The arcs in terms of the cosine -/

lemma mem_Bt {η φ τ : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ Real.pi / 2) :
    (τ : C) ∈ Bt η φ ↔ Real.cos η < |Real.cos (τ - φ)| := by
  have hπ := Real.pi_pos
  have ab : ∀ (x : ℝ) (n : ℤ), |Real.cos (x + n * Real.pi)| = |Real.cos x| := by
    intro x n
    rw [Real.cos_add_int_mul_pi, abs_mul, abs_zpow]; simp
  obtain ⟨s, h2, h3, h4⟩ := rep (φ - Real.pi / 2) (τ : C)
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff Real.pi (x := τ - s)).1 (by
      rw [AddCircle.coe_sub, h4, sub_self])
  rw [zsmul_eq_mul] at hn
  have e : |Real.cos (τ - φ)| = Real.cos (s - φ) := by
    rw [show τ - φ = (s - φ) + n * Real.pi by linarith, ab, abs_of_nonneg]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  rw [e, ← h4]
  constructor
  · rintro ⟨u, ⟨h5, h6⟩, h7⟩
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff Real.pi (x := u - s)).1 (by
      have h7 : (u : C) = s := h7
      rw [AddCircle.coe_sub, h7, sub_self])
    rw [zsmul_eq_mul] at hm
    have : Real.cos (s - φ) = |Real.cos (u - φ)| := by
      rw [show u - φ = (s - φ) + m * Real.pi by linarith, ab, abs_of_nonneg]
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [this, ← Real.cos_abs (u - φ)]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
  · intro h
    have : |s - φ| < η := by
      by_contra hc
      push Not at hc
      have := Real.cos_le_cos_of_nonneg_of_le_pi h0
        (abs_le.2 ⟨by linarith, by linarith⟩ : |s - φ| ≤ Real.pi) hc
      rw [Real.cos_abs] at this; linarith
    rw [abs_lt] at this
    exact ⟨s, ⟨by linarith, by linarith⟩, rfl⟩

end SharedWinner
