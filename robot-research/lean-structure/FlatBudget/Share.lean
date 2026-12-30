import SharedWinner.Share

/-!
# The share of one ray: the bounds of math-model 013

`LS a B U`: the directions at which `a` wins one of the bases `B i` (is strictly the strongest) and is
beaten by one of the rays `U k`.  All `B i`, `U k` are orthogonal to `a`.

* `ls_split`: the bound `U(k)` of the text, for any number of bases and rays, at any height `q`.
* `ls_one`: **one ray** blocks at most half of the winning region (013, "One extra blocker").
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace FlatBudget

open TriangleRules (E)
open StarBases PatternRule Polygon Mates SharedWinner TakeOver

/-! ### Half of the winning region -/

lemma isOpen_Bt (η φ : ℝ) : IsOpen (Bt η φ) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

lemma mem_Bt_add (η φ t : ℝ) (z : C) : z + (t : C) ∈ Bt η (φ + t) ↔ z ∈ Bt η φ := by
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, h3⟩
    refine ⟨s - t, ⟨by linarith, by linarith⟩, ?_⟩
    have h3 : (s : C) = z + t := h3
    show ((s - t : ℝ) : C) = z
    rw [AddCircle.coe_sub, h3]; abel
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    exact ⟨s + t, ⟨by linarith, by linarith⟩, AddCircle.coe_add _ _ _⟩

lemma Bt_disjoint {η : ℝ} (h1 : η ≤ Real.pi / 4) (φ : ℝ) :
    Disjoint (Bt η φ) (Bt η (φ + Real.pi / 2)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨s, ⟨h2, h3⟩, rfl⟩ h
  have h4 := h
  rw [← Bt_pi, show φ + Real.pi / 2 + Real.pi = φ + Real.pi / 2 + (1:ℤ) * Real.pi by simp] at h4
  obtain ⟨u, ⟨h5, h6⟩, h7⟩ := h
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff Real.pi (x := u - s)).1 (by
    have h7 : (u : C) = s := h7
    rw [AddCircle.coe_sub, h7, sub_self])
  rw [zsmul_eq_mul] at hm
  have hπ := Real.pi_pos
  have a1 : (0:ℝ) < m * Real.pi := by rw [hm]; linarith
  have a2 : (m:ℝ) * Real.pi < 1 * Real.pi := by rw [hm]; linarith
  have b1 : (0:ℝ) < m := by exact pos_of_mul_pos_left a1 hπ.le
  have b2 : (m:ℝ) < 1 := lt_of_mul_lt_mul_right a2 hπ.le
  have b1' : (0:ℤ) < m := by exact_mod_cast b1
  have b2' : m < (1:ℤ) := by exact_mod_cast b2
  omega

/-- **One arc meets at most half of the winning region**, which has period `π/2`. -/
lemma good_half {ι κ : Type*} [Fintype ι] [Fintype κ] [Unique κ] {η : ℝ}
    (h1 : η ≤ Real.pi / 4) (Φ : ι → ℝ) (Θ : κ → ℝ) :
    volume.real (Good η Φ Θ) ≤ (Fintype.card ι / 2 : ℝ) * (Real.pi - 4 * η) := by
  set A : Set C := {z | ∃ i, z ∈ Won η (Φ i)} with hA
  set θ := Θ default
  have e : Good η Φ Θ = A ∩ Bt η θ := by
    ext z; constructor
    · rintro ⟨h, k, hk⟩; rw [Unique.eq_default k] at hk; exact ⟨h, hk⟩
    · rintro ⟨h, hk⟩; exact ⟨h, default, hk⟩
  have inv : ∀ z : C, z + ((Real.pi / 2 : ℝ) : C) ∈ A ↔ z ∈ A := by
    intro z
    refine exists_congr fun i => ?_
    rw [← Won_half η (Φ i)]
    show (_ ∧ _) ↔ z ∈ Won η (Φ i + Real.pi / 2)
    rw [mem_Bt_add, mem_Bt_add, Won_half]; rfl
  have shift : volume.real (A ∩ Bt η (θ + Real.pi / 2)) = volume.real (A ∩ Bt η θ) := by
    have := measure_preimage_add_right (volume : Measure C) ((Real.pi / 2 : ℝ) : C)
      (A ∩ Bt η (θ + Real.pi / 2))
    unfold Measure.real; rw [← this]; congr 2; ext z
    simp only [mem_preimage, mem_inter_iff, inv, mem_Bt_add]
  have hd : Disjoint (A ∩ Bt η θ) (A ∩ Bt η (θ + Real.pi / 2)) :=
    (Bt_disjoint h1 θ).mono inter_subset_right inter_subset_right
  have hc : A ⊆ ⋃ k ∈ (Finset.univ : Finset ι), Won η (Φ k) := by
    rintro z ⟨k, hk⟩; simpa using ⟨k, hk⟩
  have vA : volume.real A ≤ Fintype.card ι * (Real.pi - 4 * η) := by
    refine (measureReal_mono hc (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    exact (Finset.sum_le_sum fun k _ => vol_Won h1 _).trans_eq (by simp [mul_sub])
  -- `A` need not be measurable: cut it with the open arc
  have cut := measureReal_inter_add_sdiff (μ := (volume : Measure C)) (s := A) (isOpen_Bt η θ).measurableSet
  have sub : volume.real (A ∩ Bt η (θ + Real.pi / 2)) ≤ volume.real (A \ Bt η θ) :=
    measureReal_mono fun z hz => ⟨hz.1, fun h => disjoint_left.1 (Bt_disjoint h1 θ) h hz.2⟩
  rw [e]; linarith

/-! ### The integral with any two factors -/

variable {a b c : E}

/-- As `SharedWinner.loss_split`, with any factors. -/
lemma loss_factors {ι κ : Type*} [Fintype ι] [Fintype κ] (h : Frame a b c) (Φ : ι → ℝ) (Θ : κ → ℝ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (H : ∀ η, 0 ≤ η → η ≤ Real.pi / 4 → volume.real (Good η Φ Θ) ≤ A * (Real.pi - 4 * η) ∧
      volume.real (Good η Φ Θ) ≤ B * (2 * η))
    {q : ℝ} (h1 : z1 ≤ q) (h2 : q ≤ z2) :
    Real.pi * dir.real (Loss a b c Φ Θ) ≤
      A * (Real.pi * q - 4 * F q - 2 * Real.pi / 3) + B * (-2 * F q) := by
  have hπ := Real.pi_pos
  have p1 := z1_pos
  have s1 := z1_sq
  have s2 := z2_sq
  have hq : 0 < q := p1.trans_le h1
  have q2 : 2 * q ^ 2 ≤ 1 := by nlinarith
  have := share_le h Φ Θ (n := 2) ![z1, q] ![q, z2]
    ![fun z => A * Real.pi + (-4 * A : ℝ) * eta z,
      fun z => 0 + (2 * B : ℝ) * eta z] ?_ ?_ ?_ ?_
  · refine this.trans_eq ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [integral_eta p1 h1 q2, integral_eta hq h2 (by linarith), F_z1, F_z2]; ring
  · intro i; fin_cases i <;> simpa
  · intro i
    fin_cases i
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_eta p1))
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_eta hq))
  · intro i
    fin_cases i
    · intro z (hz : z ∈ Icc z1 q)
      have := eta_le (p1.trans_le hz.1) (by nlinarith [hz.1])
      show (0:ℝ) ≤ A * Real.pi + (-4 * A : ℝ) * eta z
      have : (0:ℝ) ≤ A * (Real.pi - 4 * eta z) := mul_nonneg hA (by linarith)
      linarith
    · intro z (hz : z ∈ Icc q z2)
      have := eta_nonneg (hq.trans_le hz.1)
      show (0:ℝ) ≤ 0 + (2 * B : ℝ) * eta z
      positivity
  · intro z z0 h3 h4
    obtain ⟨g2, g1⟩ := H _ (eta_nonneg z0) (eta_le z0 h3.le)
    rcases le_total z q with h5 | h5
    · exact ⟨0, ⟨z1_le z0 h3, h5⟩, g2.trans_eq (by simp; ring)⟩
    · exact ⟨1, ⟨h5, le_z2 z0 h4⟩, g1.trans_eq (by simp; ring)⟩

/-! ### From rays to angles -/

/-- `a` wins one of the bases `a, B i` and is beaten by one of the `U k`. -/
def LS {ι κ : Type*} (a : E) (B : ι → E × E) (U : κ → E) : Set E :=
  {p | (∃ i, share p (B i).1 < share p a ∧ share p (B i).2 < share p a) ∧
    ∃ k, share p a < share p (U k)}

/-- `B i` together with `a` is a base, for each `i`, and each `U k` is orthogonal to `a`. -/
structure Around {ι κ : Type*} (a : E) (B : ι → E × E) (U : κ → E) : Prop where
  ne : a ≠ 0
  ne1 : ∀ i, (B i).1 ≠ 0
  ne2 : ∀ i, (B i).2 ≠ 0
  a1 : ∀ i, ⟪a, (B i).1⟫_ℝ = 0
  a2 : ∀ i, ⟪a, (B i).2⟫_ℝ = 0
  orth : ∀ i, ⟪(B i).1, (B i).2⟫_ℝ = 0
  neU : ∀ k, U k ≠ 0
  aU : ∀ k, ⟪a, U k⟫_ℝ = 0

lemma exists_angle (h : Frame a b c) {w : E} (hw : ‖w‖ = 1) (aw : ⟪a, w⟫_ℝ = 0) :
    ∃ t : ℝ, ∀ p : E, ⟪p, w⟫_ℝ = ⟪p, at' b c t⟫_ℝ := by
  have e : ∀ p : E, ⟪p, w⟫_ℝ = ⟪p, b⟫_ℝ * ⟪w, b⟫_ℝ + ⟪p, c⟫_ℝ * ⟪w, c⟫_ℝ := by
    intro p
    have := norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p w
    rw [this, real_inner_comm a w, aw]; ring
  have s := h.norm_sq w
  rw [hw, real_inner_comm a w, aw] at s
  set z : ℂ := ⟨⟪w, b⟫_ℝ, ⟪w, c⟫_ℝ⟩
  have nz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]; linarith
  refine ⟨Complex.arg z, fun p => ?_⟩
  have h1 : ⟪w, b⟫_ℝ = Real.cos z.arg := by
    have := Complex.norm_mul_cos_arg z; rw [nz, one_mul] at this; exact this.symm
  have h2 : ⟪w, c⟫_ℝ = Real.sin z.arg := by
    have := Complex.norm_mul_sin_arg z; rw [nz, one_mul] at this; exact this.symm
  rw [e, inner_at, h1, h2]; ring

lemma ls_sub {ι κ : Type*} [Nonempty ι] {a : E} {B : ι → E × E} {U : κ → E} (h : Around a B U) :
    ∃ (a' b c : E) (Φ : ι → ℝ) (Θ : κ → ℝ), Frame a' b c ∧ LS a B U ⊆ Loss a' b c Φ Θ := by
  have i0 := Classical.arbitrary ι
  have fr : ∀ i, Frame (un a) (un (B i).1) (un (B i).2) := fun i =>
    ⟨norm_un h.ne, norm_un (h.ne1 i), norm_un (h.ne2 i), inner_un (h.a1 i), inner_un (h.a2 i),
      inner_un (h.orth i)⟩
  choose Φ hΦ using fun i => exists_angle (fr i0) (norm_un (h.ne1 i)) (inner_un (h.a1 i))
  choose Θ hΘ using fun k => exists_angle (fr i0) (norm_un (h.neU k)) (inner_un (h.aU k))
  refine ⟨_, _, _, Φ, Θ, fr i0, ?_⟩
  rintro p ⟨⟨i, h1, h2⟩, k, h3⟩
  rw [share_un, share_un (v := a)] at h1 h2
  rw [share_un, share_un (v := U k)] at h3
  refine ⟨⟨i, by rwa [← hΦ], ?_⟩, k, by rwa [← hΘ]⟩
  have s1 := (fr i).norm_sq p
  have s2 := ((fr i0).turn (Φ i)).norm_sq p
  have e := hΦ i p
  rw [← e] at s2
  linarith

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] {B : ι → E × E} {U : κ → E}

/-- **The bound `U(k)`** in the form of a tangent: any number of bases and of rays. -/
theorem ls_split (h : Around a B U) {q : ℝ} (h1 : z1 ≤ q) (h2 : q ≤ z2) :
    Real.pi * dir.real (LS a B U) ≤
      Fintype.card ι * (Real.pi * q - 4 * F q - 2 * Real.pi / 3) + Fintype.card κ * (-2 * F q) := by
  obtain ⟨a', b, c, Φ, Θ, fr, hs⟩ := ls_sub h
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hs) Real.pi_pos.le).trans ?_
  exact loss_factors fr Φ Θ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (fun η e0 e1 => (good_simple e0 e1 Φ Θ).symm) h1 h2

/-- **One ray**: at most half of the winning region. -/
theorem ls_one [Unique κ] (h : Around a B U) {q : ℝ} (h1 : z1 ≤ q) (h2 : q ≤ z2) :
    Real.pi * dir.real (LS a B U) ≤
      (Fintype.card ι / 2 : ℝ) * (Real.pi * q - 4 * F q - 2 * Real.pi / 3) + 1 * (-2 * F q) := by
  obtain ⟨a', b, c, Φ, Θ, fr, hs⟩ := ls_sub h
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hs) Real.pi_pos.le).trans ?_
  exact loss_factors fr Φ Θ (by positivity) zero_le_one
    (fun η e0 e1 => ⟨good_half e1 Φ Θ, by simpa using (good_simple e0 e1 Φ Θ).1⟩) h1 h2

/-! ### Numbers -/

lemma num_six : (-1861513193 / 10 ^ 11 : ℝ) < F (760/1161) ∧ F (760/1161) < -1861512989 / 10 ^ 11 := by
  have h1 : (52380973161 / 10 ^ 11 : ℝ) < Real.arctan (439/760) ∧ Real.arctan (439/760) < 52380973282 / 10 ^ 11 :=
    atan_bounds (l := 57763157894 / 10 ^ 11) (r := 57763157895 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  have h2 : (36150522202 / 10 ^ 11 : ℝ) < Real.arctan (439/1161) ∧ Real.arctan (439/1161) < 36150522323 / 10 ^ 11 :=
    atan_bounds (l := 37812230835 / 10 ^ 11) (r := 37812230836 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  obtain ⟨e1, e2⟩ := eta_rat (z := 760/1161) (s := 439/1161) (by norm_num) (by norm_num)
  rw [show (439/1161 / (760/1161) : ℝ) = 439/760 by norm_num] at e1
  rw [e2, e1]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma num_eight : (-752970038 / 10 ^ 11 : ℝ) < F (21614/31851) ∧ F (21614/31851) < -752969831 / 10 ^ 11 := by
  have h1 : (39270650782 / 10 ^ 11 : ℝ) < Real.arctan (8953/21614) ∧ Real.arctan (8953/21614) < 39270650903 / 10 ^ 11 :=
    atan_bounds (l := 41422226334 / 10 ^ 11) (r := 41422226335 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  have h2 : (27401924296 / 10 ^ 11 : ℝ) < Real.arctan (8953/31851) ∧ Real.arctan (8953/31851) < 27401924417 / 10 ^ 11 :=
    atan_bounds (l := 28109007566 / 10 ^ 11) (r := 28109007567 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  obtain ⟨e1, e2⟩ := eta_rat (z := 21614/31851) (s := 8953/31851) (by norm_num) (by norm_num)
  rw [show (8953/31851 / (21614/31851) : ℝ) = 8953/21614 by norm_num] at e1
  rw [e2, e1]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma q6 : z1 ≤ (760/1161 : ℝ) ∧ (760/1161 : ℝ) ≤ z2 := by
  have := z1_sq; have := z1_pos; have := z2_sq; have := z2_pos
  constructor <;> nlinarith

lemma q8 : z1 ≤ (21614/31851 : ℝ) ∧ (21614/31851 : ℝ) ≤ z2 := by
  have := z1_sq; have := z1_pos; have := z2_sq; have := z2_pos
  constructor <;> nlinarith

lemma q23 : z1 ≤ (2/3 : ℝ) ∧ (2/3 : ℝ) ≤ z2 := by
  have := z1_sq; have := z1_pos; have := z2_sq; have := z2_pos
  constructor <;> nlinarith

lemma of_pi {L r : ℝ} (h : Real.pi * L ≤ Real.pi * r) : L ≤ r := le_of_mul_le_mul_left h Real.pi_pos

/-- **One base, one ray**: `G(1/2) - G(1)/2 < 0.0155524`. -/
theorem one_one [Unique κ] (h : Around a B U) (hi : Fintype.card ι = 1) :
    dir.real (LS a B U) ≤ 155524 / 10 ^ 7 := by
  have := ls_one h q8.1 q8.2
  have n := num_eight
  have := Real.pi_gt_d20; have := Real.pi_lt_d20
  rw [hi] at *
  refine of_pi ?_
  norm_num at *; linarith

/-- **Two bases, one ray**: `(3 G(2/3) - 2 G(1))/2 < A + 2C` (013). -/
theorem two_one [Unique κ] (h : Around a B U) (hi : Fintype.card ι = 2) :
    dir.real (LS a B U) ≤ 234944 / 10 ^ 7 := by
  have := ls_one h q6.1 q6.2
  have n := num_six
  have := Real.pi_gt_d20; have := Real.pi_lt_d20
  rw [hi] at *
  refine of_pi ?_
  norm_num at *; linarith

/-- Two bases, two rays: `U(2) < 2A + 4C`. -/
theorem two_two (h : Around a B U) (hi : Fintype.card ι = 2) (hk : Fintype.card κ ≤ 2) :
    dir.real (LS a B U) ≤ 469888 / 10 ^ 7 := by
  have := ls_split h q6.1 q6.2
  have n := num_six
  have := Real.pi_gt_d20; have := Real.pi_lt_d20
  have hk' : (Fintype.card κ : ℝ) ≤ 2 := by exact_mod_cast hk
  rw [hi] at *
  refine of_pi ?_
  have := mul_nonneg (sub_nonneg.2 hk') (show 0 ≤ -2 * F (760/1161) by norm_num at n ⊢; linarith)
  norm_num at *; linarith

/-- Two bases, three rays: `U(3) < 3A + 3C`. -/
theorem two_three (h : Around a B U) (hi : Fintype.card ι = 2) (hk : Fintype.card κ ≤ 3) :
    dir.real (LS a B U) ≤ 585702 / 10 ^ 7 := by
  have := ls_split h q23.1 q23.2
  have n := num_q
  have := Real.pi_gt_d20; have := Real.pi_lt_d20
  have hk' : (Fintype.card κ : ℝ) ≤ 3 := by exact_mod_cast hk
  rw [hi] at *
  refine of_pi ?_
  have := mul_nonneg (sub_nonneg.2 hk') (show 0 ≤ -2 * F (2/3) by norm_num at n ⊢; linarith)
  norm_num at *; linarith

/-- Two bases, `k ≥ 4` rays: `U(k) ≤ kA`.  (The text uses that `U` is concave with `U(0) = 0`; here the
tangent at `k = 4` does it.) -/
theorem two_many (h : Around a B U) (hi : Fintype.card ι = 2) (hk : 4 ≤ Fintype.card κ) :
    dir.real (LS a B U) ≤ Fintype.card κ * (155524 / 10 ^ 7) := by
  have := ls_split h q8.1 q8.2
  have n := num_eight
  have := Real.pi_gt_d20; have := Real.pi_lt_d20
  have hk' : (4 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
  rw [hi] at *
  refine of_pi ?_
  generalize (Fintype.card κ : ℝ) = k at *
  norm_num at *
  have : 0 ≤ (k - 4) * (Real.pi * (155524 / 10 ^ 7) + 2 * F (21614/31851)) :=
    mul_nonneg (by linarith) (by norm_num; linarith)
  norm_num at this; linarith

/-- Three bases, at most two rays. -/
theorem three_two (h : Around a B U) (hi : Fintype.card ι = 3) (hk : Fintype.card κ ≤ 2) :
    dir.real (LS a B U) ≤ 586400 / 10 ^ 7 := by
  have := ls_split h q6.1 q6.2
  have n := num_six
  have := Real.pi_gt_d20; have := Real.pi_lt_d20
  have hk' : (Fintype.card κ : ℝ) ≤ 2 := by exact_mod_cast hk
  rw [hi] at *
  refine of_pi ?_
  have := mul_nonneg (sub_nonneg.2 hk') (show 0 ≤ -2 * F (760/1161) by norm_num at n ⊢; linarith)
  norm_num at *; linarith

/-- Three bases, at most three rays. -/
theorem three_three (h : Around a B U) (hi : Fintype.card ι = 3) (hk : Fintype.card κ ≤ 3) :
    dir.real (LS a B U) ≤ 704812 / 10 ^ 7 := by
  have := ls_split h q6.1 q6.2
  have n := num_six
  have := Real.pi_gt_d20; have := Real.pi_lt_d20
  have hk' : (Fintype.card κ : ℝ) ≤ 3 := by exact_mod_cast hk
  rw [hi] at *
  refine of_pi ?_
  have := mul_nonneg (sub_nonneg.2 hk') (show 0 ≤ -2 * F (760/1161) by norm_num at n ⊢; linarith)
  norm_num at *; linarith

/-- **Any number of bases**: `j` rays beat `a` for at most `0.045` each, however many bases `a` wins. -/
theorem any_two (h : Around a B U) (hk : Fintype.card κ ≤ 2) :
    dir.real (LS a B U) ≤ 900000 / 10 ^ 7 := by
  have := ls_split h le_rfl (by have := z1_sq; have := z1_pos; have := z2_sq; have := z2_pos; nlinarith)
  rw [F_z1] at this
  have p := Real.pi_pos
  have hk' : (Fintype.card κ : ℝ) ≤ 2 := by exact_mod_cast hk
  have z : (0.577 : ℝ) < z1 := by
    have := z1_sq; have := z1_pos; nlinarith
  refine of_pi (this.trans ?_)
  have e : Real.pi * z1 - 4 * (z1 * (Real.pi / 4) - Real.pi / 6) - 2 * Real.pi / 3 = 0 := by ring
  rw [e, mul_zero, zero_add]
  have : (Fintype.card κ : ℝ) * (-2 * (z1 * (Real.pi / 4) - Real.pi / 6)) ≤
      2 * (Real.pi * (1/3 - 0.577 / 2)) := by
    refine mul_le_mul hk' ?_ ?_ (by norm_num)
    · nlinarith
    · have : z1 ≤ 0.6 := by have := z1_sq; have := z1_pos; nlinarith
      nlinarith
  refine this.trans ?_
  norm_num; linarith

end FlatBudget
