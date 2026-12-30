import OneException.Count

/-!
# The case of equality: 30 rays (math-model 041b, section 3)
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree
open scoped InnerProductSpace

namespace OneException
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {h : V}

/-! ### Two orthogonal rays -/

/-- The unit vector of a ray. -/
noncomputable def un (x : V → E) (v : V) : E := ‖x v‖⁻¹ • x v

theorem un_norm (hx : IsRays x) (v : V) : ⟪un x v, un x v⟫_ℝ = 1 := by
  have := norm_ne_zero_iff.2 (hx.ne_zero v)
  unfold un
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp

theorem un_orth {v w : V} (e : ⟪x v, x w⟫_ℝ = 0) : ⟪un x v, un x w⟫_ℝ = 0 := by
  unfold un; rw [real_inner_smul_left, real_inner_smul_right, e]; simp

theorem cosSq_un (v : V) : cosSq x h v = ⟪un x h, un x v⟫_ℝ ^ 2 := by
  unfold un cosSq
  rw [real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv]
  rw [mul_inv, ← inv_pow, ← inv_pow]; ring

theorem rest_sq (hx : IsRays x) {v w : V} (e : ⟪x v, x w⟫_ℝ = 0) :
    ⟪un x h - ⟪un x h, un x v⟫_ℝ • un x v - ⟪un x h, un x w⟫_ℝ • un x w,
      un x h - ⟪un x h, un x v⟫_ℝ • un x v - ⟪un x h, un x w⟫_ℝ • un x w⟫_ℝ = 1 - cosSq x h v - cosSq x h w := by
  have e' := un_orth e
  have e'' : ⟪un x w, un x v⟫_ℝ = 0 := by rw [real_inner_comm]; exact e'
  rw [cosSq_un, cosSq_un]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, un_norm hx, e', e'',
    real_inner_comm (un x h) (un x v), real_inner_comm (un x h) (un x w)]
  ring

theorem bessel (hx : IsRays x) {v w : V} (e : ⟪x v, x w⟫_ℝ = 0) : cosSq x h v + cosSq x h w ≤ 1 := by
  have := real_inner_self_nonneg (x := un x h - ⟪un x h, un x v⟫_ℝ • un x v - ⟪un x h, un x w⟫_ℝ • un x w)
  rw [rest_sq hx e] at this; linarith

/-- The ray nearest to `h` among the rays orthogonal to `q` is unique. -/
theorem proj_unique (hx : IsRays x) {q v w : V} (hq : q ≠ h) (ev : ⟪x q, x v⟫_ℝ = 0) (ew : ⟪x q, x w⟫_ℝ = 0)
    (hv : cosSq x h v = 1 - cosSq x h q) (hw : cosSq x h w = 1 - cosSq x h q) : v = w := by
  have h1 := rest_sq (h := h) hx ev
  have h2 := rest_sq (h := h) hx ew
  rw [hv, sub_self, inner_self_eq_zero] at h1
  rw [hw, sub_self, inner_self_eq_zero] at h2
  have h3 : ⟪un x h, un x v⟫_ℝ • un x v = ⟪un x h, un x w⟫_ℝ • un x w := by
    rw [← sub_eq_zero.1 h1, ← sub_eq_zero.1 h2]
  have h4 : ⟪un x h, un x w⟫_ℝ ≠ 0 := fun e => by
    have h5 := cosSq_lt_one (h := h) hx hq
    rw [cosSq_un w, e] at hw; norm_num at hw; linarith
  by_contra n
  have nw := norm_ne_zero_iff.2 (hx.ne_zero w)
  generalize ⟪un x h, un x w⟫_ℝ = β at h3 h4
  generalize ⟪un x h, un x v⟫_ℝ = α at h3
  refine hx.not_parallel v w n (‖x w‖ * β⁻¹ * α * ‖x v‖⁻¹) ?_
  have h6 : x w = (‖x w‖ * β⁻¹) • β • un x w := by
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ h4, mul_one]
    unfold un; rw [smul_smul, mul_inv_cancel₀ nw, one_smul]
  calc x w = (‖x w‖ * β⁻¹) • β • un x w := h6
    _ = (‖x w‖ * β⁻¹) • α • un x v := by rw [h3]
    _ = _ := by unfold un; simp only [smul_smul, mul_assoc]

/-! ### Section 3 -/

namespace Indep
variable (S : Indep x T h)
include S

omit S in
theorem Q_ne {q : V} (hq : q ∈ sideQ T h) : q ≠ h := fun e => by
  obtain ⟨⟨A, hA, h1⟩, -⟩ := mem_Q.1 hq
  exact (mem_unmarked.1 (free_unmarked (Y_sub hA))).2 (e ▸ h1)

/-- `|Q| = t - 1` and equation (5). -/
theorem five (hn : (Partial.raysOf T).card ≤ 30) : (sideQ T h).card + 1 = (marked T h).card ∧
    ∑ q ∈ sideQ T h, (1 - cosSq x h q) + ∑ p ∈ sideP T h, cosSq x h p = 1 := by
  obtain ⟨-, -, -, h1, h2, -, -⟩ := S.numbers hn
  obtain ⟨e1, e2⟩ := S.frame closed_self
  rw [Z_T, Y_T, marked_Z] at e1 e2
  change ((sideP T h).card : ℝ) - (sideQ T h).card + _ = _ at e1
  change ∑ p ∈ sideP T h, _ - ∑ q ∈ sideQ T h, _ + _ = _ at e2
  rw [h1, h2] at e1
  rw [h2] at e2
  push_cast at e1 e2
  constructor
  · have : ((sideQ T h).card : ℝ) + 1 = (marked T h).card := by linarith
    exact_mod_cast this
  · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; linarith

theorem Q_le (hn : (Partial.raysOf T).card ≤ 30) : ∑ q ∈ sideQ T h, (1 - cosSq x h q) ≤ 1 := by
  have := (S.five hn).2
  have : 0 ≤ ∑ p ∈ sideP T h, cosSq x h p := Finset.sum_nonneg fun _ _ => cosSq_nonneg _
  linarith

theorem Q_pos {q : V} (hq : q ∈ sideQ T h) : 0 < 1 - cosSq x h q := sub_pos.2 (cosSq_lt_one S.rays (Q_ne hq))

theorem Q_two (hn : (Partial.raysOf T).card ≤ 30) : 2 ≤ (sideQ T h).card := by
  have := (S.five hn).1
  obtain ⟨-, -, -, -, h2, h3, h4⟩ := S.numbers hn
  omega

theorem Q_active (hn : (Partial.raysOf T).card ≤ 30) {q : V} (hq : q ∈ sideQ T h) : ⟪x h, x q⟫_ℝ ≠ 0 := fun e => by
  obtain ⟨r, hr, n⟩ := Finset.exists_mem_ne (S.Q_two hn) q
  have h1 : ∑ q ∈ ({q, r} : Finset V), (1 - cosSq x h q) ≤ ∑ q ∈ sideQ T h, (1 - cosSq x h q) :=
    Finset.sum_le_sum_of_subset_of_nonneg (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
      fun z hz _ => (S.Q_pos hz).le
  rw [Finset.sum_pair n.symm, (cosSq_eq_zero S.rays).2 e] at h1
  have := S.Q_le hn
  have := S.Q_pos hr
  linarith

theorem Q_nonorth (hn : (Partial.raysOf T).card ≤ 30) (h3 : 3 ≤ (sideQ T h).card) {q r : V} (hq : q ∈ sideQ T h)
    (hr : r ∈ sideQ T h) : ⟪x q, x r⟫_ℝ ≠ 0 := fun e => by
  have n : q ≠ r := fun e' => by subst e'; exact S.rays.ne_zero q (inner_self_eq_zero.1 e)
  obtain ⟨s, hs⟩ := Finset.card_pos.1 (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨n.symm, hr⟩), Finset.card_erase_of_mem hq]; omega :
    0 < (((sideQ T h).erase q).erase r).card)
  simp only [Finset.mem_erase] at hs
  have h1 : ∑ q ∈ ({q, r, s} : Finset V), (1 - cosSq x h q) ≤ ∑ q ∈ sideQ T h, (1 - cosSq x h q) :=
    Finset.sum_le_sum_of_subset_of_nonneg (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> tauto)
      fun z hz _ => (S.Q_pos hz).le
  rw [Finset.sum_insert (by simp [n, hs.2.1.symm]), Finset.sum_pair hs.1.symm] at h1
  have := S.Q_le hn
  have := S.Q_pos hs.2.2
  have := bessel (h := h) S.rays e
  linarith

/-- A union of components with an edge contains a base of `Y`. -/
theorem Y_nonempty {K : Finset (Finset V)} (hK : Closed T K h) {A B : Finset V} (hA : A ∈ K) (hB : B ∈ T)
    (e : (ordGraph h).Adj A B) : (sideY T h ∩ K).Nonempty := by
  by_cases h1 : A ∈ free T h
  · exact ⟨A, Finset.mem_inter.2 ⟨mem_Y.2 ⟨h1, B, hB, e⟩, hA⟩⟩
  · exact ⟨B, Finset.mem_inter.2 ⟨S.Z_nbr (mem_Z.2 ⟨hK.1 hA, h1⟩) hB e, hK.2 A hA B hB e⟩⟩

/-- Only one nontrivial component. -/
theorem one_component (hn : (Partial.raysOf T).card ≤ 30) {K : Finset (Finset V)} (hK : Closed T K h)
    {A B : Finset V} (hA : A ∈ K) (hB : B ∈ T) (e : (ordGraph h).Adj A B) {A' B' : Finset V} (hA' : A' ∈ T) (hB' : B' ∈ T)
    (e' : (ordGraph h).Adj A' B') : A' ∈ K := by
  by_contra hno
  have hK' : Closed T (T \ K) h := ⟨Finset.sdiff_subset, fun C hC D hD e => Finset.mem_sdiff.2 ⟨hD, fun h1 =>
    (Finset.mem_sdiff.1 hC).2 (hK.2 D h1 C (Finset.mem_sdiff.1 hC).1 e.symm)⟩⟩
  have c1 := S.P_card hK (S.Y_nonempty hK hA hB e)
  have c2 := S.P_card hK' (S.Y_nonempty hK' (Finset.mem_sdiff.2 ⟨hA', hno⟩) hB' e')
  obtain ⟨-, -, -, h1, h2, -, -⟩ := S.numbers hn
  have part : ∀ F ⊆ T, (F ∩ K).card + (F ∩ (T \ K)).card = F.card := fun F hF => by
    have : F ∩ (T \ K) = F \ K := by ext C; simp only [Finset.mem_inter, Finset.mem_sdiff]; exact ⟨fun H => ⟨H.1, H.2.2⟩, fun H => ⟨H.1, hF H.1, H.2⟩⟩
    rw [this]; exact Finset.card_inter_add_card_sdiff _ _
  have p1 := part (sideZ T h) Finset.sdiff_subset
  have p2 := part (sideY T h) fun C hC => (mem_free.1 (Y_sub hC)).1
  have sub : ∀ L, Closed T L h → (Partial.raysOf (sideZ T h ∩ L)).erase h \ Partial.raysOf (sideY T h ∩ L) ⊆ sideP T h := fun L hL v hv => by
    simp only [Finset.mem_sdiff, Finset.mem_erase, mem_rays, Finset.mem_inter] at hv
    obtain ⟨⟨n, C, ⟨hC, hCL⟩, hvC⟩, h3⟩ := hv
    refine mem_P.2 ⟨n, ⟨C, hC, hvC⟩, fun D hD hvD => h3 ⟨D, ⟨hD, hL.2 C hCL D (mem_free.1 (Y_sub hD)).1 ⟨fun e => ?_, v, n, hvC, hvD⟩⟩, hvD⟩⟩
    exact (mem_Z.1 hC).2 (e ▸ Y_sub hD)
  have h3 := Finset.card_le_card (Finset.union_subset (sub K hK) (sub _ hK'))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun v hv hv' => by
    simp only [Finset.mem_sdiff, Finset.mem_erase, mem_rays, Finset.mem_inter] at hv hv'
    obtain ⟨⟨n, C, ⟨hC, hCL⟩, hvC⟩, -⟩ := hv
    obtain ⟨⟨-, D, ⟨hD, hDL⟩, hvD⟩, -⟩ := hv'
    exact n (S.Z_away C hC D hD (fun e => hDL.2 (e ▸ hCL)) v hvC hvD))] at h3
  omega

end Indep

theorem equalityCase : EqualityCase := fun x T h S => by
  have I := S.toIndep
  obtain ⟨-, -, h1, h2, -, -, -⟩ := I.numbers S.card
  refine ⟨h1, h2, (I.five S.card).1, (I.five S.card).2, fun q hq => I.Q_active S.card hq,
    fun h3 q hq r hr => I.Q_nonorth S.card h3 hq hr, fun K hK h3 h4 ⟨A, hA⟩ B hB ⟨C, hC, e⟩ => ?_⟩
  obtain ⟨D, hD, e'⟩ := h3 A hA
  exact I.one_component S.card ⟨hK, h4⟩ hA hD e' hB hC e

end OneException
