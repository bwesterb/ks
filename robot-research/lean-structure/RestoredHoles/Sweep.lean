import RestoredHoles.Restore

/-!
# The neighbours of a covered ray in circular order
-/

open MeasureTheory Finset TriangleRules FrameCover SeventyTwo HoleLimits
open scoped InnerProductSpace ENNReal
open Classical
namespace RestoredHoles

variable {V : Type} [Fintype V] {x : V → E}

/-- **The neighbours of `v` in order**: `nb 0, …, nb (d-1)` at the angles `0 = τ 0 < … < τ (d-1) < π`, and `nb κ` at 90°: the two mates of a base
are `nb 0` and `nb κ`. -/
structure Seq (x : V → E) (v : V) (d κ : ℕ) (nb : ℕ → V) (τ : ℕ → ℝ) (f g h : E) : Prop where
  axis : Axis (x v) f g h
  pos : 0 < κ ∧ κ < d
  t0 : τ 0 = 0
  tk : τ κ = Real.pi / 2
  td : τ d = Real.pi
  step : ∀ i < d, τ i < τ (i + 1)
  adj : ∀ i ≤ d, (orthGraph x).Adj v (nb i)
  pos_at : ∀ i < d, ∃ r : ℝ, r ≠ 0 ∧ x (nb i) = r • pt f g (τ i)
  last : nb d = nb 0
  surj : ∀ w, (orthGraph x).Adj v w → ∃ i < d, nb i = w
  card : deg x v = d

namespace Seq
variable {v : V} {d κ : ℕ} {nb : ℕ → V} {τ : ℕ → ℝ} {f g h : E}

theorem mono (S : Seq x v d κ nb τ f g h) {i j : ℕ} (ij : i < j) (jd : j ≤ d) : τ i < τ j := by
  induction j, ij using Nat.le_induction with
  | base => exact S.step i jd
  | succ j hj ih => exact (ih (by omega)).trans (S.step j jd)

theorem mono' (S : Seq x v d κ nb τ f g h) {i j : ℕ} (ij : i ≤ j) (jd : j ≤ d) : τ i ≤ τ j := by
  rcases ij.eq_or_lt with rfl | h
  exacts [le_rfl, (S.mono h jd).le]

theorem image (S : Seq x v d κ nb τ f g h) : (range d).image nb = (orthGraph x).neighborFinset v := by
  ext w; simp only [mem_image, mem_range, SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨i, hi, e⟩ => e ▸ S.adj i hi.le, fun k => (S.surj w k)⟩

theorem inj (S : Seq x v d κ nb τ f g h) : Set.InjOn nb (range d) := by
  rw [← card_image_iff, S.image, SimpleGraph.card_neighborFinset_eq_degree, card_range]; exact S.card

theorem inj' (S : Seq x v d κ nb τ f g h) {i j : ℕ} (hi : i < d) (hj : j < d) (e : nb i = nb j) : i = j :=
  S.inj (mem_coe.2 (mem_range.2 hi)) (mem_coe.2 (mem_range.2 hj)) e

/-- Sums over the neighbours. -/
theorem sum_nb (S : Seq x v d κ nb τ f g h) {M : Type} [AddCommMonoid M] (Ψ : V → M) :
    ∑ w ∈ (orthGraph x).neighborFinset v, Ψ w = ∑ j ∈ range d, Ψ (nb j) := by
  rw [← S.image, sum_image S.inj]

/-- The chance to erase a ray is at most the sum of `U` over its gaps. -/
theorem erase (S : Seq x v d κ nb τ f g h) {U : ℝ → ℝ} (T : LossTable U) {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) :
    μ (Er x v) ≤ ENNReal.ofReal (∑ i ∈ range d, U (τ (i + 1) - τ i)) := by
  have hp := Real.pi_pos
  set B : Finset ℝ := (range d).image τ
  set Φ : Finset Cir := B.image (fun β : ℝ => (β : Cir)) with hΦ
  have hEr : Er x v = ErB (x v) f g B := by
    have key : ∀ e, ∀ i < d, (Beats (coo e (x (nb i))) (coo e (x v)) ↔ Beats (coo e (pt f g (τ i))) (coo e (x v))) := by
      intro e i hi
      obtain ⟨r, r0, e'⟩ := S.pos_at i hi
      rw [e', coo_smul, beats_smul r0]
    ext e; simp only [Er, ErB, Set.mem_ofPred_eq, B, mem_image, mem_range]
    constructor
    · rintro ⟨w, hw, hb⟩
      obtain ⟨i, hi, rfl⟩ := S.surj w hw
      exact ⟨_, ⟨i, hi, rfl⟩, (key e i hi).1 hb⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, hb⟩
      exact ⟨_, S.adj i hi.le, (key e i hi).2 hb⟩
  obtain ⟨gp, hgp⟩ := exists_gaps Φ
  have h1 := erase_le hμ S.axis B (gp := gp) fun φ hφ => ⟨(hgp φ hφ).1, (hgp φ hφ).2.2.2⟩
  rw [← hEr] at h1
  have hU : ∀ φ ∈ Φ, 0 ≤ U (gp φ) := fun φ hφ => by
    have a := T.mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (hgp φ hφ).1.le) (hgp φ hφ).1.le
    have b := T.bound 0 le_rfl
    have c : Q 0 = 0 := by
      have h0 : ∫ p, min 0 (ell fun i => p i) ∂TenBases.ballMeasure = 0 := by
        rw [integral_eq_zero_of_ae]
        filter_upwards [ae_gen] with p hp using min_eq_left (ell_nonneg hp)
      rw [Q_eq, h0, zero_div]
    linarith
  have h2 : ∑ φ ∈ Φ, ENNReal.ofReal (Q (gp φ)) ≤ ENNReal.ofReal (∑ φ ∈ Φ, U (gp φ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg hU]
    exact sum_le_sum fun φ hφ => ENNReal.ofReal_le_ofReal (T.bound _ (hgp φ hφ).1.le)
  refine h1.trans (h2.trans (ENNReal.ofReal_le_ofReal ?_))
  let c : ℕ → Cir := fun i => (τ i : Cir)
  have ci : Set.InjOn c (range d) := by
    intro i hi j hj e
    have hi := mem_range.1 (mem_coe.1 hi); have hj := mem_range.1 (mem_coe.1 hj)
    have b : ∀ i < d, 0 ≤ τ i ∧ τ i < Real.pi := fun i hi => ⟨S.t0 ▸ S.mono' (Nat.zero_le i) hi.le, S.td ▸ S.mono hi le_rfl⟩
    have := eq_of_coe e (by rw [abs_lt]; constructor <;> linarith [(b i hi).1, (b i hi).2, (b j hj).1, (b j hj).2])
    rcases lt_trichotomy i j with k | k | k
    · exact absurd this (S.mono k hj.le).ne
    · exact k
    · exact absurd this (S.mono k hi.le).ne'
  have e1 : Φ = (range d).image c := by rw [hΦ, image_image]; rfl
  have mc : ∀ i ≤ d, c i ∈ Φ := fun i hi => by
    rw [e1]
    rcases hi.eq_or_lt with rfl | h
    · refine mem_image.2 ⟨0, mem_range.2 (S.pos.1.trans S.pos.2), ?_⟩
      change ((τ 0 : ℝ) : Cir) = ((τ _ : ℝ) : Cir)
      rw [S.t0, S.td, AddCircle.coe_period]; rfl
    · exact mem_image_of_mem _ (mem_range.2 h)
  have cd : c d = c 0 := by
    change ((τ _ : ℝ) : Cir) = ((τ 0 : ℝ) : Cir)
    rw [S.t0, S.td, AddCircle.coe_period]; rfl
  have e2 : ∑ φ ∈ Φ, U (gp φ) = ∑ i ∈ range d, U (gp (c (i + 1))) := by
    rw [e1, sum_image ci]
    have a := sum_range_succ (fun i => U (gp (c i))) d
    have b := sum_range_succ' (fun i => U (gp (c i))) d
    rw [cd] at a; linarith
  rw [e2]
  refine sum_le_sum fun i hi => ?_
  have hi := mem_range.1 hi
  have st := S.step i hi
  have b1 : 0 ≤ τ i := S.t0 ▸ S.mono' (Nat.zero_le i) hi.le
  have b2 : τ (i + 1) ≤ Real.pi := S.td ▸ S.mono' hi le_rfl
  have r1 : rep (c (i + 1) - c i) = τ (i + 1) - τ i := by
    have m := rep_mem (c (i + 1) - c i)
    refine eq_of_coe ((coe_rep _).trans (AddCircle.coe_sub _ _ _).symm) ?_
    rw [abs_lt]; constructor <;> linarith
  have g1 := hgp (c (i + 1)) (mc _ hi)
  refine T.mono (Set.mem_Ici.2 g1.1.le) (Set.mem_Ici.2 (by linarith)) ?_
  rw [← r1]; exact g1.2.2.1 _ (mc i hi.le)

end Seq

theorem pt_inner {f g h u : E} (A : Axis u f g h) (β : ℝ) : ⟪pt f g β, f⟫_ℝ = Real.cos β ∧ ⟪pt f g β, g⟫_ℝ = Real.sin β := by
  obtain ⟨ff, gg, hh, fg, fh, gh⟩ := A.facts
  unfold pt
  constructor
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ff, real_inner_comm f g, fg]; ring
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, gg, fg]; ring

/-- **Every covered ray has such an order.** -/
theorem exists_seq (hx : Rays x) {v : V} (hc : Covered x v) : ∃ d κ nb τ f g h, Seq x v d κ nb τ f g h := by
  have hp := Real.pi_pos
  obtain ⟨m, m', vm, vm', mm'⟩ := hc
  have nzp : ∀ w, ‖nz (x w)‖ = 1 := fun w => nz_norm (hx.ne_zero w)
  have nz0 : ∀ w, x w = ‖x w‖ • nz (x w) := fun w => by
    rw [nz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hx.ne_zero w)), one_smul]
  have npos : ∀ w, ‖x w‖ ≠ 0 := fun w => norm_ne_zero_iff.2 (hx.ne_zero w)
  have nzi : ∀ {w w'}, ⟪x w, x w'⟫_ℝ = 0 → ⟪nz (x w), nz (x w')⟫_ℝ = 0 := fun h => by
    unfold nz; rw [real_inner_smul_left, real_inner_smul_right, h]; simp
  let f := nz (x m); let g := nz (x m'); let h := nz (x v)
  have A : Axis (x v) f g h := by
    refine ⟨?_, ‖x v‖, npos v, nz0 v⟩
    rw [orthonormal_iff_ite]
    have s : ∀ w, ⟪nz (x w), nz (x w)⟫_ℝ = 1 := fun w => by rw [real_inner_self_eq_norm_sq, nzp]; norm_num
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, g, h, nzp, nzi mm'.2, nzi mm'.symm.2, nzi vm.2, nzi vm.symm.2, nzi vm'.2, nzi vm'.symm.2]
  set N := (orthGraph x).neighborFinset v with hN
  have mN : ∀ w, w ∈ N ↔ (orthGraph x).Adj v w := fun w => SimpleGraph.mem_neighborFinset _ _ _
  have ex : ∀ w, ∃ β r : ℝ, w ∈ N → (0 ≤ β ∧ β < Real.pi) ∧ r ≠ 0 ∧ x w = r • pt f g β := by
    intro w
    by_cases hw : w ∈ N
    swap
    · exact ⟨0, 0, fun k => absurd k hw⟩
    obtain ⟨β, r, r0, e⟩ := ex_angle A (hx.ne_zero w) ((mN w).1 hw).2
    have c : ((rep0 (β : Cir) - β : ℝ) : Cir) = 0 := by rw [AddCircle.coe_sub, coe_rep0, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff Real.pi).1 c
    rw [zsmul_eq_mul] at hk
    obtain ⟨s, s0, e'⟩ := pt_pi f g β k
    rw [show β + k * Real.pi = rep0 (β : Cir) by linarith] at e'
    refine ⟨rep0 (β : Cir), r * s⁻¹, fun _ => ⟨rep0_mem _, mul_ne_zero r0 (inv_ne_zero s0), ?_⟩⟩
    rw [e', smul_smul, mul_assoc, inv_mul_cancel₀ s0, mul_one]; exact e
  choose β r hβ using ex
  have inj : Set.InjOn β N := by
    intro w hw w' hw' e
    by_contra n
    obtain ⟨-, r0, e1⟩ := hβ w hw
    obtain ⟨-, -, e2⟩ := hβ w' hw'
    refine hx.not_parallel w w' n (r w' * (r w)⁻¹) ?_
    rw [e1, e2, smul_smul, mul_assoc, inv_mul_cancel₀ r0, mul_one, e]
  have hm : m ∈ N := (mN m).2 vm
  have hm' : m' ∈ N := (mN m').2 vm'
  have b0 : β m = 0 := by
    obtain ⟨⟨a, b⟩, r0, e1⟩ := hβ m hm
    have := congrArg (fun z => ⟪z, g⟫_ℝ) e1
    beta_reduce at this
    rw [real_inner_smul_left, (pt_inner A _).2, show ⟪x m, g⟫_ℝ = 0 by simp only [g, nz]; rw [real_inner_smul_right, mm'.2, mul_zero]] at this
    have s := (mul_eq_zero.1 this.symm).resolve_left r0
    by_contra n
    exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne a (Ne.symm n)) b).ne' s
  have b1 : β m' = Real.pi / 2 := by
    obtain ⟨⟨a, b⟩, r0, e1⟩ := hβ m' hm'
    have := congrArg (fun z => ⟪z, f⟫_ℝ) e1
    beta_reduce at this
    rw [real_inner_smul_left, (pt_inner A _).1, show ⟪x m', f⟫_ℝ = 0 by simp only [f, nz]; rw [real_inner_smul_right, mm'.symm.2, mul_zero]] at this
    have s := (mul_eq_zero.1 this.symm).resolve_left r0
    refine Real.injOn_cos ⟨a, b.le⟩ ⟨by positivity, by linarith⟩ ?_
    rw [s, Real.cos_pi_div_two]
  set B := N.image β with hB
  have cB : B.card = deg x v := by rw [hB, card_image_of_injOn inj, hN, SimpleGraph.card_neighborFinset_eq_degree]; rfl
  set d := deg x v with hd
  let o := B.orderEmbOfFin cB
  have oB : ∀ i, o i ∈ B := fun i => B.orderEmbOfFin_mem cB i
  have oS : ∀ b ∈ B, ∃ i, o i = b := fun b hb => by
    have := B.range_orderEmbOfFin cB
    have hb : b ∈ Set.range o := by rw [this]; exact hb
    exact hb
  obtain ⟨i0, h0⟩ := oS 0 (b0 ▸ mem_image_of_mem β hm)
  obtain ⟨i1, h1⟩ := oS (Real.pi / 2) (b1 ▸ mem_image_of_mem β hm')
  have nn : ∀ i, 0 ≤ o i ∧ o i < Real.pi := fun i => by
    obtain ⟨w, hw, e⟩ := mem_image.1 (oB i); rw [← e]; exact (hβ w hw).1
  have dpos : 0 < d := i0.pos
  have z0 : o ⟨0, dpos⟩ = 0 := le_antisymm (h0 ▸ o.monotone (Fin.le_def.2 (Nat.zero_le _))) (nn _).1
  have key : ∀ i : Fin d, ∃ w, w ∈ N ∧ β w = o i := fun i => mem_image.1 (oB i)
  choose q q1 q2 using key
  let τ : ℕ → ℝ := fun i => if h : i < d then o ⟨i, h⟩ else Real.pi
  let nb : ℕ → V := fun i => if h : i < d then q ⟨i, h⟩ else m
  have τ1 : ∀ i (h : i < d), τ i = o ⟨i, h⟩ := fun i h => dite_eq_left h
  have n1 : ∀ i (h : i < d), nb i = q ⟨i, h⟩ := fun i h => dite_eq_left h
  have nbd : nb d = m := dite_eq_right (lt_irrefl d)
  have nb0 : nb 0 = m := by rw [n1 0 dpos]; exact inj (q1 _) hm ((q2 _).trans (z0.trans b0.symm))
  refine ⟨d, i1, nb, τ, f, g, h, A, ⟨?_, i1.2⟩, by rw [τ1 0 dpos, z0], by rw [τ1 _ i1.2]; exact h1, dite_eq_right (lt_irrefl d), fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, by rw [nbd, nb0], fun w hw => ?_, rfl⟩
  · by_contra k
    have : i1 = ⟨0, dpos⟩ := Fin.ext (by change (i1 : ℕ) = 0; omega)
    rw [this, z0] at h1; linarith
  · rw [τ1 i hi]
    by_cases h' : i + 1 < d
    · rw [τ1 _ h']; exact o.strictMono (Fin.lt_def.2 (Nat.lt_succ_self i))
    · simp only [τ, h', dite_false]; exact (nn _).2
  · rcases hi.eq_or_lt with rfl | h'
    · rw [nbd]; exact vm
    · rw [n1 i h']; exact (mN _).1 (q1 _)
  · rw [n1 i hi, τ1 i hi, ← q2]; exact ⟨_, (hβ _ (q1 _)).2⟩
  · obtain ⟨i, hi⟩ := oS (β w) (mem_image_of_mem β ((mN w).2 hw))
    refine ⟨i, i.2, ?_⟩
    rw [n1 i i.2]; exact inj (q1 _) ((mN w).2 hw) ((q2 _).trans hi)

end RestoredHoles
