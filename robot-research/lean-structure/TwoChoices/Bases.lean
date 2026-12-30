import TwoChoices.Core
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bases of any size, real or complex

The general theorem for families of orthogonal bases of a real or complex space of finite dimension `d`:
keep any two rays of every base, omit the other `d - 2`.
-/

open scoped InnerProductSpace
open Real

namespace TwoChoices

variable {𝕜 H V : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every member of the list `T` is a base of the space: as many different members of `V` as the dimension,
with nonzero, pairwise orthogonal vectors. -/
def AreBases (𝕜 : Type*) {H V : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (x : V → H) (T : Finset (Finset V)) : Prop :=
  ∀ t ∈ T, t.card = Module.finrank 𝕜 H ∧ (∀ v ∈ t, x v ≠ 0) ∧
    ∀ v ∈ t, ∀ w ∈ t, v ≠ w → ⟪x v, x w⟫_𝕜 = 0

/-- Orthogonal pairs of different members. -/
def Perp (𝕜 : Type*) {H V : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (x : V → H) (u w : V) : Prop := u ≠ w ∧ ⟪x u, x w⟫_𝕜 = 0

/-- No set (the 1s) without two orthogonal members meets every base in the list. -/
def NoColouring (𝕜 : Type*) {H V : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (x : V → H) (T : Finset (Finset V)) : Prop :=
  ∀ c : Set V, (∀ u ∈ c, ∀ w ∈ c, ¬Perp 𝕜 x u w) → ∃ t ∈ T, ∀ v ∈ t, v ∉ c

/-- The same for sets that contain `v`. -/
def ForcesTo0 (𝕜 : Type*) {H V : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (x : V → H) (T : Finset (Finset V)) (v : V) : Prop :=
  ∀ c : Set V, (∀ u ∈ c, ∀ w ∈ c, ¬Perp 𝕜 x u w) → v ∈ c → ∃ t ∈ T, ∀ v ∈ t, v ∉ c

/-- The squared cosines of a ray with a base add up to 1. -/
theorem base_sum [FiniteDimensional 𝕜 H] {x : V → H} {T : Finset (Finset V)} (hT : AreBases 𝕜 x T) {t}
    (ht : t ∈ T) {p : H} (hp : p ≠ 0) : ∑ v ∈ t, sq 𝕜 p (x v) = 1 := by
  classical
  obtain ⟨h1, h2, h3⟩ := hT t ht
  let e : t → H := fun v => ((‖x v‖ : 𝕜)⁻¹) • x v
  have he : Orthonormal 𝕜 e := by
    refine ⟨fun v => ?_, fun v w hvw => ?_⟩
    · simp only [e, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (h2 v v.2))
    · simp only [e, inner_smul_left, inner_smul_right]
      rw [h3 v v.2 w w.2 (fun h => hvw (Subtype.ext h))]; simp
  have hcard : Fintype.card t = Module.finrank 𝕜 H := by simp [h1]
  have hsp : ⊤ ≤ Submodule.span 𝕜 (Set.range e) := by
    rw [he.linearIndependent.span_eq_top_of_card_eq_finrank' hcard]
  have hb := (OrthonormalBasis.mk he hsp).sum_sq_norm_inner_right p
  have hp' : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  rw [← Finset.sum_coe_sort t, ← mul_right_inj' (pow_ne_zero 2 hp'), mul_one, Finset.mul_sum]
  refine Eq.trans ?_ hb
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv : ‖x v‖ ≠ 0 := norm_ne_zero_iff.2 (h2 v v.2)
  rw [OrthonormalBasis.coe_mk, norm_inner_symm]
  simp only [e, inner_smul_right, norm_mul, norm_inv, RCLike.norm_ofReal, abs_norm, sq]
  field_simp

section Keep
variable {x : V → H} {T : Finset (Finset V)}

/-- Two different rays of every base are kept. -/
def Keeps (T : Finset (Finset V)) (a b : Finset V → V) : Prop := ∀ t ∈ T, a t ∈ t ∧ b t ∈ t ∧ a t ≠ b t

/-- The rays of `t` that are not kept. -/
def omitted [DecidableEq V] (a b : Finset V → V) (t : Finset V) : Finset V := (t.erase (a t)).erase (b t)

theorem fits_bases (hT : AreBases 𝕜 x T) {a b : Finset V → V} (hk : Keeps T a b) :
    Fits 𝕜 x (Perp 𝕜 x) (fun t : T => a t) (fun t : T => b t) where
  symm _ _ h := ⟨h.1.symm, inner_eq_zero_symm.1 h.2⟩
  irrefl _ h := h.1 rfl
  orth _ _ h := h.2
  ne t := (hk t t.2).2.2
  options t := (hT t t.2).2.2 _ (hk t t.2).1 _ (hk t t.2).2.1 (hk t t.2).2.2

variable [DecidableEq V] in
theorem loss_bases [FiniteDimensional 𝕜 H] (hT : AreBases 𝕜 x T) {a b : Finset V → V} (hk : Keeps T a b) {p : H} (hp : p ≠ 0)
    (t : T) : clauseLoss 𝕜 x (fun t : T => a t) (fun t : T => b t) p t
      = ∑ v ∈ omitted a b t, sq 𝕜 p (x v) := by
  obtain ⟨h1, h2, h3⟩ := hk t t.2
  have h := base_sum hT t.2 hp
  rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h3.symm, h2⟩)] at h
  unfold clauseLoss omitted; linarith

theorem forces_bases {a b : Finset V → V} (hk : Keeps T a b) {v : V} (h : ForcesTo0 𝕜 x T v) :
    ForcesZero (Perp 𝕜 x) (fun t : T => a t) (fun t : T => b t) v := by
  intro c hc hv
  obtain ⟨t, ht, hn⟩ := h c hc hv
  exact ⟨⟨t, ht⟩, hn _ (hk t ht).1, hn _ (hk t ht).2.1⟩

theorem contradictory_bases {a b : Finset V → V} (hk : Keeps T a b) (h : NoColouring 𝕜 x T) :
    Contradictory (Perp 𝕜 x) (fun t : T => a t) (fun t : T => b t) := by
  intro c hc
  obtain ⟨t, ht, hn⟩ := h c hc
  exact ⟨⟨t, ht⟩, hn _ (hk t ht).1, hn _ (hk t ht).2.1⟩

variable [FiniteDimensional 𝕜 H] [DecidableEq V]

/-- **Two choices per base, dimension `d`, real or complex.**  Bases without a colouring; keep any two rays of
every base.  For every `p ≠ 0` the squared cosines of `p` with all omitted rays add up to at least
`frameBound T`.  (For `d = 2` nothing is omitted, and there is no such list of bases.) -/
theorem frame_bound_dim (hT : AreBases 𝕜 x T) (hu : NoColouring 𝕜 x T) {a b : Finset V → V}
    (hk : Keeps T a b) {p : H} (hp : p ≠ 0) :
    frameBound T.card ≤ ∑ t ∈ T, ∑ v ∈ omitted a b t, sq 𝕜 p (x v) := by
  have h := (frame_bound (fits_bases hT hk) (contradictory_bases hk hu)).2 p hp
  rw [Fintype.card_coe] at h
  refine h.trans (le_of_eq ?_)
  rw [← Finset.sum_coe_sort T]
  exact Finset.sum_congr rfl fun t _ => loss_bases hT hk hp t

/-- **The linear inequality, dimension `d`**: the multiplicities and the two odd lengths do not depend on
`p`. -/
theorem linear_dim (hT : AreBases 𝕜 x T) (hu : NoColouring 𝕜 x T) {a b : Finset V → V}
    (hk : Keeps T a b) :
    ∃ (m : Finset V → ℕ) (r s : ℕ), (∀ t, m t ≤ 2) ∧ Odd r ∧ Odd s ∧ 3 ≤ r ∧ 3 ≤ s ∧
      r + s = 2 * ∑ t ∈ T, m t ∧ ∀ p : H, p ≠ 0 →
        oddLoss r + oddLoss s ≤ 2 * ∑ t ∈ T, (m t : ℝ) * ∑ v ∈ omitted a b t, sq 𝕜 p (x v) := by
  obtain ⟨m, r, s, hm, hr, hs, hr3, hs3, hrs, h⟩ := linear (fits_bases hT hk) (contradictory_bases hk hu)
  refine ⟨fun t => if ht : t ∈ T then m ⟨t, ht⟩ else 0, r, s, fun t => ?_, hr, hs, hr3, hs3, ?_, fun p hp => ?_⟩
  · dsimp only; split
    · exact hm _
    · omega
  · rw [hrs, ← Finset.sum_coe_sort T]; congr 1
    exact Finset.sum_congr rfl fun t _ => by simp
  · refine (h p hp).trans (le_of_eq ?_)
    rw [← Finset.sum_coe_sort T]; congr 1
    exact Finset.sum_congr rfl fun t _ => by rw [loss_bases hT hk hp t]; simp

/-- **A forced 0, dimension `d`**: at the ray `v` itself. -/
theorem forced_dim (hT : AreBases 𝕜 x T) {v : V} (hv : x v ≠ 0) (hu : ForcesTo0 𝕜 x T v)
    {a b : Finset V → V} (hk : Keeps T a b) :
    1 / 2 ≤ ∑ t ∈ T, ∑ w ∈ omitted a b t, sq 𝕜 (x v) (x w) ∨
      (2 ≤ T.card ∧ frameBound T.card ≤ ∑ t ∈ T, ∑ w ∈ omitted a b t, sq 𝕜 (x v) (x w)) := by
  have h := frame_bound_forced (fits_bases hT hk) hv (forces_bases hk hu)
  have e : ∑ t, clauseLoss 𝕜 x (fun t : T => a t) (fun t : T => b t) (x v) t
      = ∑ t ∈ T, ∑ w ∈ omitted a b t, sq 𝕜 (x v) (x w) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun t _ => loss_bases hT hk hv t
  rwa [Fintype.card_coe, e] at h

end Keep

end TwoChoices
