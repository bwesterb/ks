import Symmetry.Geometry
import Symmetry.Core

/-!
Proof of `KSSym.SymmetryReduction`.
-/

open scoped InnerProductSpace Classical

namespace KSSym

/-- The action of `g` on the rays of `S`: a vector of `S` on the ray of `g v`. -/
noncomputable def rayMap (g : E ≃ₗᵢ[ℝ] E) (S : Finset E) (v : E) : E :=
  if h : ∃ w ∈ S, ∃ r : ℝ, g v = r • w then h.choose else v

lemma rayMap_spec (g : E ≃ₗᵢ[ℝ] E) {S : Finset E} {v : E}
    (h : ∃ w ∈ S, ∃ r : ℝ, g v = r • w) :
    rayMap g S v ∈ S ∧ ∃ r : ℝ, g v = r • rayMap g S v := by
  rw [rayMap, dif_pos h]; exact h.choose_spec

/-- The permutation `σ` of `S` is the action of `h` on the rays of `S`. -/
def Induces {S : Finset E} (h : E ≃ₗᵢ[ℝ] E) (σ : Equiv.Perm S) : Prop :=
  ∀ v : S, ∃ r : ℝ, h (v : E) = r • (σ v : E)

lemma induces_mul {S : Finset E} {h h' : E ≃ₗᵢ[ℝ] E} {σ σ' : Equiv.Perm S}
    (h1 : Induces h σ) (h2 : Induces h' σ') : Induces (h * h') (σ * σ') := by
  intro v
  obtain ⟨r', hr'⟩ := h2 v
  obtain ⟨r, hr⟩ := h1 (σ' v)
  exact ⟨r' * r, by
    rw [mul_app, hr', map_smul, hr, smul_smul, Equiv.Perm.mul_apply]⟩

lemma induces_pow {S : Finset E} {h : E ≃ₗᵢ[ℝ] E} {σ : Equiv.Perm S}
    (h1 : Induces h σ) (k : ℕ) : Induces (h ^ k) (σ ^ k) := by
  induction k with
  | zero =>
    intro v
    exact ⟨1, by simp⟩
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact induces_mul ih h1

section
variable {S : Finset E} (hS0 : ∀ v ∈ S, v ≠ 0) (hS : RaysDistinct S)
  {h : E ≃ₗᵢ[ℝ] E} {σ : Equiv.Perm S} (hind : Induces h σ)
include hS0 hS hind

lemma fixed_iff (v : S) : σ v = v ↔ ∃ r : ℝ, h (v : E) = r • (v : E) := by
  constructor
  · intro hv
    obtain ⟨r, hr⟩ := hind v
    exact ⟨r, by rw [hr, hv]⟩
  · rintro ⟨r, hr⟩
    obtain ⟨r', hr'⟩ := hind v
    have r0 : r' ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hr'
      exact hS0 v v.2 (by simpa using hr')
    have e : (σ v : E) = (r'⁻¹ * r) • (v : E) := by
      rw [← smul_smul, ← hr, hr', smul_smul, inv_mul_cancel₀ r0, one_smul]
    exact Subtype.ext (hS v v.2 (σ v) (σ v).2 _ e)

lemma orth_iff (v w : S) :
    ⟪(σ v : E), (σ w : E)⟫_ℝ = 0 ↔ ⟪(v : E), (w : E)⟫_ℝ = 0 := by
  obtain ⟨r, hr⟩ := hind v
  obtain ⟨r', hr'⟩ := hind w
  have r0 : r ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hr
    exact hS0 v v.2 (by simpa using hr)
  have r0' : r' ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hr'
    exact hS0 w w.2 (by simpa using hr')
  have e := h.inner_map_map (v : E) (w : E)
  rw [hr, hr', real_inner_smul_left, real_inner_smul_right] at e
  rw [← e]
  constructor
  · intro h0; rw [h0]; ring
  · intro h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 r0
    · exact (mul_eq_zero.1 h1).resolve_left r0'

lemma numFixed_eq :
    numFixed σ = ({v ∈ S | ∃ r : ℝ, h v = r • v} : Finset E).card := by
  rw [numFixed, ← Finset.card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.2, (fixed_iff hS0 hS hind v).1 hv⟩
  · rintro ⟨hx, hq⟩
    exact ⟨⟨x, hx⟩, (fixed_iff hS0 hS hind _).2 hq, rfl⟩

/-- Two fixed vectors force `σ² = 1`. -/
lemma sq_eq_one_of_two_fixed (h2 : 1 < numFixed σ) : σ ^ 2 = 1 := by
  rw [numFixed] at h2
  obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.1 h2
  rw [Finset.mem_filter] at hv hw
  obtain ⟨a, ha⟩ := (fixed_iff hS0 hS hind v).1 hv.2
  obtain ⟨b, hb⟩ := (fixed_iff hS0 hS hind w).1 hw.2
  have hne' : (v : E) ≠ (w : E) := fun h => hne (Subtype.ext h)
  have hsq := sq_fix_of_two h (hS0 v v.2) (nonpar_of_raysDistinct hS v.2 w.2 hne') ha hb
  have hind2 : Induces (h * h) (σ * σ) := induces_mul hind hind
  rw [pow_two]
  ext x
  have := (fixed_iff hS0 hS hind2 x).2
    ⟨1, by rw [mul_app, hsq, one_smul]⟩
  rw [this, Equiv.Perm.one_apply]

lemma three_numFixed_le (hdeg : ∀ v ∈ S, 3 ≤ deg S v) (hne : σ ≠ 1) :
    3 * numFixed σ ≤ S.card + 2 := by
  rw [numFixed_eq hS0 hS hind]
  apply p2_bound h hS0 hS _ hdeg
  · by_contra hcon
    apply hne
    ext x
    have : ∃ r : ℝ, h (x : E) = r • (x : E) := by
      by_contra hx
      exact hcon ⟨x, x.2, fun r hr => hx ⟨r, hr⟩⟩
    rw [(fixed_iff hS0 hS hind x).2 this, Equiv.Perm.one_apply]
  · intro v hv
    obtain ⟨r, hr⟩ := hind ⟨v, hv⟩
    exact ⟨σ ⟨v, hv⟩, (σ ⟨v, hv⟩).2, r, hr⟩

end

lemma orbit_of_prime {S : Finset E} {σ : Equiv.Perm S} {p : ℕ} (hp : p.Prime)
    (hord : orderOf σ = p) (v : S) (k : ℕ) (hk : (σ ^ k) v = v) : σ v = v ∨ p ∣ k := by
  by_cases hpk : p ∣ k
  · exact Or.inr hpk
  · left
    have hco : k.Coprime (orderOf σ) := by
      rw [hord]; exact ((Nat.Prime.coprime_iff_not_dvd hp).2 hpk).symm
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hco
    have := Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hk m
    rw [hm] at this
    exact this

lemma card_modEq_numFixed {S : Finset E} {σ : Equiv.Perm S} {p : ℕ} (hp : p.Prime)
    (hord : orderOf σ = p) : S.card ≡ numFixed σ [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hk : ∀ k : ℕ, (show Function.End S from ⇑σ) ^ k = (show Function.End S from ⇑(σ ^ k)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, ih]; rfl
  have h1 : (show Function.End S from ⇑σ) ^ p ^ 1 = 1 := by
    rw [pow_one, hk, ← hord, pow_orderOf_eq_one σ]; rfl
  have h2 := Equiv.Perm.card_fixedPoints_modEq h1
  have h3 : Fintype.card (Function.fixedPoints (show Function.End S from ⇑σ)) = numFixed σ := by
    rw [numFixed, ← Fintype.card_subtype]
    rfl
  rw [Fintype.card_coe, h3] at h2
  exact h2

/-- **The reduction of a symmetric Kochen-Specker system to a graph automorphism of prime
order with few fixed vertices.** -/
theorem symmetryReduction : SymmetryReduction := by
  intro S g hKS hS hsym
  obtain ⟨hperm, hmove⟩ := hsym
  have hS0 := hKS.1
  have hπ : ∀ v ∈ S, rayMap g S v ∈ S ∧ ∃ r : ℝ, g v = r • rayMap g S v :=
    fun v hv => rayMap_spec g (hperm v hv)
  have hr0 : ∀ v ∈ S, ∀ (r : ℝ) (w : E), g v = r • w → r ≠ 0 := by
    rintro v hv r w h rfl
    rw [zero_smul] at h
    exact hS0 v hv (by simpa using h)
  have hinj : Set.InjOn (rayMap g S) (S : Set E) := by
    intro v hv v' hv' he
    obtain ⟨_, r, hr⟩ := hπ v hv
    obtain ⟨_, r', hr'⟩ := hπ v' hv'
    have r0 := hr0 v hv r _ hr
    have e : g v' = g ((r' / r) • v) := by
      rw [map_smul, hr, smul_smul, div_mul_cancel₀ r' r0, hr', he]
    exact (hS v hv v' hv' _ (g.injective e)).symm
  have horth : ∀ v ∈ S, ∀ w ∈ S, ⟪v, w⟫_ℝ = 0 → ⟪rayMap g S v, rayMap g S w⟫_ℝ = 0 := by
    intro v hv w hw ho
    obtain ⟨_, r, hr⟩ := hπ v hv
    obtain ⟨_, r', hr'⟩ := hπ w hw
    have e := g.inner_map_map v w
    rw [hr, hr', real_inner_smul_left, real_inner_smul_right, ho] at e
    rcases mul_eq_zero.1 e with h1 | h1
    · exact absurd h1 (hr0 v hv r _ hr)
    · exact (mul_eq_zero.1 h1).resolve_left (hr0 w hw r' _ hr')
  have hCS : core S ⊆ S := core_subset S
  have hC0 : ∀ v ∈ core S, v ≠ 0 := fun v hv => hS0 v (hCS hv)
  have hCKS : IsKS (core S) := ⟨hC0, fun hc => hKS.2 (colourable_of_core hS0 hc)⟩
  have hCray : RaysDistinct (core S) := fun v hv w hw r h => hS v (hCS hv) w (hCS hw) r h
  have hCinv := core_invariant (rayMap g S) (fun v hv => (hπ v hv).1) hinj horth
  let φ : core S → core S := fun v => ⟨rayMap g S v, hCinv v v.2⟩
  have hφ : Function.Injective φ := by
    intro v w h
    exact Subtype.ext (hinj (hCS v.2) (hCS w.2) (congrArg Subtype.val h))
  let σ0 : Equiv.Perm (core S) := Equiv.ofBijective φ ⟨hφ, Finite.injective_iff_surjective.1 hφ⟩
  have hind0 : Induces g σ0 := fun v => (hπ v (hCS v.2)).2
  have hσ0 : σ0 ≠ 1 := by
    intro h1
    have hfix : ∀ v ∈ core S, ∃ r : ℝ, g v = r • v := by
      intro v hv
      obtain ⟨r, hr⟩ := hind0 ⟨v, hv⟩
      rw [h1] at hr
      exact ⟨r, hr⟩
    obtain ⟨v, hv, hm⟩ := hmove
    rcases pm_id_of_fixes_rays g hCKS hCray hfix with h2 | h2
    · exact hm 1 (by rw [h2 v, one_smul])
    · exact hm (-1) (by rw [h2 v, neg_smul, one_smul])
  have hm0 : orderOf σ0 ≠ 0 := (orderOf_pos σ0).ne'
  have hm1 : orderOf σ0 ≠ 1 := fun h => hσ0 (orderOf_eq_one_iff.1 h)
  have hp : (orderOf σ0).minFac.Prime := Nat.minFac_prime hm1
  have hord := orderOf_pow_orderOf_div hm0 (Nat.minFac_dvd (orderOf σ0))
  have hind := induces_pow hind0 (orderOf σ0 / (orderOf σ0).minFac)
  have hne : σ0 ^ (orderOf σ0 / (orderOf σ0).minFac) ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hord
    exact hp.one_lt.ne hord
  refine ⟨core S, hCS, hCKS, core_reduced S, (orderOf σ0).minFac,
    σ0 ^ (orderOf σ0 / (orderOf σ0).minFac), hp, hord, ⟨_, hind⟩,
    orth_iff hC0 hCray hind, orbit_of_prime hp hord, card_modEq_numFixed hp hord, ?_, ?_⟩
  · intro hp2
    by_contra hcon
    have hsq := sq_eq_one_of_two_fixed hC0 hCray hind (by omega)
    have hdvd := orderOf_dvd_of_pow_eq_one hsq
    rw [hord] at hdvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdvd)
  · intro _
    exact three_numFixed_le hC0 hCray hind (fun v hv => (core_reduced S v hv).1) hne

end KSSym
