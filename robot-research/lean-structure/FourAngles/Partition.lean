import FourAngles.Cap
import FourAngles.Angle

/-! # The exceptional partition of a system (057zzq, statement; 057zzr, no coincidences) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares

namespace FourAngles

variable {V : Type} {x : V → E} {S : Set V} {f g : Fin 3 → V} {p q s t : V}

theorem Different.of_nz {u v : E} (hu : u ≠ 0) (h : Different u v) : Different (nz u) (nz v) := by
  by_cases hv : v = 0
  · exact absurd (by rw [hv, zero_smul]) (h 0)
  · intro r e
    have n : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    refine h (‖v‖ * (r * ‖u‖⁻¹)) ?_
    have := congrArg (fun w => ‖v‖ • w) e
    simp only [nz, smul_smul, mul_inv_cancel₀ n, one_smul] at this
    exact this

/-- The labels of the system: those of `S`, and the six of the two bases. -/
noncomputable def ExceptionalPartition.equiv (h : ExceptionalPartition x S f g p q s t) : S ⊕ (Fin 3 ⊕ Fin 3) ≃ V :=
  Equiv.ofBijective (Sum.elim (fun v => v.1) (Sum.elim f g)) (by
    constructor
    · rintro (⟨v, hv⟩ | i | i) (⟨w, hw⟩ | j | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
      · subst e; rfl
      · exact absurd (e ▸ hv) (h.f_out j)
      · exact absurd (e ▸ hv) (h.g_out j)
      · exact absurd (e.symm ▸ hw) (h.f_out i)
      · rw [h.f_inj e]
      · exact absurd e (h.apart i j)
      · exact absurd (e.symm ▸ hw) (h.g_out i)
      · exact absurd e.symm (h.apart j i)
      · rw [h.g_inj e]
    · intro v
      rcases h.cover v with hv | ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [⟨Sum.inl ⟨v, hv⟩, rfl⟩, ⟨Sum.inr (Sum.inl i), rfl⟩, ⟨Sum.inr (Sum.inr i), rfl⟩])

/-- Exactly six rays lie outside `S`. -/
theorem ExceptionalPartition.card [Fintype V] (h : ExceptionalPartition x S f g p q s t) : Nat.card S + 6 = Fintype.card V := by
  classical
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr h.equiv, Nat.card_sum]; simp

/-- **Consequence for the partition** (any set of different rays, colourable or not): some pair among the four forced ones `p, q, s, t` has
absolute inner product of unit vectors below `μ`. -/
theorem exceptional_pair {m : ℝ} (hm : IsMu m) (hx : IsKS x) (h : ExceptionalPartition x S f g p q s t) :
    ∃ v w, v ≠ w ∧ v ∈ ({p, q, s, t} : Set V) ∧ w ∈ ({p, q, s, t} : Set V) ∧ |⟪x v, x w⟫_ℝ| < m * (‖x v‖ * ‖x w‖) := by
  have n := hx.ne_zero
  have T := h.bases.scale ‖x p‖⁻¹ ‖x q‖⁻¹ ‖x s‖⁻¹ ‖x t‖⁻¹
  have d : ∀ {v w}, v ≠ w → Different (nz (x v)) (nz (x w)) := fun hvw => Different.of_nz (n _) (hx.not_parallel _ _ hvw)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := h.different
  have k : ∀ {v w}, |⟪nz (x v), nz (x w)⟫_ℝ| < m → |⟪x v, x w⟫_ℝ| < m * (‖x v‖ * ‖x w‖) := fun {v w} e => by
    have a := norm_pos_iff.2 (n v); have b := norm_pos_iff.2 (n w)
    rw [inner_nz, ← mul_assoc, ← mul_inv, abs_mul, abs_of_pos (by positivity), inv_mul_eq_div, div_lt_iff₀ (by positivity)] at e
    exact e
  rcases four_angles hm T (norm_nz (n _)) (norm_nz (n _)) (norm_nz (n _)) (norm_nz (n _)) (d d1) (d d2) (d d3) (d d4) (d d5) (d d6)
    with e | e | e | e | e | e
  · exact ⟨p, q, d1, by simp, by simp, k e⟩
  · exact ⟨p, s, d2, by simp, by simp, k e⟩
  · exact ⟨p, t, d3, by simp, by simp, k e⟩
  · exact ⟨q, s, d4, by simp, by simp, k e⟩
  · exact ⟨q, t, d5, by simp, by simp, k e⟩
  · exact ⟨s, t, d6, by simp, by simp, k e⟩

/-- **The cap of 45 degrees for the partition**: in a smallest system all forced ones of the large group lie in one open cap of radius
45 degrees. -/
theorem exceptional_cap [Fintype V] (hx : IsSmallestKS x) (h : ExceptionalPartition x S f g p q s t) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ v, ForcedOneIn x S v → Real.cos (Real.pi / 4) * ‖x v‖ < |⟪x v, e⟫_ℝ| :=
  forced_cap hx (by have := h.card; omega)

/-- **The forced ones of the partition are clean**: neither parallel nor orthogonal, and no placement brings `x` to `p` or `q`, or `y` to `s`
or `t`. -/
theorem clean_of_partition [Fintype V] (hx : IsSmallestKS x) (h : ExceptionalPartition x S f g p q s t) :
    Clean (x p) (x q) (x s) (x t) := by
  obtain ⟨hp, hq, hs, ht⟩ := h.forced
  obtain ⟨d1, -, -, -, -, d6⟩ := h.different
  obtain ⟨c, hc⟩ := exists_colouring hx (S := S) (fun e => h.f_out 0 (by rw [e]; trivial))
  refine ⟨hc.not_orth _ (hp.2 c hc) _ (hq.2 c hc) d1, hc.not_orth _ (hs.2 c hc) _ (ht.2 c hc) d6, hx.ks.not_parallel _ _ d1,
    hx.ks.not_parallel _ _ d6, fun F G P => ?_⟩
  have N := no_coincidence hx h.card hp hq hs ht P.bases
  exact ⟨N (Sum.inl ⟨p, hp.1⟩) (Sum.inr (Sum.inl 0)) (by simp), N (Sum.inl ⟨q, hq.1⟩) (Sum.inr (Sum.inl 0)) (by simp),
    N (Sum.inl ⟨s, hs.1⟩) (Sum.inr (Sum.inr 0)) (by simp), N (Sum.inl ⟨t, ht.1⟩) (Sum.inr (Sum.inr 0)) (by simp)⟩

end FourAngles
