import SharedWinner.Share
import SharedWinner.Select
import Mates.Main
import TakeOver.Numbers

/-! # At least 32 extra right angles for eleven bases -/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace SharedWinner

open TakeOver (share Position)
open StarBases PatternRule Polygon Mates

/-! ### 1. Azimuths -/

lemma share_smul (p : E) {u : E} (hu : ‖u‖ = 1) {r : ℝ} (hr : r ≠ 0) :
    share p (r • u) = ⟪p, u⟫_ℝ ^ 2 := by
  rw [share, inner_smul_right, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, mul_pow]
  field_simp

lemma share_un (p : E) {v : E} (hv : v ≠ 0) : share p v = ⟪p, un v⟫_ℝ ^ 2 := by
  have h := share_smul p (norm_un hv) (norm_ne_zero_iff.2 hv)
  rwa [un, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul] at h

lemma expand {a b c : E} (h : Frame a b c) (w : E) (hw : ⟪a, w⟫_ℝ = 0) :
    w = ⟪w, b⟫_ℝ • b + ⟪w, c⟫_ℝ • c := by
  refine ext_inner_left ℝ fun p => ?_
  rw [norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p w, real_inner_comm a w, hw, inner_add_right,
    inner_smul_right, inner_smul_right]
  ring

/-- A ray orthogonal to `a` has an azimuth. -/
lemma azimuth {a b c : E} (h : Frame a b c) {w : E} (h0 : w ≠ 0) (hw : ⟪a, w⟫_ℝ = 0) :
    ∃ φ : ℝ, ∀ p, share p w = ⟪p, at' b c φ⟫_ℝ ^ 2 := by
  set z : ℂ := ⟨⟪w, b⟫_ℝ, ⟪w, c⟫_ℝ⟩ with hz
  have e : w = ‖z‖ • at' b c z.arg := by
    conv_lhs => rw [expand h w hw]
    rw [at', smul_add, smul_smul, smul_smul, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  refine ⟨z.arg, fun p => ?_⟩
  conv_lhs => rw [e]
  refine share_smul p (h.turn _).nb fun hn => h0 ?_
  rw [e, hn, zero_smul]

/-- So have the two mates of `a` in a base, a right angle apart. -/
lemma azimuth_two {a b c : E} (h : Frame a b c) {w w' : E} (h0 : w ≠ 0) (h0' : w' ≠ 0)
    (hw : ⟪a, w⟫_ℝ = 0) (hw' : ⟪a, w'⟫_ℝ = 0) (hh : ⟪w, w'⟫_ℝ = 0) :
    ∃ φ : ℝ, (∀ p, share p w = ⟪p, at' b c φ⟫_ℝ ^ 2) ∧
      ∀ p, share p w' = ⟪p, at' b c (φ + Real.pi / 2)⟫_ℝ ^ 2 := by
  obtain ⟨φ, hφ⟩ := azimuth h h0 hw
  refine ⟨φ, hφ, fun p => ?_⟩
  have t := h.turn φ
  have o : ⟪w', at' b c φ⟫_ℝ = 0 := by
    have := hφ w'
    rw [share, real_inner_comm, hh] at this
    simpa using this.symm
  have e := expand t w' hw'
  rw [o, zero_smul, zero_add] at e
  conv_lhs => rw [e]
  refine share_smul p t.nc fun hn => h0' ?_
  rw [e, hn, zero_smul]

/-! ### 2. The share of a ray -/

theorem shareTheorem : ShareTheorem := by
  intro V _ G T x hx hc v hk
  set k := (basesAt T v).card with hkd
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · have : Beaten G T x v = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro p ⟨⟨t, ht, hv, -⟩, -⟩
      have : t ∈ basesAt T v := mem_basesAt.2 ⟨ht, hv⟩
      rw [Finset.card_eq_zero.1 h0] at this
      exact absurd this (Finset.notMem_empty t)
    rw [this, measureReal_empty]
    unfold lam mu; positivity
  -- a frame with `v` as pole
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.1 h0
  obtain ⟨hT₀, hv₀⟩ := mem_basesAt.1 ht₀
  obtain ⟨q, r, hq, hr, hqr, -⟩ := TakeOver.others (hc t₀ hT₀) hv₀
  have n := hx.ne_zero
  have fr : Frame (un (x v)) (un (x q)) (un (x r)) :=
    ⟨norm_un (n _), norm_un (n _), norm_un (n _), inner_un (hx.orth _ _ hq),
      inner_un (hx.orth _ _ hr), inner_un (hx.orth _ _ hqr)⟩
  have pole : ∀ w, G.Adj v w → ⟪un (x v), x w⟫_ℝ = 0 := by
    intro w hw
    rw [un, real_inner_smul_left, hx.orth _ _ hw, mul_zero]
  -- the azimuths
  have base : ∀ t : {t // t ∈ basesAt T v}, ∃ φ : ℝ, ∀ p, Wins x p t.1 v →
      ⟪p, at' (un (x q)) (un (x r)) φ⟫_ℝ ^ 2 < share p (x v) ∧
      ⟪p, at' (un (x q)) (un (x r)) (φ + Real.pi / 2)⟫_ℝ ^ 2 < share p (x v) := by
    rintro ⟨t, ht⟩
    obtain ⟨hT, hv⟩ := mem_basesAt.1 ht
    obtain ⟨e, f, he, hf, hef, rfl⟩ := TakeOver.others (hc t hT) hv
    obtain ⟨φ, h1, h2⟩ := azimuth_two fr (n e) (n f) (pole e he) (pole f hf) (hx.orth _ _ hef)
    refine ⟨φ, fun p hp => ?_⟩
    rw [← h1, ← h2]
    exact ⟨hp.2 e (by simp) he.ne', hp.2 f (by simp) hf.ne'⟩
  choose φ hφ using base
  have nb : ∀ u : {u // Extra G T v u}, ∃ θ : ℝ, ∀ p,
      share p (x u.1) = ⟪p, at' (un (x q)) (un (x r)) θ⟫_ℝ ^ 2 :=
    fun u => azimuth fr (n _) (pole _ u.2.1)
  choose θ hθ using nb
  let eB : Fin k ≃ {t // t ∈ basesAt T v} := (basesAt T v).equivFin.symm
  let eN : Fin (extraDeg G T v) ≃ {u // Extra G T v u} := (Fintype.equivFin _).symm
  refine (measureReal_mono ?_).trans
    (loss_le fr (show k = 1 ∨ k = 2 by omega) (fun i => φ (eB i)) fun j => θ (eN j))
  rintro p ⟨⟨t, ht, hw⟩, u, hu, hb⟩
  have h1 := hφ ⟨t, mem_basesAt.2 ⟨ht, hw.1⟩⟩ p hw
  have sv := share_un p (n v)
  have h1 := And.intro (h1.1.trans_eq sv) (h1.2.trans_eq sv)
  rw [sv] at hb
  refine ⟨⟨eB.symm ⟨t, mem_basesAt.2 ⟨ht, hw.1⟩⟩, by simpa using h1⟩, eN.symm ⟨u, hu⟩, ?_⟩
  beta_reduce
  rw [Equiv.apply_symm_apply, ← hθ]; exact hb

/-! ### 3. The count -/

section Count
variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)}

lemma sum_basesAt (hc : ∀ t ∈ T, G.IsNClique 3 t) : ∑ v, (basesAt T v).card = 3 * T.card := by
  simp only [basesAt, Finset.card_filter]
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, (hc t ht).card_eq]; rfl

lemma sum_extraDeg (G : SimpleGraph V) (T : Finset (Finset V)) :
    ∑ v, extraDeg G T v = 2 * extras G T := by
  rw [extras, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [extraDeg, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (Equiv.refl _)

/-- The shares of the rays add up to at least 1. -/
theorem shares_ge_one {x : V → E} (hx : Position G x) (hG : GraphUncolourable G T)
    (hc : ∀ t ∈ T, G.IsNClique 3 t)
    (h1 : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, Shared T v → Shared T w → v = w) :
    1 ≤ ∑ v, dir.real (Beaten G T x v) := by
  have h : ∀ᵐ p ∂dir, p ∈ ⋃ v ∈ (Finset.univ : Finset V), Beaten G T x v := by
    filter_upwards [selectionTheorem G T x hx hG hc h1] with p ⟨v, hv⟩
    simpa using ⟨v, hv⟩
  have e : dir.real (⋃ v ∈ (Finset.univ : Finset V), Beaten G T x v) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  exact e.symm.le.trans (measureReal_biUnion_finset_le _ _)

/-- **The count for graphs**: any list `T` of bases, any vectors with the right angles of `G`
(different vertices may lie on one line, further right angles are allowed). -/
theorem count_graph {x : V → E} (hx : Position G x) (hG : GraphUncolourable G T)
    (hc : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) :
    1 ≤ 2 * lam * extras G T + 3 * mu * T.card := by
  refine (shares_ge_one hx hG hc hF.one).trans ?_
  refine (Finset.sum_le_sum fun v _ => shareTheorem G T x hx hc v (hF.two v)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ v, (extraDeg G T v : ℝ) = 2 * extras G T := by exact_mod_cast sum_extraDeg G T
  have h2 : ∑ v, ((basesAt T v).card : ℝ) = 3 * T.card := by exact_mod_cast sum_basesAt hc
  rw [h1, h2]; ring

/-- With all triangles as bases, the extra right angles are those of `ThreeLoose`. -/
lemma extras_eq (G : SimpleGraph V) : extras G (G.cliqueFinset 3) = ThreeLoose.numExtra G := by
  have e : extraG G (G.cliqueFinset 3) = ThreeLoose.extraGraph G := by
    ext v u
    refine and_congr_right fun hvu => not_congr ⟨?_, ?_⟩
    · rintro ⟨t, ht, hv, hu⟩
      obtain ⟨r, h1, h2, -⟩ := TakeOver.third (SimpleGraph.mem_cliqueFinset_iff.1 ht) hv hu hvu.ne
      exact ⟨r, h1, h2⟩
    · rintro ⟨r, h1, h2⟩
      exact ⟨{v, u, r}, tri_of_adj hvu h1 h2, by simp, by simp⟩
  unfold extras ThreeLoose.numExtra
  congr!

theorem countTheorem : CountTheorem := by
  intro V _ x h hF
  have := count_graph (TakeOver.ks_position h) h.uncol
    (fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht) hF
  rwa [extras_eq] at this

end Count

/-- **At least 32 extra right angles** for eleven bases in loose bases and bow-ties. -/
theorem thirtyTwo : ThirtyTwo := by
  intro V _ x h hF hT
  have := countTheorem x h hF
  rw [hT] at this
  by_contra hlt
  have : (ThreeLoose.numExtra (orthGraph x) : ℝ) ≤ 31 := by exact_mod_cast (by omega)
  unfold lam mu at *
  push_cast at *
  linarith

/-- Twelve bases: at least 27. -/
theorem twelve {V : Type} [Fintype V] (x : V → E) (h : IsKS x)
    (hF : Flat ((orthGraph x).cliqueFinset 3)) (hT : ((orthGraph x).cliqueFinset 3).card = 12) :
    27 ≤ ThreeLoose.numExtra (orthGraph x) := by
  have := countTheorem x h hF
  rw [hT] at this
  by_contra hlt
  have : (ThreeLoose.numExtra (orthGraph x) : ℝ) ≤ 26 := by exact_mod_cast (by omega)
  unfold lam mu at *
  push_cast at *
  linarith

/-! ### 4. Loose bases and bow-ties -/

section Pieces
open BowTies ThreeLoose
variable {V : Type} [Fintype V] {x : V → E} {t b : ℕ} {L : Fin t → Fin 3 → V} {W : Fin b → Fin 5 → V}

theorem flat_of_pieces (hx : IsRays x) (hP : Pieces x L W) :
    Flat ((orthGraph x).cliqueFinset 3) := by
  have hS := stars_of_pieces hx hP
  have e : ∀ v, basesAt ((orthGraph x).cliqueFinset 3) v = through x v := fun v => rfl
  refine ⟨fun v => ?_, fun r hr v hv w hw h1 h2 => ?_⟩
  · rw [e]
    rcases hP.cover v with ⟨j, a, rfl⟩ | ⟨i, a, rfl⟩
    · refine (Finset.card_le_card (t := {Finset.univ.image (L j)}) fun r hr => ?_).trans (by simp)
      obtain ⟨hr, hv⟩ := mem_through.1 hr
      rcases base_cases hP r hr with ⟨k, rfl⟩ | ⟨i, h, rfl⟩
      · obtain ⟨a', -, ea⟩ := Finset.mem_image.1 hv
        by_cases hjk : k = j
        · subst hjk; simp
        · exact absurd ea (hP.apart_LL k j hjk a' a)
      · obtain ⟨a', -, ea⟩ := Finset.mem_image.1 hv
        exact absurd ea.symm (hP.apart_LW j i a a')
    · refine (Finset.card_le_card (t := Finset.univ.image fun h : Fin 2 =>
        (Finset.univ.filter (InHalf h)).image (W i)) fun r hr => ?_).trans
        (Finset.card_image_le.trans (by simp))
      obtain ⟨hr, hv⟩ := mem_through.1 hr
      rcases base_cases hP r hr with ⟨k, rfl⟩ | ⟨i', h, rfl⟩
      · obtain ⟨a', -, ea⟩ := Finset.mem_image.1 hv
        exact absurd ea (hP.apart_LW k i a' a)
      · obtain ⟨a', -, ea⟩ := Finset.mem_image.1 hv
        by_cases hi : i' = i
        · subst hi; exact Finset.mem_image_of_mem _ (Finset.mem_univ h)
        · exact absurd ea (hP.apart_WW i' i hi a' a)
  · by_contra hvw
    unfold Shared at h1 h2
    rw [e] at h1 h2
    rcases hS.mates r hr v hv w hw hvw with h | h <;> omega

/-- `t` loose bases and `b` bow-ties. -/
theorem count_pieces (h : IsKS x) (hP : Pieces x L W) :
    1 ≤ 2 * lam * numExtra (orthGraph x) + 3 * mu * (t + 2 * b) := by
  have h1 := countTheorem x h (flat_of_pieces h.isRays hP)
  have h2 : (((orthGraph x).cliqueFinset 3).card : ℝ) ≤ t + 2 * b := by
    exact_mod_cast (card_pieces h.isRays hP).2
  have : 3 * mu * (((orthGraph x).cliqueFinset 3).card : ℝ) ≤ 3 * mu * (t + 2 * b) :=
    mul_le_mul_of_nonneg_left h2 (by unfold mu; norm_num)
  linarith

/-- `t + 2 b = 11`: at least 32. -/
theorem pieces_eleven (h : IsKS x) (hP : Pieces x L W) (hb : t + 2 * b = 11) :
    32 ≤ numExtra (orthGraph x) := by
  have h1 := count_pieces h hP
  have : (t + 2 * b : ℝ) = 11 := by exact_mod_cast hb
  rw [this] at h1
  by_contra hlt
  have : (numExtra (orthGraph x) : ℝ) ≤ 31 := by exact_mod_cast (by omega)
  unfold lam mu at h1
  linarith

end Pieces

theorem thirtyTwoPieces : ThirtyTwoPieces := fun _ h _ _ hP => pieces_eleven h hP rfl

theorem thirtyTwoSmallest : ThirtyTwoSmallest := by
  intro V _ x h hn hT hl
  obtain ⟨b, L, W, hP, hb⟩ := ThreeLoose.pieces_of_count h hl (by omega)
  exact pieces_eleven h.ks hP (by omega)

/-! ### 5. The accounting of the text -/

theorem accountingTheorem : AccountingTheorem := by
  intro V _ c k m s e hc hk hs h1 h2 h3
  -- one line above the whole table
  set c' := max c 0.0555 with hc'
  have c1 : c ≤ c' := le_max_left _ _
  have c2 : 0.0555 ≤ c' := le_max_right _ _
  have c3 : c' < 0.055595 := max_lt hc (by norm_num)
  set l : ℝ := 0.0622096 - c' with hl
  have key : ∀ v, s v ≤ l * m v + 2 * (0.0155524 - l) * k v := by
    intro v
    obtain ⟨a0, a1, a2⟩ := hs v
    have := hk v
    have mm : (0:ℝ) ≤ m v := Nat.cast_nonneg _
    obtain hv | hv | hv : k v = 0 ∨ k v = 1 ∨ k v = 2 := by omega
    · rw [hv]; have := a0 hv; push_cast; nlinarith
    · have h := a1 hv
      rw [hv]
      rcases Nat.lt_or_ge (m v) 2 with h2 | h2
      · obtain h3 | h3 : m v = 0 ∨ m v = 1 := by omega
        all_goals rw [h3] at h ⊢; norm_num at h ⊢; linarith
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h2
        rw [hj] at h ⊢
        have jj : (0:ℝ) ≤ j := Nat.cast_nonneg _
        rw [Nat.min_eq_right (by omega), Nat.add_sub_cancel_left] at h
        push_cast at h ⊢; nlinarith
    · obtain ⟨h4, h⟩ := a2 hv
      rw [hv]
      generalize m v = n at h h4 ⊢
      interval_cases n <;> simp [Fin.ofNat] at h ⊢ <;> linarith
  have sum := h3.trans (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => key v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at sum
  have e1 : ∑ v, (k v : ℝ) = 33 := by exact_mod_cast h1
  have e2 : ∑ v, (m v : ℝ) = 2 * e := by exact_mod_cast h2
  rw [e1, e2] at sum
  by_contra hlt
  have : (e : ℝ) ≤ 31 := by exact_mod_cast (by omega)
  nlinarith

end SharedWinner
