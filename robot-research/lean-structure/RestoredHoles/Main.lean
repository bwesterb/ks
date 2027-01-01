import RestoredHoles.Count

/-!
# The theorem of 062h
-/

open MeasureTheory Finset TriangleRules FrameCover SeventyTwo HoleLimits
open scoped InnerProductSpace ENNReal
open Classical
namespace RestoredHoles

/-- The slots of a ray that is not exceptional, by its two halves. -/
theorem num_table {d κ : ℕ} (hκ : κ = 2 ∨ κ = 3) (hd : d = κ + 2 ∨ d = κ + 3) :
    (d = 4 ∨ d = 5 ∨ d = 6) ∧ (d = 4 → ∀ j < d, num d κ j = 2) ∧ (d = 5 → ∑ j ∈ range d, (if num d κ j = 1 then 1 else 0) = 2 ∧
      ∑ j ∈ range d, (if num d κ j = 2 then 1 else 0) = 1) ∧ (d = 6 → ∀ j < d, num d κ j = 0) := by
  rcases hκ with rfl | rfl <;> rcases hd with rfl | rfl <;> decide

theorem num_le (d κ j : ℕ) : num d κ j ≤ 2 := by unfold num; split_ifs <;> omega

/-- The total allowance. -/
theorem allowance : 42 * ka + 18 * kb - 3 < 5240 * mil := by unfold ka kb mil; norm_num

theorem ofReal_bound {κ : Type} (C : Finset κ) (φ : κ → ℝ) {M : ℝ} (h : 3 + ∑ c ∈ C, ENNReal.ofReal (φ c) ≤ ENNReal.ofReal M) :
    3 + ∑ c ∈ C, φ c ≤ M := by
  have e : 3 + ∑ c ∈ C, ENNReal.ofReal (φ c) = ENNReal.ofReal (3 + ∑ c ∈ C, max (φ c) 0) := by
    rw [ENNReal.ofReal_add (by norm_num) (sum_nonneg fun c _ => le_max_right _ _), ENNReal.ofReal_sum_of_nonneg fun c _ => le_max_right _ _]
    congr 1
    · norm_num
    · refine sum_congr rfl fun c _ => ?_
      rcases le_total 0 (φ c) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  have p : 0 ≤ ∑ c ∈ C, max (φ c) 0 := sum_nonneg fun c _ => le_max_right _ _
  have q : ∑ c ∈ C, φ c ≤ ∑ c ∈ C, max (φ c) 0 := sum_le_sum fun c _ => le_max_left _ _
  rw [e, ENNReal.ofReal_le_ofReal_iff'] at h
  rcases h with h | h <;> linarith

open Seq in
theorem sixtyNine : SixtyNine := by
  rintro ⟨U, F, c45, c30, w, T, R⟩ V _ x hx h30 hc h69
  rcases Nat.lt_or_ge (angles x) 69 with lt | ge
  · exact part3 T.toLossTable V x hx h30 hc (by omega)
  have a69 : angles x = 69 := le_antisymm h69 ge
  by_contra hno
  obtain ⟨μ, hμ⟩ := exists_uniform
  have m0 : 0 < mil := by unfold mil; norm_num
  have hp := Real.pi_pos
  set G := orthGraph x with hG
  choose d κ nb τ f g h S using fun v => exists_seq hx (hc v)
  have dd : ∀ v, G.degree v = d v := fun v => (S v).card
  have sd : ∑ v, d v = 138 := by
    have := sum_deg (x := x); rw [a69] at this
    exact (sum_congr rfl fun v _ => ((S v).card).symm).trans (this.trans (by norm_num))
  let gp : V → ℕ → ℝ := fun v => gap (τ v)
  have gp0 : ∀ v, ∀ i < d v, 0 < gp v i := fun v i hi => (S v).gap_pos hi
  let sav : V → ℝ := fun v => (6 - (d v : ℝ)) * ka + (d v - 4) * kb - ∑ i ∈ range (d v), U (gp v i)
  have tot : ∑ v, sav v = 42 * ka + 18 * kb - ∑ v, ∑ i ∈ range (d v), U (gp v i) := by
    have sdR : ∑ v, (d v : ℝ) = 138 := by exact_mod_cast sd
    simp only [sav, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, card_univ, h30, sdR, nsmul_eq_mul]
    push_cast; ring
  have U0 : ∀ v, ∀ i ∈ range (d v), 0 ≤ U (gp v i) := fun v i hi => by
    have a := T.at22'
    have j := T.bound _ (gp0 v i (mem_range.1 hi)).le
    refine le_trans ?_ j
    rw [Q_eq]
    refine div_nonneg (integral_nonneg_of_ae ?_) (by positivity)
    filter_upwards [ae_gen] with p hp using le_min (gp0 v i (mem_range.1 hi)).le (ell_nonneg hp)
  have erased : ∑ v, μ (Er x v) ≤ ENNReal.ofReal (∑ v, ∑ i ∈ range (d v), U (gp v i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun v _ => sum_nonneg (U0 v)]
    exact sum_le_sum fun v _ => (S v).erase T.toLossTable hμ
  -- the two halves of each ray
  have hκ : ∀ v, 1 ≤ κ v ∧ 1 ≤ d v - κ v ∧ κ v + (d v - κ v) = d v := fun v => by have := (S v).pos; omega
  let s1 : V → ℝ := fun v => allow (κ v) - ∑ i ∈ range (κ v), U (gp v i)
  let s2 : V → ℝ := fun v => allow (d v - κ v) - ∑ i ∈ range (d v - κ v), U (gp v (κ v + i))
  have s12 : ∀ v, sav v = s1 v + s2 v := fun v => by
    have e := sum_range_add (fun i => U (gp v i)) (κ v) (d v - κ v)
    rw [(hκ v).2.2] at e
    have c : (d v : ℝ) = κ v + ((d v - κ v : ℕ) : ℝ) := by exact_mod_cast (hκ v).2.2.symm
    simp only [sav, s1, s2, allow]; rw [e, c]; ring
  have g1 : ∀ v, (∀ i < κ v, 0 < gp v i) ∧ ∑ i ∈ range (κ v), gp v i = Real.pi / 2 := fun v => by
    refine ⟨fun i hi => gp0 v i (hi.trans (S v).pos.2), ?_⟩
    simp only [gp, gap]; rw [sum_range_sub (τ v), (S v).tk, (S v).t0, sub_zero]
  have g2 : ∀ v, (∀ i < d v - κ v, 0 < gp v (κ v + i)) ∧ ∑ i ∈ range (d v - κ v), gp v (κ v + i) = Real.pi / 2 := fun v => by
    refine ⟨fun i hi => gp0 v _ (by omega), ?_⟩
    have := sum_range_sub (fun i => τ v (κ v + i)) (d v - κ v)
    simp only [gp, gap, add_assoc]
    rw [this, (hκ v).2.2, add_zero, (S v).td, (S v).tk]; ring
  have n1 : ∀ v, 0 ≤ s1 v := fun v => sub_nonneg.2 (half_le T.toLossTable (hκ v).1 (g1 v).1 (g1 v).2)
  have n2 : ∀ v, 0 ≤ s2 v := fun v => sub_nonneg.2 (half_le T.toLossTable (hκ v).2.1 (g2 v).1 (g2 v).2)
  have n12 : ∀ v, 0 ≤ sav v := fun v => by rw [s12]; exact add_nonneg (n1 v) (n2 v)
  have small : ∑ v, sav v < 5240 * mil := by
    have := ofReal_bound (κ := V) ∅ (fun _ => 0) (M := ∑ v, ∑ i ∈ range (d v), U (gp v i)) (by
      have := mean_restored hμ hno (κ := V) ∅ id (fun _ => ∅) (by simp) (by simp) (by simp)
      simpa using this.trans erased)
    rw [sum_empty] at this; rw [tot]; linarith [allowance]
  have small1 : ∀ v, sav v < 5240 * mil := fun v => (single_le_sum (f := sav) (fun v _ => n12 v) (mem_univ v)).trans_lt small
  have k1 : ∀ v, κ v = 2 ∨ κ v = 3 ∨ κ v = 4 := fun v => by
    have a := (hκ v).1
    by_contra no
    have b := half_big T (k := κ v) (by omega) (g1 v).1 (g1 v).2
    have := small1 v; rw [s12] at this
    have := n2 v; simp only [s1] at *; linarith
  have k2 : ∀ v, d v - κ v = 2 ∨ d v - κ v = 3 ∨ d v - κ v = 4 := fun v => by
    have a := (hκ v).2.1
    by_contra no
    have b := half_big T (k := d v - κ v) (by omega) (g2 v).1 (g2 v).2
    have := small1 v; rw [s12] at this
    have := n1 v; simp only [s2] at *; linarith
  have q1 : ∀ v, κ v = 4 → 3776 * mil ≤ s1 v := fun v e => by
    have a := g1 v; rw [e] at a
    have := half_four T a.1 a.2
    simp only [s1]; rw [e]; linarith
  have q2 : ∀ v, d v - κ v = 4 → 3776 * mil ≤ s2 v := fun v e => by
    have a := g2 v; rw [e] at a
    have := half_four T a.1 a.2
    simp only [s2]; rw [e]; linarith
  -- the exceptional ray
  let Ex : Finset V := univ.filter fun v => κ v = 4 ∨ d v - κ v = 4
  have mE : ∀ v, v ∈ Ex ↔ κ v = 4 ∨ d v - κ v = 4 := fun v => by simp [Ex]
  have sE : ∀ v ∈ Ex, 3776 * mil ≤ sav v := fun v hv => by
    rw [s12]
    rcases (mE v).1 hv with k | k
    · linarith [q1 v k, n2 v]
    · linarith [q2 v k, n1 v]
  have cE : Ex.card ≤ 1 := by
    by_contra lt
    have a := card_nsmul_le_sum Ex sav _ sE
    have b := sum_le_sum_of_subset_of_nonneg (subset_univ Ex) (f := sav) fun v _ _ => n12 v
    have c : (2 : ℝ) ≤ Ex.card := by exact_mod_cast (by omega : 2 ≤ Ex.card)
    rw [nsmul_eq_mul] at a
    have := mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 3776 * mil)
    linarith
  have dE : ∀ v ∈ Ex, d v = 6 ∨ d v = 7 := fun v hv => by
    have a := k1 v; have b := k2 v; have c := (mE v).1 hv
    by_contra no
    have h1 : κ v = 4 := by omega
    have h2 : d v - κ v = 4 := by omega
    have := small1 v; rw [s12] at this
    linarith [q1 v h1, q2 v h2]
  have nE : ∀ v, v ∉ Ex → (κ v = 2 ∨ κ v = 3) ∧ (d v = κ v + 2 ∨ d v = κ v + 3) := fun v hv => by
    have a := k1 v; have b := k2 v; have c := fun k => hv ((mE v).2 k); have e := hκ v
    by_contra z; exact c (by omega)
  -- slots
  have exi : ∀ v y, ∃ i, G.Adj v y → i < d v ∧ nb v i = y := fun v y => by
    by_cases a : G.Adj v y
    · obtain ⟨i, h1, h2⟩ := (S v).surj y a; exact ⟨i, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun k => absurd k a⟩
  choose idx hidx using exi
  have idx_nb : ∀ v, ∀ j < d v, idx v (nb v j) = j := fun v j hj => by
    have := hidx v (nb v j) ((S v).adj j hj.le)
    exact (S v).inj' this.1 hj this.2
  have sumN : ∀ v (Ψ : V → ℕ → ℝ), ∑ y ∈ G.neighborFinset v, Ψ y (idx v y) = ∑ j ∈ range (d v), Ψ (nb v j) j := fun v Ψ => by
    rw [(S v).sum_nb fun y => Ψ y (idx v y)]
    exact sum_congr rfl fun j hj => by rw [idx_nb v j (mem_range.1 hj)]
  have sumNn : ∀ v (Ψ : ℕ → ℕ), ∑ y ∈ G.neighborFinset v, Ψ (idx v y) = ∑ j ∈ range (d v), Ψ j := fun v Ψ => by
    rw [(S v).sum_nb fun y => Ψ (idx v y)]
    exact sum_congr rfl fun j hj => by rw [idx_nb v j (mem_range.1 hj)]
  let nu : V → V → ℕ := fun v y => if v ∈ Ex then 0 else num (d v) (κ v) (idx v y)
  have nu2 : ∀ v y, nu v y ≤ 2 := fun v y => by
    simp only [nu]; split_ifs
    exacts [Nat.zero_le _, num_le _ _ _]
  have cnt := count (G := G) (s := nu) (Ex := Ex) h30 (by rw [← sd]; exact sum_congr rfl fun v _ => dd v) cE nu2
    (fun v hv => by rw [dd]; exact (num_table (nE v hv).1 (nE v hv).2).1)
    (fun v hv h4 y a => by
      simp only [nu]; rw [if_neg hv]
      exact (num_table (nE v hv).1 (nE v hv).2).2.1 ((dd v).symm.trans h4) _ (hidx v y a).1)
    (fun v hv h5 => by
      have t := (num_table (nE v hv).1 (nE v hv).2).2.2.1 ((dd v).symm.trans h5)
      simp only [nu, if_neg hv]
      rw [card_filter, card_filter]
      exact ⟨(sumNn v fun j => if num (d v) (κ v) j = 1 then 1 else 0).trans t.1, (sumNn v fun j => if num (d v) (κ v) j = 2 then 1 else 0).trans t.2⟩)
    (fun v hv h6 y a => by
      simp only [nu]; rw [if_neg hv]
      exact (num_table (nE v hv).1 (nE v hv).2).2.2.2 ((dd v).symm.trans h6) _ (hidx v y a).1)
    (fun v hv => ⟨fun y => if_pos hv, by rw [dd]; exact dE v hv⟩) (fun A => DenseStarts.hand_bound hx A)
  -- the comparisons
  have pex : ∀ v y, ∃ (X Y : Bool → E) (N : E), G.Adj v y → (∀ ρ, X (!ρ) = -X ρ) ∧ (∀ σ, Y (!σ) = -Y σ) ∧
      (∀ σ ρ, Orthonormal ℝ ![X ρ, Y σ, N]) ∧ ∀ σ ρ a, a ≤ gp v (side (d v) (idx v y) σ) → Real.pi / 18 ≤ gp v (side (d v) (idx v y) (!σ)) →
        ∀ u ∈ Evt (X ρ) (Y σ) N a (gp y (side (d y) (idx y v) ρ)), Res x u v ∧ ∀ w, Conf x u v w → w = y := fun v y => by
    by_cases a : G.Adj v y
    · obtain ⟨X, Y, N, H⟩ := pair (S v) (S y) (hidx v y a).1 (hidx y v a.symm).1 (hidx v y a).2 (hidx y v a.symm).2
      exact ⟨X, Y, N, fun _ => H⟩
    · exact ⟨fun _ => 0, fun _ => 0, 0, fun k => absurd k a⟩
  choose X Y N hXY using pex
  -- long and short gaps at a slot
  let lg : V → V → Bool → Bool := fun v y σ => lng (d v) (κ v) (side (d v) (idx v y) σ)
  let gs : V → V → Bool → ℝ := fun v y σ => gp v (side (d v) (idx v y) σ)
  let sl : ℝ → ℝ := fun A => U (Real.pi / 4) + c45 * (A - Real.pi / 4) - U A
  have sl0 : ∀ A, 0 ≤ A → 0 ≤ sl A := fun A hA => by have := R.line45 A hA; simp only [sl]; linarith
  let OK : V → V → Bool → Bool → Prop := fun v y σ ρ => ((v ∉ Ex ∧ y ∉ Ex) ∧ G.Adj v y) ∧ (lg v y σ = true ∧ lg y v ρ = false) ∧
    Real.pi / 18 ≤ gs v y (!σ) ∧ gs y v ρ < Real.pi / 3
  let val : V → V → Bool → Bool → ℝ := fun v y σ ρ => F (min (gs v y σ) (Real.pi / 3)) (gs y v ρ)
  let C : Finset (V × V × Bool × Bool) := univ.filter fun c => OK c.1 c.2.1 c.2.2.1 c.2.2.2
  have gs0 : ∀ v y σ, G.Adj v y → 0 < gs v y σ := fun v y σ a => gp0 v _ ((S v).side_lt (hidx v y a).1 σ)
  have gs90 : ∀ v y σ, G.Adj v y → gs v y σ < Real.pi / 2 := fun v y σ a => by
    have i := (S v).side_lt (hidx v y a).1 σ
    have e1 := (hκ v)
    have kk := k1 v; have kk' := k2 v
    have two : ∀ (k : ℕ) (u : ℕ → ℝ), 2 ≤ k → (∀ i < k, 0 < u i) → ∑ i ∈ range k, u i = Real.pi / 2 → ∀ i < k, u i < Real.pi / 2 := by
      intro k u hk h0 hs i hi
      rw [← hs]
      obtain ⟨j, hj, n⟩ : ∃ j < k, j ≠ i := by
        by_cases h : i = 0
        exacts [⟨1, by omega, by omega⟩, ⟨0, by omega, by omega⟩]
      exact single_lt_sum n (mem_range.2 hi) (mem_range.2 hj) (h0 j hj) fun l hl _ => (h0 l (mem_range.1 hl)).le
    rcases Nat.lt_or_ge (side (d v) (idx v y) σ) (κ v) with l | l
    · exact two _ _ (by omega) (g1 v).1 (g1 v).2 _ l
    · have := two _ _ (by omega : 2 ≤ d v - κ v) (g2 v).1 (g2 v).2 (side (d v) (idx v y) σ - κ v) (by omega)
      rw [show κ v + (side (d v) (idx v y) σ - κ v) = side (d v) (idx v y) σ by omega] at this; exact this
  have long10 : ∀ v y σ, v ∉ Ex → G.Adj v y → lg v y σ = true → Real.pi / 18 ≤ gs v y σ := by
    intro v y σ hv a hl
    have i := (S v).side_lt (hidx v y a).1 σ
    have pairg : ∀ (u : ℕ → ℝ), (∀ i < 2, 0 < u i) → ∑ i ∈ range 2, u i = Real.pi / 2 → ∑ i ∈ range 2, U (u i) > ka - 5240 * mil →
        ∀ i < 2, Real.pi / 18 ≤ u i := by
      intro u h0 hs hU i hi
      rw [sum_range_succ, sum_range_one] at hs hU
      by_contra k; push Not at k
      interval_cases i
      · linarith [two_small T (h0 0 (by norm_num)) (h0 1 (by norm_num)) hs k]
      · linarith [two_small T (h0 1 (by norm_num)) (h0 0 (by norm_num)) (by linarith) k]
    have a2 : allow 2 = ka := by unfold allow; push_cast; ring
    have sm := small1 v; rw [s12] at sm
    have hl' : (if side (d v) (idx v y) σ < κ v then decide (κ v = 2) else decide (d v = κ v + 2)) = true := hl
    change Real.pi / 18 ≤ gp v (side (d v) (idx v y) σ)
    generalize side (d v) (idx v y) σ = i' at *
    split_ifs at hl' with l
    · have e := of_decide_eq_true hl'
      have a := g1 v; rw [e] at a l
      have b := n2 v
      refine pairg _ a.1 a.2 ?_ _ l
      simp only [s1] at sm; rw [e, a2] at sm; linarith
    · have e : d v - κ v = 2 := by have := of_decide_eq_true hl'; omega
      have a := g2 v; rw [e] at a
      have b := n1 v
      have := pairg _ a.1 a.2 (by simp only [s2] at sm; rw [e, a2] at sm; linarith) (i' - κ v) (by omega)
      rwa [show κ v + (i' - κ v) = i' by omega] at this
  have gain : 3 + ∑ c ∈ C, val c.1 c.2.1 c.2.2.1 c.2.2.2 ≤ ∑ v, ∑ i ∈ range (d v), U (gp v i) := by
    refine ofReal_bound C _ (le_trans ?_ erased)
    let Ev : V × V × Bool × Bool → Set (Fin 3 → E) := fun c =>
      Evt (X c.1 c.2.1 c.2.2.2) (Y c.1 c.2.1 c.2.2.1) (N c.1 c.2.1) (min (gs c.1 c.2.1 c.2.2.1) (Real.pi / 3)) (gs c.2.1 c.1 c.2.2.2)
    refine le_trans (add_le_add le_rfl (sum_le_sum fun c hc => ?_)) (mean_restored hμ hno C Prod.fst Ev (fun c _ => meas_Evt _ _ _ _ _) ?_ ?_)
    · obtain ⟨v, y, σ, ρ⟩ := c
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6, h7⟩ := (mem_filter.1 hc).2
      have o := (hXY v y h3).2.2.1 σ ρ
      change _ ≤ μ (Evt (X v y ρ) (Y v y σ) (N v y) _ _)
      rw [chance_eq hμ o]
      exact R.chance μ hμ _ _ (le_min (long10 v y σ h1 h3 h4) (by linarith)) (min_le_right _ _) (gs0 y v ρ h3.symm) h7
    · rintro ⟨v, y, σ, ρ⟩ hc e he
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6, h7⟩ := (mem_filter.1 hc).2
      exact ((hXY v y h3).2.2.2 σ ρ _ (min_le_left _ _) h6 e he).1
    · rintro ⟨v, y, σ, ρ⟩ hc ⟨v', y', σ', ρ'⟩ hc' n (rfl : v = v') e he he'
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6, h7⟩ := (mem_filter.1 hc).2
      obtain ⟨⟨⟨h1', h2'⟩, h3'⟩, ⟨h4', h5'⟩, h6', h7'⟩ := (mem_filter.1 hc').2
      obtain ⟨⟨-, z, z1, -⟩, r1⟩ := (hXY v y h3).2.2.2 σ ρ _ (min_le_left _ _) h6 e he
      obtain ⟨-, r2⟩ := (hXY v y' h3').2.2.2 σ' ρ' _ (min_le_left _ _) h6' e he'
      obtain rfl : y = y' := (r1 z z1).symm.trans (r2 z z1)
      obtain ⟨hX, hY, -⟩ := hXY v y h3
      refine sign_excl he he' ?_
      have bb : ∀ a b : Bool, b = a ∨ b = !a := by decide
      rcases bb σ σ' with rfl | rfl <;> rcases bb ρ ρ' with rfl | rfl
      · exact absurd rfl n
      · exact Or.inl ⟨hX _, Or.inl rfl⟩
      · exact Or.inr ⟨Or.inl rfl, hY _⟩
      · exact Or.inl ⟨hX _, Or.inr (hY _)⟩
  -- what one comparison brings
  let los : V → V → Bool → ℝ := fun v y σ => if gs v y (!σ) < Real.pi / 18 then 560 * mil else 0
  have one : ∀ v y σ ρ, (v ∉ Ex ∧ y ∉ Ex) ∧ G.Adj v y → lg v y σ = true → lg y v ρ = false →
      w (gs y v ρ) - (sl (gs v y σ) / 2 + los v y σ) / 2 ≤ if OK v y σ ρ then val v y σ ρ else 0 := by
    intro v y σ ρ h1 h2 h3
    have a1 := gs0 v y σ h1.2; have a2 := gs90 v y σ h1.2; have a3 := long10 v y σ h1.1.1 h1.2 h2
    have b1 := gs0 y v ρ h1.2.symm; have b2 := gs90 y v ρ h1.2.symm
    have c0 := sl0 _ a1.le
    by_cases o : gs v y (!σ) < Real.pi / 18
    · rw [if_neg fun k => absurd k.2.2.1 (not_le.2 o)]
      have := R.w_le (gs y v ρ)
      simp only [los]; rw [if_pos o]; linarith
    have l0 : los v y σ = 0 := if_neg o
    rw [l0]
    by_cases t : gs y v ρ < Real.pi / 3
    · rw [if_pos ⟨h1, ⟨h2, h3⟩, not_lt.1 o, t⟩]
      have := R.w_low _ _ a3 a2 b1 t
      simp only [val, sl] at this ⊢; linarith
    · rw [if_neg fun k => t k.2.2.2]
      have := R.w_high _ _ a3 a2 (not_lt.1 t) b2
      simp only [sl]; linarith
  let W : V → V → ℝ := fun y v => ∑ ρ : Bool, if lg y v ρ then 0 else w (gs y v ρ)
  let Z : V → V → ℝ := fun v y => ∑ σ : Bool, if lg v y σ then sl (gs v y σ) / 2 + los v y σ else 0
  have los0 : ∀ v y σ, 0 ≤ los v y σ := fun v y σ => by simp only [los]; split_ifs <;> positivity
  have Z0 : ∀ v y, G.Adj v y → 0 ≤ Z v y := fun v y a => sum_nonneg fun σ _ => by
    split_ifs
    · have := sl0 _ (gs0 v y σ a).le; have := los0 v y σ; positivity
    · exact le_rfl
  let Φ : V → V → ℝ := fun v y => ∑ σ : Bool, ∑ ρ : Bool, if OK v y σ ρ then val v y σ ρ else 0
  have sumC : ∑ c ∈ C, val c.1 c.2.1 c.2.2.1 c.2.2.2 = ∑ v, ∑ y, Φ v y := by
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type]
  have pt1 : ∀ v y, (if y ∉ Ex ∧ G.Adj y v then (nu v y : ℝ) * W y v else 0) - (if v ∉ Ex ∧ G.Adj v y then Z v y else 0) ≤ Φ v y := by
    intro v y
    by_cases a : G.Adj v y
    swap
    · have a' : ¬G.Adj y v := fun k => a k.symm
      have : Φ v y = 0 := sum_eq_zero fun σ _ => sum_eq_zero fun ρ _ => if_neg fun k => a k.1.2
      rw [this, if_neg fun k => a' k.2, if_neg fun k => a k.2, sub_zero]
    by_cases hv : v ∈ Ex
    · have : Φ v y = 0 := sum_eq_zero fun σ _ => sum_eq_zero fun ρ _ => if_neg fun k => k.1.1.1 hv
      have n0 : nu v y = 0 := if_pos hv
      have : (if y ∉ Ex ∧ G.Adj y v then (nu v y : ℝ) * W y v else 0) = 0 := by rw [n0]; simp
      rw [this, if_neg (show ¬(v ∉ Ex ∧ G.Adj v y) from fun k => k.1 hv)]; linarith
    by_cases hy : y ∈ Ex
    · have : Φ v y = 0 := sum_eq_zero fun σ _ => sum_eq_zero fun ρ _ => if_neg fun k => k.1.1.2 hy
      rw [this, if_neg fun k => k.1 hy, if_pos ⟨hv, a⟩]; linarith [Z0 v y a]
    rw [if_pos ⟨hy, a.symm⟩, if_pos ⟨hv, a⟩]
    have o := fun σ ρ => one v y σ ρ ⟨⟨hv, hy⟩, a⟩
    have bad : ∀ σ ρ, lg v y σ = false ∨ lg y v ρ = true → (if OK v y σ ρ then val v y σ ρ else 0) = 0 := fun σ ρ k => if_neg fun c => by
      rcases k with k | k
      · rw [c.2.1.1] at k; exact absurd k (by decide)
      · rw [c.2.1.2] at k; exact absurd k (by decide)
    have zz : ∀ σ, lg v y σ = true → 0 ≤ sl (gs v y σ) / 2 + los v y σ := fun σ _ => by
      have := sl0 _ (gs0 v y σ a).le; have := los0 v y σ; positivity
    have nuv : nu v y = (if lg v y true then 1 else 0) + if lg v y false then 1 else 0 := by simp only [nu]; rw [if_neg hv]; rfl
    simp only [Φ, W, Z, Fintype.sum_bool, nuv]
    have o11 := o true true; have o10 := o true false; have o01 := o false true; have o00 := o false false
    have b11 := bad true true; have b10 := bad true false; have b01 := bad false true; have b00 := bad false false
    have z1 := zz true; have z0 := zz false
    have tf : ∀ b : Bool, b = true ∨ b = false := by decide
    rcases tf (lg v y true) with h1 | h1 <;> rcases tf (lg v y false) with h2 | h2 <;> rcases tf (lg y v true) with h3 | h3 <;>
      rcases tf (lg y v false) with h4 | h4 <;>
      simp only [h1, h2, h3, h4, true_or, or_true, or_self, reduceCtorEq, false_implies, true_implies] at o11 o10 o01 o00 b11 b10 b01 b00 z1 z0 <;>
      simp only [h1, h2, h3, h4, ite_true, Bool.false_eq_true, ite_false] <;> push_cast <;> linarith
  have nbs : ∀ (v : V) (φ : V → ℝ), ∑ y, (if v ∉ Ex ∧ G.Adj v y then φ y else 0) = if v ∉ Ex then ∑ y ∈ G.neighborFinset v, φ y else 0 := fun v φ => by
    by_cases hv : v ∈ Ex
    · simp [hv]
    · rw [if_pos hv, ← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
      ext y; simp [hv]
  have sumΦ : ∑ v ∈ univ.filter (fun v => v ∉ Ex), (∑ y ∈ G.neighborFinset v, (nu y v : ℝ) * W v y - ∑ y ∈ G.neighborFinset v, Z v y) ≤ ∑ v, ∑ y, Φ v y := by
    have a := sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => sum_le_sum fun y (_ : y ∈ (univ : Finset V)) => pt1 v y
    simp only [sum_sub_distrib] at a
    rw [sum_comm (f := fun v y => if y ∉ Ex ∧ G.Adj y v then (nu v y : ℝ) * W y v else 0)] at a
    rw [sum_congr rfl fun v _ => nbs v fun y => (nu y v : ℝ) * W v y, sum_congr rfl fun v _ => nbs v (Z v), ← sum_filter, ← sum_filter] at a
    rw [sum_sub_distrib]; exact a
  -- one ray
  have rays : ∀ v ∈ univ.filter (fun v => v ∉ Ex), ((∑ y ∈ G.neighborFinset v, earn (nu v y) (nu y v) : ℤ) : ℝ) * mil ≤
      sav v + (∑ y ∈ G.neighborFinset v, (nu y v : ℝ) * W v y - ∑ y ∈ G.neighborFinset v, Z v y) := by
    intro v hv
    have hv := (mem_filter.1 hv).2
    have k := ray R T (nE v hv).1 (nE v hv).2 (S v).t0 (S v).tk (S v).td (S v).step (small1 v) (n := fun j => nu (nb v j) v) fun j => nu2 _ _
    have e1 : ((∑ y ∈ G.neighborFinset v, earn (nu v y) (nu y v) : ℤ) : ℝ) = ∑ j ∈ range (d v), ((earn (num (d v) (κ v) j) (nu (nb v j) v) : ℤ) : ℝ) := by
      push_cast
      have := sumN v fun y j => ((earn (num (d v) (κ v) j) (nu y v) : ℤ) : ℝ)
      rw [← this]; refine sum_congr rfl fun y _ => ?_
      simp only [nu, if_neg hv]
    have e2 := sumN v fun y j => (nu y v : ℝ) * ∑ ρ : Bool, if lng (d v) (κ v) (side (d v) j ρ) then 0 else w (gp v (side (d v) j ρ))
    have e3 := sumN v fun _ j => ∑ σ : Bool, if lng (d v) (κ v) (side (d v) j σ) then sl (gp v (side (d v) j σ)) / 2 +
      (if gp v (side (d v) j (!σ)) < Real.pi / 18 then 560 * mil else 0) else 0
    rw [e1]
    refine k.trans (le_of_eq ?_)
    rw [add_sub_assoc]
    change sav v + _ = _
    congr 1
    exact congrArg₂ (· - ·) e2.symm e3.symm
  have fin := sum_le_sum rays
  rw [← sum_mul, sum_add_distrib, ← Int.cast_sum] at fin
  have fE : (3776 * (Ex.card : ℝ)) * mil ≤ ∑ v ∈ Ex, sav v := by
    have := card_nsmul_le_sum Ex sav _ sE
    rw [nsmul_eq_mul] at this; linarith
  have spl : ∑ v ∈ Ex, sav v + ∑ v ∈ univ.filter (fun v => v ∉ Ex), sav v = ∑ v, sav v := by
    have := sum_filter_add_sum_filter_not univ (fun v => v ∈ Ex) sav
    rwa [filter_mem_eq_inter, univ_inter] at this
  have cntR := mul_le_mul_of_nonneg_right ((Int.cast_le (R := ℝ)).2 cnt) m0.le
  rw [Int.cast_add, add_mul] at cntR
  push_cast at cntR fin
  rw [sumC] at gain
  have := allowance
  linarith

end RestoredHoles
