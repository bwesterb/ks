import BowtieWings.Main

/-!
# Generalisation: any number of bases and any numbers of extra neighbours at the shared rays

`linear`: one inequality for every flat list of bases without a colouring.  `two_each`: with eleven bases, `r ≥ 2`
shared rays with at most two extra neighbours and none with more than four, at least `29 + 2 r` extra pairs.
`thirtyThree_general`: so at least 33; the profiles of math-model 017 are three cases.
-/

open MeasureTheory

namespace BowtieWings

open Classical TriangleRules
open NoFourfold TakeOver
open PatternRule (dir)

open Real TwoStars in
/-- The affine bound at the parameter of `F(2,2)`, with the price of one neighbour. -/
lemma two_num : ∃ w, 0 < w ∧ w < π / 2 ∧ 2 * lossBase w + 2 * lossBeater w ≤ 0.0469875 ∧ 0.0085 ≤ lossBeater w := by
  obtain ⟨w0, w1, e1, e2⟩ := loss_at (z := 760 / 1161) (s := 439 / 1161) (by norm_num) (by norm_num) (by norm_num)
  have hπ := pi_pos
  have h := F_c
  obtain ⟨f1, f2⟩ := SharedWinner.eta_rat (z := 760 / 1161) (s := 439 / 1161) (by norm_num) (by norm_num)
  rw [f2, f1] at h
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  refine ⟨_, w0, w1, ?_, ?_⟩
  · rw [e2, e1]
    refine le_of_mul_le_mul_right ?_ hπ
    rw [show (2 * (1 / 3 - (1 - 760 / 1161) + 2 * (2 / π * (arctan (439 / 1161) - 760 / 1161 * arctan (439 / 1161 / (760 / 1161))))) +
        2 * (2 / π * (arctan (439 / 1161) - 760 / 1161 * arctan (439 / 1161 / (760 / 1161))))) * π =
        2 * (1 / 3 - (1 - 760 / 1161)) * π + 12 * (arctan (439 / 1161) - 760 / 1161 * arctan (439 / 1161 / (760 / 1161))) by
      field_simp; ring]
    norm_num at h p1 p2 ⊢; linarith
  · rw [e1, div_mul_eq_mul_div, le_div_iff₀ hπ]
    norm_num at h p1 p2 ⊢; linarith

open Real TwoStars in
/-- The same at a parameter near that of `F(2,4)`. -/
lemma four_num' : ∃ w, 0 < w ∧ w < π / 2 ∧ 2 * lossBase w + 4 * lossBeater w ≤ 0.0622098 ∧
    0.002624 ≤ lossBeater w ∧ lossBeater w ≤ 0.006624 := by
  obtain ⟨w0, w1, e1, e2⟩ := loss_at (z := 52970000 / 78058209) (s := 21941791 / 78058209) (by norm_num) (by norm_num)
    (by norm_num)
  have hπ := pi_pos
  have h := SharedWinner.num_h.2
  obtain ⟨f1, f2⟩ := SharedWinner.eta_rat (z := 52970000 / 78058209) (s := 21941791 / 78058209) (by norm_num) (by norm_num)
  rw [f2, f1] at h
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  set X := arctan (21941791 / 78058209) - 52970000 / 78058209 * arctan (21941791 / 78058209 / (52970000 / 78058209)) with hX
  refine ⟨_, w0, w1, ?_, ?_, ?_⟩
  · rw [e2, e1]
    refine le_of_mul_le_mul_right ?_ hπ
    rw [show (2 * (1 / 3 - (1 - 52970000 / 78058209) + 2 * (2 / π * X)) + 4 * (2 / π * X)) * π =
        2 * (1 / 3 - (1 - 52970000 / 78058209)) * π + 16 * X by field_simp; ring]
    norm_num at h p1 p2 ⊢; linarith
  · rw [e1, div_mul_eq_mul_div, le_div_iff₀ hπ]
    norm_num at h p1 p2 ⊢; linarith
  · rw [e1, div_mul_eq_mul_div, div_le_iff₀ hπ]
    norm_num at h p1 p2 ⊢; linarith

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

/-- **A shared ray with `d` extra neighbours**, two affine bounds. -/
lemma kept_shared (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) {v : V}
    (hs : Shared T v) : (deg x T v ≤ 1 → dir.real (Kept x T v) ≤ 0.0384875) ∧
    (deg x T v ≤ 4 → dir.real (Kept x T v) ≤ 0.0622098 - (4 - deg x T v) * 0.002624) ∧
    (4 ≤ deg x T v → dir.real (Kept x T v) ≤ 0.0622098 + (deg x T v - 4) * 0.006624) := by
  obtain ⟨s, hs1, -, -, -, vs, -⟩ := id hs
  have b := (bounds x _ T (rays_position hx) hT v ⟨s, hs1, vs⟩).2.1
  rw [beaters_deg hF, two_of_shared hF hs] at b
  have m := measureReal_mono (μ := dir) (kept_sub (x := x) (T := T) v)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, w0, w1, h1, h2⟩ := two_num
    have b := b w w0 w1
    have h : (deg x T v : ℝ) ≤ 1 := by exact_mod_cast h
    push_cast at b; nlinarith
  · obtain ⟨w, w0, w1, h1, h2, h3⟩ := four_num'
    have b := b w w0 w1
    have h : (deg x T v : ℝ) ≤ 4 := by exact_mod_cast h
    push_cast at b; nlinarith
  · obtain ⟨w, w0, w1, h1, h2, h3⟩ := four_num'
    have b := b w w0 w1
    have h : (4:ℝ) ≤ deg x T v := by exact_mod_cast h
    push_cast at b; nlinarith

/-- **One inequality for all flat lists.**  `n` bases, `E` extra pairs, `r` shared rays with at most two extra
neighbours, no colouring:
`1 ≤ 0.0775704 n + 0.005248 E - 0.0106241 r + ∑ (0.0000002 + 0.004 (d - 4)⁺)`, the sum over the other shared rays. -/
theorem linear (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T)
    (hG : GraphUncolourable (orthGraph x) T) :
    1 ≤ 0.0775704 * T.card + 0.005248 * TwoStars.numExtra x T -
      0.0106241 * ((sharedRays T).filter fun c => deg x T c ≤ 2).card +
      ∑ c ∈ (sharedRays T).filter (fun c => ¬deg x T c ≤ 2), (0.0000002 + 0.004 * ((deg x T c - 4 : ℕ) : ℝ)) := by
  have one := kept_ge_one hx hT hF hG
  set P := (T.biUnion id).filter fun v => ¬Shared T v with hP
  set S := (sharedRays T).filter fun c => deg x T c ≤ 2 with hS
  set S' := (sharedRays T).filter fun c => ¬deg x T c ≤ 2 with hS'
  have sh : ∀ {c}, c ∈ S → Shared T c := fun hc => (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).2
  -- per bow-tie: what is left of the joint bound beyond the prices
  have low : ∀ c ∈ S, dir.real (Kept x T c) + ∑ a ∈ leaves T c, dir.real (Kept x T a) ≤
      (0.0517136 + 0.002624 * deg x T c - 0.0106241) + ∑ a ∈ leaves T c, priv (deg x T a) := by
    intro c hc
    have d2 := (Finset.mem_filter.1 hc).2
    rcases Nat.lt_or_ge (deg x T c) 2 with h | h
    · have b := (kept_shared hx hT hF (sh hc)).1 (by omega)
      have : ∑ a ∈ leaves T c, dir.real (Kept x T a) ≤ ∑ a ∈ leaves T c, priv (deg x T a) :=
        Finset.sum_le_sum fun a ha => kept_private hx hT hF (leaf_private hF (sh hc) ha).1 (leaf_private hF (sh hc) ha).2
      have d0 : (0:ℝ) ≤ deg x T c := Nat.cast_nonneg _
      linarith
    · have j := jointBound x T hx hT hF c (two_of_shared hF (sh hc)) d2
      have e : (deg x T c : ℝ) = 2 := by exact_mod_cast le_antisymm d2 h
      rw [e]; linarith
  have high : ∀ c ∈ S', dir.real (Kept x T c) ≤
      0.0517136 + 0.002624 * deg x T c + (0.0000002 + 0.004 * ((deg x T c - 4 : ℕ) : ℝ)) := by
    intro c hc
    have hs := (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).2
    have b := (kept_shared hx hT hF hs).2
    rcases le_total (deg x T c) 4 with h | h
    · have := b.1 h
      rw [Nat.sub_eq_zero_of_le h]; push_cast; linarith
    · have := b.2 h
      rw [Nat.cast_sub h]; push_cast; linarith
  set L := S.biUnion (leaves T) with hL
  have LP : L ⊆ P := by
    intro u hu
    obtain ⟨c, hc, hu⟩ := Finset.mem_biUnion.1 hu
    exact Finset.mem_filter.2 (leaf_private hF (sh hc) hu)
  have dis : (S : Set V).PairwiseDisjoint (leaves T) := fun c hc d hd hcd =>
    leaves_disjoint hF (sh hc) (sh hd) hcd
  have b2 := Finset.sum_le_sum low
  have b3 := Finset.sum_le_sum high
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_biUnion dis, ← Finset.sum_biUnion dis] at b2
  rw [Finset.sum_add_distrib (s := S')] at b3
  have bP : ∑ v ∈ P \ L, dir.real (Kept x T v) ≤ ∑ v ∈ P \ L, priv (deg x T v) :=
    Finset.sum_le_sum fun v hv => by
      have := Finset.mem_filter.1 (Finset.mem_sdiff.1 hv).1
      exact kept_private hx hT hF this.1 this.2
  have s1 := Finset.sum_sdiff (f := fun v => dir.real (Kept x T v)) LP
  have s2 := Finset.sum_sdiff (f := fun v => priv (deg x T v)) LP
  rw [← Finset.sum_filter_add_sum_filter_not (T.biUnion id) (Shared T)] at one
  have s3 : ∑ v ∈ S, dir.real (Kept x T v) + ∑ v ∈ S', dir.real (Kept x T v) =
      ∑ v ∈ (T.biUnion id).filter (Shared T), dir.real (Kept x T v) :=
    Finset.sum_filter_add_sum_filter_not (sharedRays T) (fun c => deg x T c ≤ 2) _
  -- the prices add up
  have p := count_private hT hF
  have s := sum_deg (x := x) (T := T)
  have cS : S.card + S'.card = (sharedRays T).card := Finset.card_filter_add_card_filter_not _
  rw [← Finset.sum_filter_add_sum_filter_not (T.biUnion id) (Shared T)] at s
  have s4 : ∑ v ∈ S, deg x T v + ∑ v ∈ S', deg x T v = ∑ v ∈ (T.biUnion id).filter (Shared T), deg x T v :=
    Finset.sum_filter_add_sum_filter_not (sharedRays T) (fun c => deg x T c ≤ 2) _
  have e2 : ∑ v ∈ P, priv (deg x T v) = P.card * 0.0258568 + 0.002624 * ((∑ v ∈ P, deg x T v : ℕ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by unfold priv; ring
  have e3 : ∑ c ∈ S, (0.0517136 + 0.002624 * (deg x T c : ℝ) - 0.0106241) =
      S.card * 0.0410895 + 0.002624 * ((∑ v ∈ S, deg x T v : ℕ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have e4 : ∑ c ∈ S', (0.0517136 + 0.002624 * (deg x T c : ℝ)) =
      S'.card * 0.0517136 + 0.002624 * ((∑ v ∈ S', deg x T v : ℕ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  rw [e3] at b2
  rw [e4] at b3
  rw [e2] at s2
  rw [← s4] at s
  rw [← cS] at p
  have p' : (P.card : ℝ) + 2 * (S.card + S'.card) = 3 * T.card := by exact_mod_cast p
  have s' : ((∑ v ∈ S, deg x T v : ℕ) : ℝ) + ((∑ v ∈ S', deg x T v : ℕ) : ℝ) + ((∑ v ∈ P, deg x T v : ℕ) : ℝ) =
      2 * TwoStars.numExtra x T := by exact_mod_cast s
  beta_reduce at s1 s2
  linarith

/-- **Eleven bases**, no shared ray with more than four extra neighbours, `r ≥ 2` of them with at most two: at least
`29 + 2 r` extra pairs. -/
theorem two_each (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T)
    (h11 : T.card = 11) (hG : GraphUncolourable (orthGraph x) T) (h4 : ∀ c ∈ sharedRays T, deg x T c ≤ 4)
    (h2 : 2 ≤ ((sharedRays T).filter fun c => deg x T c ≤ 2).card) :
    29 + 2 * ((sharedRays T).filter fun c => deg x T c ≤ 2).card ≤ TwoStars.numExtra x T := by
  have l := linear hx hT hF hG
  have p := count_private hT hF
  have c := Finset.card_filter_le (sharedRays T) fun c => ¬deg x T c ≤ 2
  have e : ∑ c ∈ (sharedRays T).filter (fun c => ¬deg x T c ≤ 2), (0.0000002 + 0.004 * ((deg x T c - 4 : ℕ) : ℝ)) ≤
      16 * 0.0000002 := by
    rw [Finset.sum_congr rfl fun c hc => by
      rw [Nat.sub_eq_zero_of_le (h4 c (Finset.mem_filter.1 hc).1), Nat.cast_zero, mul_zero, add_zero],
      Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    exact_mod_cast (by omega : _ ≤ 16)
  have h2' : (2:ℝ) ≤ ((sharedRays T).filter fun c => deg x T c ≤ 2).card := by exact_mod_cast h2
  by_contra hc
  have : (TwoStars.numExtra x T : ℝ) + 1 ≤ 29 + 2 * ((sharedRays T).filter fun c => deg x T c ≤ 2).card := by
    exact_mod_cast (by omega)
  rw [h11] at l
  push_cast at l
  linarith

/-- At least 33 extra pairs in all these cases; the profiles of 017 are three of them. -/
theorem thirtyThree_general (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T)
    (h11 : T.card = 11) (hG : GraphUncolourable (orthGraph x) T) (h4 : ∀ c ∈ sharedRays T, deg x T c ≤ 4)
    (h2 : 2 ≤ ((sharedRays T).filter fun c => deg x T c ≤ 2).card) : 33 ≤ TwoStars.numExtra x T := by
  have := two_each hx hT hF h11 hG h4 h2
  omega

end BowtieWings
