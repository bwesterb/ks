import FrameForest.Link

/-!
# At most `n - 20` starting rays (math-model 033b)

The proof follows the text for 12 and 13 bases with the graph theory replaced by one lemma
(`Sparse.excess`), and is shorter for eleven bases: see `NOTES.txt`.
-/

open scoped InnerProductSpace
open Classical TriangleRules
open NoFourfold (through)
open FlatBudget (sharedIn numShared numPairs)

namespace FrameForest

variable {V : Type} [Fintype V] {x : V → E}

/-- What the theorem says about one frame `b`: at most `n - 20` interior rays and the axes give
everything. -/
def Good20 (x : V → E) (b : Fin 3 → V) : Prop :=
  ∃ S : Finset V, (∀ v ∈ S, Inner (orthGraph x) b v) ∧ S.card + 20 ≤ Fintype.card V ∧
    ∀ v, Gen (orthGraph x) (Set.range b ∪ S) v

/-- The assumptions, collected. -/
structure Sys (x : V → E) : Prop where
  rays : BowTies.IsRays x
  crit : Critical (orthGraph x)
  flat : ∀ v, k (orthGraph x) v ≤ 2

namespace Sys
variable (h : Sys x)
include h

lemma cov (v : V) : ∃ t ∈ bases (orthGraph x), v ∈ t := by
  obtain ⟨a, c, h1, h2, h3⟩ := h.crit.in_triangle v
  exact ⟨_, tri_mem_bases h1 h2 h3, by simp⟩

lemma sq : NoSquare (orthGraph x) := noSquare h.rays

lemma ring : FlatFits.NoShortRing (H x) := (places h.rays).noShortRing (flat_of h.flat)

lemma deg3 (t : Bs x) : (H x).degree t ≤ 3 := (places h.rays).degree_le (flat_of h.flat) t

lemma noA : ¬(FlatFits.obsA.IsContained (H x)) := fun hA =>
  FlatFits.no_flat_system (flat_of h.flat) (Or.inl hA) x (places h.rays)

lemma count : Fintype.card V + (H x).edgeFinset.card = 3 * Fintype.card (Bs x) := by
  rw [count_rays h.rays h.flat h.cov]; simp

/-- A frame with enough: nothing stuck and `T + D ≥ 18`. -/
lemma finish {b : Fin 3 → V} (hb : IsFrame (orthGraph x) b) (hs : ∀ C, ¬Stuck (orthGraph x) b C)
    (hD : 18 ≤ Fintype.card (Bs x) + D (orthGraph x) (Finset.univ.image b)) : Good20 x b := by
  obtain ⟨S, h1, h2, h3⟩ := starting_rays hb h.sq h.crit.three_le_degree ∅ (by simp) fun C _ => hs C
  refine ⟨S, h1, ?_, h3⟩
  rw [Fintype.card_coe] at hD
  rw [Finset.card_empty] at h2; omega

/-- The savings used for eleven bases: at a shared ray with two or more shared mates. -/
noncomputable def save (x : V → E) (v : V) : ℕ :=
  if NoFourfold.Shared (bases (orthGraph x)) v ∧ 2 ≤ FlatBudget.Z (bases (orthGraph x)) v then
    if m (orthGraph x) v = 0 then 0 else
    if m (orthGraph x) v = 1 ∧ FlatBudget.Z (bases (orthGraph x)) v = 2 then 66154
    else 155524 * m (orthGraph x) v
  else 0

lemma ineq : 10 ^ 7 + ∑ v, (save x v : ℤ) ≤ 155524 * (∑ t : Bs x, (D (orthGraph x) t.1 : ℤ) +
      ∑ t : Bs x, (((H x).degree t : ℤ) * (H x).degree t - 2 * (H x).degree t)) := by
  have hL := FlatBudget.linear_of_embedding (embedding h.rays) fun t ht => isBase ht
  have hp := FlatBudget.pos_of (embedding h.rays)
  have hT : ∀ t ∈ bases (orthGraph x), (orthGraph x).IsNClique 3 t := fun t ht => isBase ht
  refine inequality_one h.rays h.flat h.cov h.crit.uncol _ fun v => ?_
  have h0 := FlatBudget.ext (orthGraph x) (bases (orthGraph x)) v |>.card
  have c0 := cost_any hp hT hL (h.flat v) (v := v)
  rw [ext_card h.cov] at c0
  unfold save
  by_cases h1 : NoFourfold.Shared (bases (orthGraph x)) v ∧ 2 ≤ FlatBudget.Z (bases (orthGraph x)) v
  swap
  · rw [ite_eq_right h1]; refine c0.trans_eq ?_
    change _ * ((k (orthGraph x) v : ℝ) * _ + _) = _
    push_cast; ring
  have hk : k (orthGraph x) v = 2 := le_antisymm (h.flat v) (FlatBudget.shared_iff.1 h1.1)
  have hz : zs (bases (orthGraph x)) v = FlatBudget.Z (bases (orthGraph x)) v := by
    rw [zs, ite_eq_left h1.1]
  rw [ite_eq_left h1, hz, hk]
  by_cases h2 : m (orthGraph x) v = 0
  · rw [ite_eq_left h2]
    refine c0.trans_eq ?_
    change _ * ((k (orthGraph x) v : ℝ) * _ + _) = _
    rw [hz, hk]; push_cast; ring
  rw [ite_eq_right h2]
  by_cases h3 : m (orthGraph x) v = 1 ∧ FlatBudget.Z (bases (orthGraph x)) v = 2
  · rw [ite_eq_left h3]
    refine (cost_three hp hT hL hk (by rw [ext_card h.cov]; omega)).trans (le_of_eq ?_)
    rw [h3.1, h3.2]; norm_num
  · rw [ite_eq_right h3]
    refine (cost_many hp hT hL hk (by rw [ext_card h.cov]; omega)).trans (le_of_eq ?_)
    rw [ext_card h.cov]; push_cast; ring

/-- **65 ≤ ∑ D + 2 (W - w)**: inequality (1) of the text. -/
theorem sixty_five : 65 ≤ ∑ t : Bs x, (D (orthGraph x) t.1 : ℤ) +
      ∑ t : Bs x, (((H x).degree t : ℤ) * (H x).degree t - 2 * (H x).degree t) := by
  have h1 := h.ineq
  have h2 : (0:ℤ) ≤ ∑ v, (save x v : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  omega

omit h in
/-- A frame of each base. -/
lemma frame (t : Bs x) : ∃ b, IsFrame (orthGraph x) b ∧ Finset.univ.image b = t.1 := exists_frame t.2

lemma excess (hw : (H x).edgeFinset.card ≤ 10) (U : Finset (Bs x)) :
    e (H x) U ≤ U.card + 1 ∧ (U.card ≤ 6 → e (H x) U ≤ U.card) ∧
      (1 ≤ U.card → U.card ≤ 4 → e (H x) U + 1 ≤ U.card) :=
  FrameForest.excess h.ring h.deg3 h.noA hw U

/-- Nothing is stuck with at most seven shared rays. -/
lemma not_stuck (hw : (H x).edgeFinset.card ≤ 7) {b : Fin 3 → V} (hb : IsFrame (orthGraph x) b)
    (C : Finset (Finset V)) : ¬Stuck (orthGraph x) b C := by
  intro hC
  have h1 := (stuck_core h.rays hb hC).2
  have h2 := h.excess (by omega) (mem C)
  have h3 := e_le (H := H x) (mem C)
  omega

omit h in
lemma sum_le_const {f : Bs x → ℤ} {c : ℤ} (hf : ∀ t, f t ≤ c) : ∑ t, f t ≤ Fintype.card (Bs x) * c := by
  refine (Finset.sum_le_sum fun t _ => hf t).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Twelve bases.** -/
theorem twelve (hT : Fintype.card (Bs x) = 12) (hw : (H x).edgeFinset.card ≤ 7) :
    ∃ b, IsFrame (orthGraph x) b ∧ Good20 x b := by
  by_contra hc
  have h1 : ∀ t : Bs x, (D (orthGraph x) t.1 : ℤ) ≤ 5 := by
    intro t
    by_contra hD
    obtain ⟨b, hb, e⟩ := frame t
    exact hc ⟨b, hb, h.finish hb (h.not_stuck hw hb) (by rw [e, hT]; omega)⟩
  have h2 := h.sixty_five
  have h3 := sum_le_const h1
  rw [hT] at h3
  obtain ⟨n₁, n₂, n₃, -, -, -, c1, c2, c3, c4⟩ := degree_counts h.deg3
  have h4 := h.excess (by omega) ({v | 2 ≤ (H x).degree v} : Finset (Bs x))
  have h5 := e_le (H := H x) ({v | 2 ≤ (H x).degree v} : Finset (Bs x))
  rw [c2] at h4
  rw [c4] at h2
  push_cast at h3
  omega

/-! ### Thirteen bases -/

/-- **Thirteen bases.** -/
theorem thirteen (hT : Fintype.card (Bs x) = 13) (hw : (H x).edgeFinset.card ≤ 10) :
    ∃ b, IsFrame (orthGraph x) b ∧ Good20 x b := by
  by_contra hc
  have hS := h.sq
  choose fr hfr him using frame (x := x)
  -- `bad t`: peeling gets stuck in the frame `t`
  let bad : Bs x → Prop := fun t => ∃ C, Stuck (orthGraph x) (fr t) C
  have good : ∀ t, ¬bad t → D (orthGraph x) t.1 ≤ 4 := by
    intro t ht
    by_contra hD
    exact hc ⟨fr t, hfr t, h.finish (hfr t) (fun C hC => ht ⟨C, hC⟩) (by rw [him, hT]; omega)⟩
  -- all stuck sets are the same
  have uniq : ∀ {t t' C C'}, Stuck (orthGraph x) (fr t) C → Stuck (orthGraph x) (fr t') C' →
      mem (x := x) C' ⊆ mem C := fun h1 h2 =>
    core_unique h.ring h.deg3 h.noA hw hT.le (stuck_core h.rays (hfr _) h1).2 (stuck_core h.rays (hfr _) h2).1
  have badD : ∀ t, bad t → D (orthGraph x) t.1 ≤ 5 := by
    rintro t ⟨C, hC⟩
    by_contra hD
    obtain ⟨s, hs⟩ := hC.ne
    obtain ⟨S, h1, h2, h3⟩ := starting_rays (hfr t) hS h.crit.three_le_degree {s}
      (Finset.singleton_subset_iff.2 (hC.sub hs)) (fun C' hC' h' => by
        have hsT : s ∈ bases (orthGraph x) := (Finset.mem_filter.1 (hC.sub hs)).1
        have := uniq h' hC (mem_mem.2 (show (⟨s, hsT⟩ : Bs x).1 ∈ C from hs))
        have := hC' (mem_mem.1 this)
        simp at this)
    refine hc ⟨fr t, hfr t, S, h1, ?_, h3⟩
    rw [him, Finset.card_singleton] at h2
    rw [Fintype.card_coe] at hT
    omega
  have h65 := h.sixty_five
  obtain ⟨n₁, n₂, n₃, -, -, -, c1, c2, c3, c4⟩ := degree_counts h.deg3
  by_cases hb : ∃ t, bad t
  swap
  · -- no bad frame
    push Not at hb
    have h3 := sum_le_const (f := fun t => (D (orthGraph x) t.1 : ℤ)) (c := 4) fun t => by
      exact_mod_cast good t (hb t)
    rw [hT] at h3
    have h4 := h.excess hw ({v | 2 ≤ (H x).degree v} : Finset (Bs x))
    rw [c2] at h4
    rw [c4] at h65
    push_cast at h3
    omega
  obtain ⟨t₀, C₀, hC₀⟩ := hb
  set U : Finset (Bs x) := mem C₀ with hU
  obtain ⟨u2, u1⟩ := stuck_core h.rays (hfr t₀) hC₀
  rw [← hU] at u2 u1
  have uE := h.excess hw U
  have eU : e (H x) U = U.card + 1 := by omega
  -- the edges outside `U`, and from `U` to the outside
  set X := ∑ t ∈ Uᶜ, inside (H x) U t with hX
  have hX' : ∑ t ∈ U, inside (H x) Uᶜ t = X := cross U Uᶜ
  have tot : (H x).edgeFinset.card = U.card + 1 + e (H x) Uᶜ + X := by
    rw [← e_univ, ← Finset.union_compl U, e_union disjoint_compl_right, eU]
  -- all bad frames have the same stuck set, and are outside of it
  have same : ∀ {t C}, Stuck (orthGraph x) (fr t) C → mem (x := x) C = U := fun hC =>
    Finset.Subset.antisymm (uniq hC₀ hC) (uniq hC hC₀)
  have badout : ∀ t, bad t → t ∈ Uᶜ := by
    rintro t ⟨C, hC⟩
    rw [Finset.mem_compl, ← same hC, mem_mem]
    intro ht
    refine (Finset.mem_filter.1 (hC.sub ht)).2 0 ?_
    rw [← him t]; simp
  -- a base `A` in `U` without further shared rays
  obtain ⟨A, hAU, hA2⟩ : ∃ A ∈ U, (H x).degree A = 2 := by
    by_contra hn
    push Not at hn
    have : ∑ _t ∈ U, 3 ≤ ∑ t ∈ U, (inside (H x) U t + inside (H x) Uᶜ t) := Finset.sum_le_sum fun t ht => by
      rw [← degree_split]
      have a1 := degree_split (H := H x) U t; have a2 := u2 t ht; have := hn t ht; omega
    rw [Finset.sum_const, Finset.sum_add_distrib, sum_inside, hX', smul_eq_mul] at this
    omega
  have hAT : A.1 ∈ bases (orthGraph x) := A.2
  -- its private ray
  obtain ⟨y, hyA, hyp⟩ : ∃ y ∈ A.1, ¬NoFourfold.Shared (bases (orthGraph x)) y := by
    by_contra hn
    push Not at hn
    rw [degree_H h.rays h.flat, sharedIn, Finset.filter_true_of_mem hn, (isBase hAT).card_eq] at hA2
    omega
  have only : ∀ s ∈ bases (orthGraph x), y ∈ s → s = A.1 := fun s hs hy => by
    by_contra hne
    exact hyp ⟨s, hs, A.1, hAT, hne, hy, hyA⟩
  have goodA : ¬bad A := fun hb => Finset.mem_compl.1 (badout A hb) hAU
  have my : m (orthGraph x) y ≤ 2 := by
    have h1 := good A goodA
    have h2 : ∑ v ∈ A.1, ((if v = y then m (orthGraph x) v else 0) +
        if NoFourfold.Shared (bases (orthGraph x)) v then 1 else 0) ≤ D (orthGraph x) A.1 := by
      refine Finset.sum_le_sum fun v _ => ?_
      have : NoFourfold.Shared (bases (orthGraph x)) v → 2 ≤ k (orthGraph x) v := FlatBudget.shared_iff.1
      split_ifs with a1 a2 a2
      · exact absurd (a1 ▸ a2) hyp
      · omega
      · have := this a2; omega
      · omega
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' A.1 y, ite_eq_left hyA, ← Finset.card_filter] at h2
    have h3 := degree_H h.rays h.flat A
    rw [hA2, sharedIn] at h3
    omega
  -- every bad frame contains an extra neighbour of `y`
  have hit : ∀ t, bad t → ∃ z ∈ extra (orthGraph x) y, z ∈ t.1 := by
    rintro t ⟨C, hC⟩
    have hAC : A.1 ∈ C := by rw [← mem_mem, same hC]; exact hAU
    have hni : ¬Inner (orthGraph x) (fr t) y := by
      intro hi
      obtain ⟨s, hs, hsA, hys⟩ := hC.twice A.1 hAC y hyA hi
      exact hsA (only s (Finset.mem_filter.1 (hC.sub hs)).1 hys)
    have hres := (Finset.mem_filter.1 (hC.sub hAC)).2
    obtain ⟨⟨i, hi⟩, -⟩ := residual_shape (hfr t) hS (hC.sub hAC) y hyA hni
    refine ⟨fr t i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.symm, fun w hw => ?_⟩, by rw [← him t]; simp⟩
    exact hres i (only _ (tri_mem_bases hi.symm hw.1 hw.2) (by simp) ▸ by simp)
  set β : Finset (Bs x) := {t | bad t} with hβ
  have hD : (∑ t : Bs x, (D (orthGraph x) t.1 : ℤ)) ≤ 52 + β.card := by
    have : ∀ t : Bs x, (D (orthGraph x) t.1 : ℤ) ≤ 4 + if bad t then 1 else 0 := by
      intro t
      split_ifs with hb
      · exact_mod_cast badD t hb
      · exact_mod_cast good t hb
    refine (Finset.sum_le_sum fun t _ => this t).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hT, hβ, Finset.card_filter]
    push_cast; ring
  have cover : β ⊆ (extra (orthGraph x) y).biUnion fun z => {t | bad t ∧ z ∈ t.1} := by
    intro t ht
    have ht := (Finset.mem_filter.1 ht).2
    obtain ⟨z, h1, h2⟩ := hit t ht
    exact Finset.mem_biUnion.2 ⟨z, h1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht, h2⟩⟩
  have βle : ∀ c, (∀ z ∈ extra (orthGraph x) y, ({t | bad t ∧ z ∈ t.1} : Finset (Bs x)).card ≤ c) →
      β.card ≤ 2 * c := fun c hc => by
    refine (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans ((Finset.sum_le_sum hc).trans ?_))
    rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ my
  have β4 : β.card ≤ 4 := βle 2 fun z _ => by
    refine le_trans ?_ (h.flat z)
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    refine Finset.card_le_card fun s hs => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hs
    exact Finset.mem_filter.2 ⟨t.2, (Finset.mem_filter.1 ht).2.2⟩
  have β2 : e (H x) Uᶜ = 0 → β.card ≤ 2 := fun h0 => βle 1 fun z _ => by
    rw [Finset.card_le_one]
    intro s hs t ht
    obtain ⟨-, s1, s2⟩ := Finset.mem_filter.1 hs
    obtain ⟨-, t1, t2⟩ := Finset.mem_filter.1 ht
    by_contra hst
    have h1 := inside_le_e (H := H x) (badout s s1)
    have h2 : 0 < inside (H x) Uᶜ s :=
      Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨badout t t1, hst, z, s2, t2⟩⟩
    omega
  -- the degrees
  have f1 : ∑ t ∈ U, (((H x).degree t : ℤ) * (H x).degree t - 2 * (H x).degree t) = 6 + 3 * X := by
    have h1 : ∀ t ∈ U, (((H x).degree t : ℤ) * (H x).degree t - 2 * (H x).degree t) =
        3 * (H x).degree t - 6 := fun t ht => by
      have a1 := h.deg3 t
      have a2 : 2 ≤ (H x).degree t := by rw [degree_split U]; have := u2 t ht; omega
      interval_cases (H x).degree t <;> norm_num
    have h2 : ∑ t ∈ U, (H x).degree t = 2 * (U.card + 1) + X := by
      rw [Finset.sum_congr rfl fun t _ => degree_split U t, Finset.sum_add_distrib, sum_inside, hX', eU]
    have h2' : ∑ t ∈ U, ((H x).degree t : ℤ) = 2 * (U.card + 1) + X := by exact_mod_cast h2
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, h2', Finset.sum_const, nsmul_eq_mul]
    ring
  have h2 : ∑ t ∈ Uᶜ, (H x).degree t = X + 2 * e (H x) Uᶜ := by
    rw [Finset.sum_congr rfl fun t _ => degree_split U t, Finset.sum_add_distrib, sum_inside]
  have inX : ∀ t ∈ Uᶜ, inside (H x) U t ≤ X := fun t ht =>
    Finset.single_le_sum (f := fun t => inside (H x) U t) (fun _ _ => Nat.zero_le _) ht
  have small : ∀ t ∈ Uᶜ, (H x).degree t ≤ 2 := fun t ht => by
    rw [degree_split U]; have := inX t ht; have := inside_le_e (H := H x) ht; omega
  have f2 : ∑ t ∈ Uᶜ, (((H x).degree t : ℤ) * (H x).degree t - 2 * (H x).degree t) =
      -({t ∈ Uᶜ | (H x).degree t = 1}.card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have := small t ht
    interval_cases (H x).degree t <;> simp
  have f3 : ∑ t ∈ Uᶜ, (H x).degree t = {t ∈ Uᶜ | (H x).degree t = 1}.card +
      2 * {t ∈ Uᶜ | (H x).degree t = 2}.card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have := small t ht
    interval_cases (H x).degree t <;> simp
  have f4 : X = 2 → e (H x) Uᶜ = 0 → {t ∈ Uᶜ | (H x).degree t = 2}.card = 0 := by
    intro x2 e0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht h2
    have a1 := h.excess hw (U ∪ {t})
    have dj : Disjoint U {t} := by simpa using Finset.mem_compl.1 ht
    rw [e_union dj, Finset.card_union_of_disjoint dj, Finset.sum_singleton, Finset.card_singleton] at a1
    have a2 := degree_split (H := H x) U t
    have a3 := inside_le_e (H := H x) ht
    omega
  rw [← Finset.sum_add_sum_compl U fun t : Bs x => (((H x).degree t : ℤ) * (H x).degree t - 2 * (H x).degree t), f1, f2] at h65
  have : X ≤ 2 := by omega
  rcases Nat.eq_zero_or_pos (e (H x) Uᶜ) with e0 | e0
  · have := β2 e0
    rcases (by omega : X = 0 ∨ X = 1 ∨ X = 2) with x0 | x0 | x0
    · omega
    · omega
    · have := f4 x0 e0; omega
  · omega

end Sys
end FrameForest
