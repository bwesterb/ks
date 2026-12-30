import SharedOnce.Statement
import EndpointCaps.Unequal
import TwoStars.Main

/-! # Winners: inequality (2) of 045c -/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget

namespace SharedOnce

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

lemma card_ext (v : V) : (ext G T v).card = ends G T v := by
  unfold ends; rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext u; simp [ext]

lemma min_sum : ∑ v with Shared T v, min (ends G T v) (2 - most T v) ≤ min (numEnds G T) (room T) :=
  le_min (Finset.sum_le_sum fun _ _ => min_le_left _ _) (Finset.sum_le_sum fun _ _ => min_le_right _ _)

/-- Ends on shared and on private rays. -/
lemma split_ends : numEnds G T + ∑ v with Covered T v ∧ ¬Shared T v, ends G T v = 2 * numExtra G T := by
  rw [← sum_ext, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (Covered T)) (Shared T), Finset.filter_filter,
    Finset.filter_filter]
  unfold numEnds
  simp only [card_ext]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨covered_iff.2 (by have := shared_iff.1 h; omega), h⟩, fun h => h.2⟩

/-- Sums over the covered rays. -/
lemma sum_covered (f : V → ℝ) : ∑ v with Covered T v, f v =
    ∑ v with Shared T v, f v + ∑ v with Covered T v ∧ ¬Shared T v, f v := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (Covered T)) (Shared T), Finset.filter_filter,
    Finset.filter_filter]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨covered_iff.2 (by have := shared_iff.1 h; omega), h⟩⟩

omit [Fintype V] in
/-- Two bases: `A + 2C` for every blocker. -/
lemma lf_two (hx : TakeOver.Position G x) {v : V} {S : Finset (Finset V)} (hS : ∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t) (cS : S.card = 2)
    {U : Finset V} (hU : ∀ u ∈ U, G.Adj v u) : dir.real (LF x v S U) ≤ 234944 / 10 ^ 7 * U.card := by
  have hc : LF x v S U ⊆ ⋃ u ∈ U, LF x v S {u} := by
    rintro p ⟨h, u, hu, hb⟩
    simp only [Set.mem_iUnion]
    exact ⟨u, hu, h, u, Finset.mem_singleton_self u, hb⟩
  refine (measureReal_mono hc (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (234944 / 10 ^ 7) fun u hu => ?_).trans_eq (by rw [nsmul_eq_mul, mul_comm])
  exact lf_two_one hx hS (fun w h => by rw [Finset.mem_singleton.1 h]; exact hU u hu) cS (Finset.card_singleton _)

/-- **A shared ray**: `A (m + z) + 2C min(m, 2 - b)`. -/
theorem cost_shared' (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : FlatBudget.Linear T) (hF : FlatBudget.Flat T)
    {v : V} (hv : Shared T v) : dir.real (Lo G T x v) ≤
      155524 / 10 ^ 7 * (ends G T v + Z T v) + 79420 / 10 ^ 7 * (min (ends G T v) (2 - most T v) : ℕ) := by
  have c2 : (through T v).card = 2 := le_antisymm (hF v) (shared_iff.1 hv)
  obtain ⟨s, t, hst, h⟩ := Finset.card_eq_two.1 c2
  have one : dir.real (Lo G T x v) ≤ 155524 / 10 ^ 7 * (ends G T v + Z T v) + 79420 / 10 ^ 7 * (ends G T v : ℝ) := by
    have a := lo_split hx hT hL v
    have b := lf_two hx (cl hT) c2 (U := ext G T v) fun u hu => (mem_ext.1 hu).1.1
    have e : ∑ t ∈ through T v, ∑ s ∈ (through T v).erase t, ((mt T s v).card : ℝ) = Z T v := by
      unfold Z
      rw [h, Finset.sum_pair hst, Finset.sum_pair hst, Finset.erase_insert (by simpa using hst), Finset.sum_singleton,
        Finset.pair_comm, Finset.erase_insert (by simpa using hst.symm), Finset.sum_singleton]
      push_cast; ring
    rw [e] at a
    rw [card_ext] at b
    linarith
  have two : dir.real (Lo G T x v) ≤ 155524 / 10 ^ 7 * (ends G T v + Z T v) + 79420 / 10 ^ 7 * ((2 - most T v : ℕ) : ℝ) := by
    have main : ∀ s t : Finset V, s ≠ t → through T v = {s, t} → (mt T s v).card ≤ (mt T t v).card → dir.real (Lo G T x v) ≤
        155524 / 10 ^ 7 * (ends G T v + Z T v) + 79420 / 10 ^ 7 * ((2 - most T v : ℕ) : ℝ) := by
      intro s t hst h hab
      have a := EndpointCaps.cost_pair hx hT hL hst h hab
      have hs : s ∈ through T v := by rw [h]; simp
      have ht : t ∈ through T v := by rw [h]; simp
      have eb : most T v = (mt T t v).card := by
        unfold most
        rw [h, Finset.sup_insert, Finset.sup_singleton, ← card_mt hs hv, ← card_mt ht hv]
        exact sup_eq_right.2 hab
      have b2 : (mt T t v).card ≤ 2 := by
        rw [card_mt ht hv]; have := card_sharedIn_le hT (mem_through.1 ht).1; omega
      have eZ : (Z T v : ℝ) = (mt T s v).card + (mt T t v).card := by unfold Z; rw [h, Finset.sum_pair hst]; push_cast; rfl
      rw [eb, eZ, Nat.cast_sub b2, ← card_ext]
      push_cast
      linarith
    rcases le_total (mt T s v).card (mt T t v).card with g | g
    · exact main s t hst h g
    · exact main t s hst.symm (by rw [h, Finset.pair_comm]) g
  rcases min_choice (ends G T v) (2 - most T v) with e | e <;> rw [e] <;> assumption

/-- **A private ray**: `A m - 129284 (m - 2)₊`. -/
theorem cost_private' (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : FlatBudget.Linear T) {v : V} (hc : Covered T v) (hv : ¬Shared T v) :
    dir.real (Lo G T x v) ≤ 155524 / 10 ^ 7 * ends G T v - 129284 / 10 ^ 7 * (ends G T v - 2 : ℕ) := by
  have sub : Lo G T x v ⊆ NoFourfold.Event G T x v := by
    rintro p ⟨t, ht, w, u, hu, l⟩
    obtain ⟨tT, vt⟩ := mem_through.1 ht
    have hu := (counts_mem hT hL ht).1 hu
    have e : (through T v).erase t = ∅ := by
      rw [shared_iff] at hv
      exact Finset.card_eq_zero.1 (by rw [Finset.card_erase_of_mem ht]; omega)
    rw [e, blk, Finset.biUnion_empty, Finset.union_empty, mem_ext] at hu
    exact ⟨⟨t, tT, vt, w⟩, u, ⟨hu.1.1, hu.2.2, Or.inl hu.1.2⟩, l⟩
  have b := (NoFourfold.bounds x G T hx hT v hc).2.2 hv
  have p := TwoStars.private_bound (NoFourfold.beaters G T v)
  have le : NoFourfold.beaters G T v = ends G T v := by
    rw [← card_ext]; unfold NoFourfold.beaters
    congr 1; ext u
    rw [Finset.mem_filter, mem_ext]
    constructor
    · rintro ⟨-, a, c, h | h⟩
      · exact ⟨⟨a, h⟩, hc, c⟩
      · exact absurd h.1 hv
    · rintro ⟨h, -, c⟩; exact ⟨Finset.mem_univ _, h.1, c, Or.inl h.2⟩
  rw [le] at p b
  have := (measureReal_mono sub (μ := dir)).trans (b.trans p)
  unfold TwoStars.allow at this
  obtain ⟨h1, h2⟩ := le_min_iff.1 this
  rcases le_total 2 (ends G T v) with g | g
  · rw [Nat.cast_sub g]; push_cast; linarith
  · rw [Nat.sub_eq_zero_of_le g]; push_cast; linarith

/-- **Inequality (2), more general**: the vectors may repeat a line, if two bases have at most one common vertex. -/
theorem winner_position (hP : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : FlatBudget.Linear T)
    (hF : FlatBudget.Flat T) (unc : GraphUncolourable G T) : 10 ^ 7 + 129284 * crowd G T ≤
      311048 * (FlatBudget.numExtra G T + FlatBudget.numPairs T) + 79420 * min (numEnds G T) (room T) := by
  have c := cover hP hT unc
  rw [sum_covered] at c
  have a := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) => cost_shared' hP hT hL hF (Finset.mem_filter.1 hv).2
  have b := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v) =>
    cost_private' hP hT hL (Finset.mem_filter.1 hv).2.1 (Finset.mem_filter.1 hv).2.2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at a
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at b
  have s1 : (∑ v with Shared T v, (Z T v : ℝ)) = 2 * numPairs T := by exact_mod_cast sum_Z (T := T)
  have s2 : (numEnds G T : ℝ) + ∑ v with Covered T v ∧ ¬Shared T v, (ends G T v : ℝ) = 2 * numExtra G T := by exact_mod_cast split_ends
  have s3 : (∑ v with Shared T v, ((min (ends G T v) (2 - most T v) : ℕ) : ℝ)) ≤ (min (numEnds G T) (room T) : ℕ) := by
    exact_mod_cast min_sum
  have s4 : (numEnds G T : ℝ) = ∑ v with Shared T v, (ends G T v : ℝ) := by unfold numEnds; push_cast; rfl
  have s5 : (crowd G T : ℝ) = ∑ v with Covered T v ∧ ¬Shared T v, ((ends G T v - 2 : ℕ) : ℝ) := by unfold crowd; push_cast; rfl
  rw [s1, ← s4] at a
  rw [← s5] at b
  have : (10 ^ 7 + 129284 * crowd G T : ℝ) ≤ 311048 * (numExtra G T + numPairs T) + 79420 * (min (numEnds G T) (room T) : ℕ) := by
    linarith
  exact_mod_cast this

/-- **Inequality (2).** -/
theorem winner : WinnerInequality := fun _ _ _ hx hT hF unc => winner_position (pos_of hx) hT (linear_of_embedding hx hT) hF unc

end SharedOnce
