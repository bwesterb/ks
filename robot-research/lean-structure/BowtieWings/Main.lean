import BowtieWings.Pair

/-! # At least 33 extra pairs for the profiles 2,2 and 2,2,4 and 2,2,4,4 -/

open MeasureTheory

namespace BowtieWings

open Classical TriangleRules
open NoFourfold TakeOver
open PatternRule (dir)

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

omit [Fintype V] in
/-- In a flat list, the rays that may beat `v` are its extra neighbours or shared rays of its own bases; for
the event `Kept` only the extra ones count, so it lies in `NoFourfold.Event`. -/
lemma kept_sub (v : V) : Kept x T v ⊆ Event (orthGraph x) T x v := by
  rintro p ⟨⟨t, ht, hw, -⟩, u, hu, hvu, hlt⟩
  exact ⟨⟨t, ht, hw.1, hw.2⟩, u, ⟨hvu.1, mem_union_iff.1 hu, Or.inl hvu.2⟩, hlt⟩

/-- In a flat list the rays that may beat `v` are its extra neighbours. -/
lemma beaters_deg (hF : Flat T) (v : V) : beaters (orthGraph x) T v = deg x T v := by
  rw [← card_nb]
  unfold beaters nb
  congr 1; ext y
  rw [Finset.mem_filter, Finset.mem_filter, mem_union_iff]
  simp only [Finset.mem_univ, true_and, MayBeat, Extra]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, h3.elim id fun h3 t ht vt yt => h1.ne (hF.one t ht v vt y yt h3.1 h3.2)⟩
  · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, Or.inl h3⟩

lemma kept_private (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) {v : V}
    (hv : v ∈ T.biUnion id) (hs : ¬Shared T v) : dir.real (Kept x T v) ≤ priv (deg x T v) := by
  have b := (bounds x _ T (rays_position hx) hT v (mem_union_iff.1 hv)).2.2 hs
  rw [beaters_deg hF] at b
  refine (measureReal_mono (kept_sub v)).trans (b.trans ((TwoStars.private_bound _).trans ((min_le_right _ _).trans ?_)))
  unfold priv; linarith

omit [Fintype V] in
lemma two_of_shared (hF : Flat T) {v : V} (hs : Shared T v) : (through T v).card = 2 :=
  le_antisymm (hF.two v) (shared_iff.1 hs)

/-- `F(2,4)`: a shared ray with four extra neighbours. -/
lemma four_num : ∃ w, 0 < w ∧ w < Real.pi / 2 ∧ 2 * lossBase w + 4 * lossBeater w ≤ 0.0622096 := by
  obtain ⟨w, w0, w1, h⟩ := TwoStars.three_6
  exact ⟨w, w0, w1, by linarith⟩

lemma kept_four (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) {v : V}
    (hs : Shared T v) (h4 : deg x T v = 4) : dir.real (Kept x T v) ≤ 0.0622096 := by
  obtain ⟨s, hs1, -, -, -, vs, -⟩ := id hs
  have b := (bounds x _ T (rays_position hx) hT v ⟨s, hs1, vs⟩).2.1
  rw [beaters_deg hF, h4, two_of_shared hF hs] at b
  obtain ⟨w, w0, w1, h⟩ := four_num
  have := b w w0 w1
  push_cast at this
  exact (measureReal_mono (kept_sub v)).trans (this.trans h)

/-- The rays of two bases of a shared ray `c` (its bow-tie). -/
noncomputable def tie (T : Finset (Finset V)) (c : V) : Finset V := insert c (leaves T c)

omit [Fintype V] in
lemma leaf_private (hF : Flat T) {c u : V} (hc : Shared T c) (hu : u ∈ leaves T c) :
    u ∈ T.biUnion id ∧ ¬Shared T u := by
  obtain ⟨huc, t, ht, ct, ut⟩ := mem_leaves.1 hu
  exact ⟨mem_union_iff.2 ⟨t, ht, ut⟩, fun hs => huc (hF.one t ht u ut c ct hs hc)⟩

omit [Fintype V] in
lemma leaves_disjoint (hF : Flat T) {c d : V} (hc : Shared T c) (hd : Shared T d) (hcd : c ≠ d) :
    Disjoint (leaves T c) (leaves T d) := by
  refine Finset.disjoint_left.2 fun u h1 h2 => ?_
  have pu := (leaf_private hF hc h1).2
  obtain ⟨-, s, hs, cs, us⟩ := mem_leaves.1 h1
  obtain ⟨-, t, ht, dt, ut⟩ := mem_leaves.1 h2
  obtain rfl := not_shared pu hs ht us ut
  exact hcd (hF.one s hs c cs d dt hc hd)

omit [Fintype V] in
/-- Twice the number of bases, counted at the rays: `3 · 11 = private + 2 · shared`. -/
lemma count_private (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) :
    ((T.biUnion id).filter fun v => ¬Shared T v).card + 2 * (sharedRays T).card = 3 * T.card := by
  rw [← sum_through hT, ← Finset.sum_filter_add_sum_filter_not (T.biUnion id) (Shared T)]
  have h1 : ∑ v ∈ (T.biUnion id).filter (Shared T), (through T v).card = 2 * (sharedRays T).card := by
    rw [Finset.sum_congr rfl fun v hv => two_of_shared hF (Finset.mem_filter.1 hv).2, Finset.sum_const, smul_eq_mul,
      mul_comm]; rfl
  have h2 : ∑ v ∈ (T.biUnion id).filter (fun v => ¬Shared T v), (through T v).card =
      ((T.biUnion id).filter fun v => ¬Shared T v).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    have := through_pos h1
    have : ¬2 ≤ (through T v).card := fun h => h2 (shared_iff.2 h)
    omega
  rw [h1, h2, add_comm]

/-- **The charge of all covered rays**, for any number of bases: `n₂` the shared rays with at most two extra
neighbours, the others have four. -/
theorem total (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T)
    (hG : GraphUncolourable (orthGraph x) T) {S₂ S₄ : Finset V} (h2 : ∀ c ∈ S₂, Shared T c ∧ deg x T c ≤ 2)
    (h4 : ∀ c ∈ S₄, Shared T c ∧ deg x T c = 4) (hS : sharedRays T = S₂ ∪ S₄) (hd : Disjoint S₂ S₄) :
    1 ≤ S₂.card * (0.0469875 - 0.00065) + S₄.card * 0.0622096 +
      ∑ v ∈ (T.biUnion id).filter (fun v => ¬Shared T v), priv (deg x T v) := by
  have one := kept_ge_one hx hT hF hG
  set P := (T.biUnion id).filter fun v => ¬Shared T v with hP
  set L := S₂.biUnion (leaves T) with hL
  have LP : L ⊆ P := by
    intro u hu
    obtain ⟨c, hc, hu⟩ := Finset.mem_biUnion.1 hu
    exact Finset.mem_filter.2 (leaf_private hF (h2 c hc).1 hu)
  have dis : (S₂ : Set V).PairwiseDisjoint (leaves T) := fun c hc d hd hcd =>
    leaves_disjoint hF (h2 c hc).1 (h2 d hd).1 hcd
  rw [← Finset.sum_filter_add_sum_filter_not (T.biUnion id) (Shared T)] at one
  have e1 : ∑ v ∈ (T.biUnion id).filter (Shared T), dir.real (Kept x T v) =
      ∑ v ∈ S₂, dir.real (Kept x T v) + ∑ v ∈ S₄, dir.real (Kept x T v) := by
    rw [← Finset.sum_union hd, ← hS]; rfl
  have b4 : ∑ v ∈ S₄, dir.real (Kept x T v) ≤ S₄.card * 0.0622096 := by
    refine (Finset.sum_le_sum fun c hc => kept_four hx hT hF (h4 c hc).1 (h4 c hc).2).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have b2 : ∑ v ∈ S₂, dir.real (Kept x T v) + ∑ v ∈ L, dir.real (Kept x T v) ≤
      S₂.card * (0.0469875 - 0.00065) + ∑ v ∈ L, priv (deg x T v) := by
    rw [hL, Finset.sum_biUnion dis, Finset.sum_biUnion dis, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun c hc => jointBound x T hx hT hF c (two_of_shared hF (h2 c hc).1)
      (h2 c hc).2).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have bP : ∑ v ∈ P \ L, dir.real (Kept x T v) ≤ ∑ v ∈ P \ L, priv (deg x T v) :=
    Finset.sum_le_sum fun v hv => by
      have := Finset.mem_filter.1 (Finset.mem_sdiff.1 hv).1
      exact kept_private hx hT hF this.1 this.2
  have s1 := Finset.sum_sdiff (f := fun v => dir.real (Kept x T v)) LP
  have s2 := Finset.sum_sdiff (f := fun v => priv (deg x T v)) LP
  beta_reduce at s1 s2
  linarith

/-- The degrees add up to twice the number of extra pairs. -/
lemma sum_deg : ∑ v ∈ T.biUnion id, deg x T v = 2 * TwoStars.numExtra x T := by
  rw [TwoStars.two_numExtra, TwoStars.e_sum]; rfl

/-- **Accounting.**  Sets instead of a multiset of degrees; `r` shared rays with two, `q` with four extra
neighbours, `r = 2`. -/
theorem count (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T)
    (h11 : T.card = 11) (hG : GraphUncolourable (orthGraph x) T) {S₂ S₄ : Finset V}
    (h2 : ∀ c ∈ S₂, Shared T c ∧ deg x T c = 2) (h4 : ∀ c ∈ S₄, Shared T c ∧ deg x T c = 4)
    (hS : sharedRays T = S₂ ∪ S₄) (hd : Disjoint S₂ S₄) (c2 : S₂.card = 2) : 33 ≤ TwoStars.numExtra x T := by
  have t := total hx hT hF hG (fun c hc => ⟨(h2 c hc).1, (h2 c hc).2.le⟩) h4 hS hd
  have p := count_private hT hF
  have s := sum_deg (x := x) (T := T)
  have cS : (sharedRays T).card = S₂.card + S₄.card := by rw [hS, Finset.card_union_of_disjoint hd]
  rw [← Finset.sum_filter_add_sum_filter_not (T.biUnion id) (Shared T)] at s
  have e1 : ∑ v ∈ (T.biUnion id).filter (Shared T), deg x T v = 2 * S₂.card + 4 * S₄.card := by
    show ∑ v ∈ sharedRays T, deg x T v = _
    rw [hS, Finset.sum_union hd, Finset.sum_congr rfl fun c hc => (h2 c hc).2,
      Finset.sum_congr rfl fun c hc => (h4 c hc).2, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    ring
  set P := (T.biUnion id).filter fun v => ¬Shared T v with hP
  have e2 : ∑ v ∈ P, priv (deg x T v) =
      P.card * (2 * 0.0155524 - 2 * 0.002624) + 0.002624 * ((∑ v ∈ P, deg x T v : ℕ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by unfold priv; ring
  rw [e1] at s
  rw [e2] at t
  by_contra hc
  have b1 : ∑ v ∈ P, deg x T v + 4 * S₄.card ≤ 60 := by omega
  have b2 : P.card + 2 * S₄.card = 29 := by omega
  have b1' : ((∑ v ∈ P, deg x T v : ℕ) : ℝ) + 4 * S₄.card ≤ 60 := by exact_mod_cast b1
  have b2' : (P.card : ℝ) + 2 * S₄.card = 29 := by exact_mod_cast b2
  have q0 : (0:ℝ) ≤ S₄.card := Nat.cast_nonneg _
  rw [c2] at t
  push_cast at t b1'
  linarith

/-- **math-model 017.** -/
theorem thirtyThree : ThirtyThree := by
  intro V _ x T hx hT hF h11 hG hp
  have key : ∀ n : ℕ, (sharedRays T).val.map (deg x T) = Multiset.replicate 2 2 + Multiset.replicate n 4 →
      33 ≤ TwoStars.numExtra x T := by
    intro n h
    have mem : ∀ c ∈ sharedRays T, deg x T c = 2 ∨ deg x T c = 4 := by
      intro c hc
      have := h ▸ Multiset.mem_map_of_mem (deg x T) hc
      rcases Multiset.mem_add.1 this with h | h
      · exact Or.inl (Multiset.eq_of_mem_replicate h)
      · exact Or.inr (Multiset.eq_of_mem_replicate h)
    have sh : ∀ {c}, c ∈ sharedRays T → Shared T c := fun hc => (Finset.mem_filter.1 hc).2
    refine count hx hT hF h11 hG (S₂ := (sharedRays T).filter fun c => deg x T c = 2)
      (S₄ := (sharedRays T).filter fun c => ¬deg x T c = 2) (fun c hc => ?_) (fun c hc => ?_)
      (Finset.filter_union_filter_not_eq _ _).symm (Finset.disjoint_filter_filter_not _ _ _) ?_
    · have := Finset.mem_filter.1 hc; exact ⟨sh this.1, this.2⟩
    · have := Finset.mem_filter.1 hc; exact ⟨sh this.1, (mem c this.1).resolve_left this.2⟩
    · have c := congrArg (Multiset.count 2) h
      rw [Multiset.count_map, Multiset.count_add, Multiset.count_replicate_self, Multiset.count_replicate] at c
      simp only [Finset.card, Finset.filter_val]
      simpa [eq_comm] using c
  rcases hp with h | h | h
  · exact key 0 (by rw [h]; rfl)
  · exact key 1 (by rw [h]; rfl)
  · exact key 2 (by rw [h]; rfl)

theorem thirtyThreeKS : ThirtyThreeKS := by
  intro V _ x hx hF h11 hp
  exact thirtyThree x _ hx.isRays (fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht) hF h11 hx.uncol hp

end BowtieWings
