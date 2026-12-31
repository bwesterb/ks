import ForcedCosts.Core

/-! # 056bk section 1: nine bases that force two perpendicular rays to 0 cover at least 22 rays -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets CubicArrows Classical
open ClosedNeighbourhood (OneDegree degIn)

namespace ForcedCosts

variable {V : Type} {x : V → E} {F P : Finset (Finset V)} {A B t : Finset V} {S c : Set V} {a b p q u v w z : V}

/-- The neighbours of `u` in the bases. -/
noncomputable def nb (x : V → E) (F : Finset (Finset V)) (u : V) : Finset V := (F.biUnion id).filter fun z => (orthGraph x).Adj u z

theorem mem_nb : z ∈ nb x F u ↔ z ∈ cover F ∧ (orthGraph x).Adj u z := by unfold nb; rw [Finset.mem_filter, cover_eq, Finset.mem_coe]

/-- With the base `a, u, w` added, `a` is forced to 1 on the rays of `F` and `a`, `u`, `w`. -/
theorem frame_one (hF : ∀ t ∈ F, IsBase x t) (au : (orthGraph x).Adj a u) (aw : (orthGraph x).Adj a w)
    (uw : (orthGraph x).Adj u w) (hu : Never x F u) (hw : Never x F w) : OneCut.AllOne x (cover F ∪ {a, u, w}) a := by
  have hb : IsBase x {a, u, w} := SimpleGraph.is3Clique_triple_iff.2 ⟨au, aw, uw⟩
  intro c hc
  have k := colours_of_col (F' := insert {a, u, w} F) (by simpa using ⟨hb, hF⟩) (A := cover F ∪ {a, u, w}) (by
    rintro v ⟨t, ht, hv⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · right; simpa using hv
    · exact Or.inl ⟨t, ht, hv⟩) hc
  have k' := colours_mono k (Finset.subset_insert _ F)
  obtain ⟨z, hz, hzc⟩ := k.meets _ (Finset.mem_insert_self _ _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  exacts [hzc, absurd hzc (hu c k'), absurd hzc (hw c k')]

/-- A base contains at most one neighbour of `u` or `w`, if `u`, `w` and their common perpendicular lie outside the bases. -/
theorem meets_once (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t) (uw : (orthGraph x).Adj u w) (hu : u ∉ cover F) (hw : w ∉ cover F)
    (ht : t ∈ F) : (t ∩ (nb x F u ∪ nb x F w)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  simp only [Finset.mem_inter, Finset.mem_union, mem_nb] at hp hq
  by_contra hpq
  have o := adj_in (hF t ht) hp.1 hq.1 hpq
  have same : ∀ {v}, v ∉ cover F → (orthGraph x).Adj v p → (orthGraph x).Adj v q → False := fun hv h1 h2 =>
    hv ⟨t, ht, third_in hx (hF t ht) hp.1 hq.1 hpq h1.symm h2.symm⟩
  have cross : ∀ {v v'}, v ∉ cover F → v' ∉ cover F → (orthGraph x).Adj v v' → (orthGraph x).Adj v p → (orthGraph x).Adj v' q → False :=
    fun {v v'} hv hv' k h1 h2 => ns hx p v v' q (fun e => hv' (e ▸ ⟨t, ht, hp.1⟩)) (fun e => hv (e ▸ ⟨t, ht, hq.1⟩)) h1.symm k h2 o.symm
  rcases hp with ⟨-, ⟨-, h1⟩ | ⟨-, h1⟩⟩ <;> rcases hq with ⟨-, ⟨-, h2⟩ | ⟨-, h2⟩⟩
  exacts [same hu h1 h2, cross hu hw uw h1 h2, cross hw hu uw.symm h1 h2, same hw h1 h2]

/-- Section 1 with the common perpendicular `a` among the vectors. -/
theorem nine_perp' (h4 : NineBasesUpTo 4) (h5 : CoplanarFive) (h19 : OneDegree 19) (hG : Geometric x F) (h9 : F.card = 9)
    (au : (orthGraph x).Adj a u) (aw : (orthGraph x).Adj a w) (uw : (orthGraph x).Adj u w) (ha : a ∉ cover F) (hu : Never x F u) (hw : Never x F w) :
    22 ≤ (cover F).ncard := by
  by_contra hlt
  have hu' : u ∉ cover F := not_cover.2 (by have := never_mult hG.rays hG.base hu; omega)
  have hw' : w ∉ cover F := not_cover.2 (by have := never_mult hG.rays hG.base hw; omega)
  have h1 := frame_one hG.base au aw uw hu hw
  have hS : (cover F ∪ {a, u, w}).Finite := cover_finite.union (by simp)
  have hcard : (cover F ∪ {a, u, w}).ncard ≤ (cover F).ncard + 3 := by
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    have := Finset.card_le_three (a := a) (b := u) (c := w)
    rw [← Set.ncard_coe_finset] at this; simpa using this
  -- at most three neighbours of `u`, and of `w`; two if there are at most 20 rays
  have deg : ∀ {u w}, (orthGraph x).Adj a u → (orthGraph x).Adj u w → a ∉ cover F → w ∉ cover F → a ≠ w → OneCut.AllOne x (cover F ∪ {a, u, w}) a →
      (cover F ∪ {a, u, w}).ncard ≤ (cover F).ncard + 3 → (nb x F u).card + 18 ≤ (cover F).ncard := by
    intro u w au uw ha hw haw h1 hc
    have k := one_deg h19 hG.rays (cover_finite.union (by simp)) h1 (by simp) (by simp) au
    have k2 := le_degIn (x := x) (w := u) (S := cover F ∪ {a, u, w}) (cover_finite.union (by simp)) (Z := insert a (insert w (nb x F u))) (by
      intro z hz
      simp only [Finset.mem_insert, mem_nb] at hz
      rcases hz with rfl | rfl | hz
      exacts [⟨by simp, au.symm⟩, ⟨by simp, uw⟩, ⟨Or.inl hz.1, hz.2⟩])
    rw [Finset.card_insert_of_notMem (by simp [haw, mem_nb, ha]), Finset.card_insert_of_notMem (by simp [mem_nb, hw])] at k2
    omega
  have e : cover F ∪ {a, w, u} = cover F ∪ {a, u, w} := by rw [Set.pair_comm]
  have d1 := deg au uw ha hw' aw.ne h1 hcard
  have d2 := deg aw uw.symm ha hu' au.ne (e ▸ h1) (e ▸ hcard)
  -- one of the two sets has total multiplicity at most four
  have disj : Disjoint (nb x F u) (nb x F w) := Finset.disjoint_left.2 fun z h1 h2 => by
    rw [mem_nb] at h1 h2
    exact ha (common_unique (ns hG.rays) uw.ne au.symm aw.symm h1.2 h2.2 ▸ h1.1)
  have total : ∑ z ∈ nb x F u, mult F z + ∑ z ∈ nb x F w, mult F z ≤ 9 := by
    rw [← Finset.sum_union disj, sum_mult]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun t ht => meets_once hG.rays hG.base uw hu' hw' ht).trans ?_
    simp [h9]
  have main : ∀ {u}, Never x F u → (nb x F u).card + 18 ≤ (cover F).ncard → ∑ z ∈ nb x F u, mult F z ≤ 4 → False := by
    intro u hu hd hs
    by_cases h2 : (nb x F u).card ≤ 2
    · obtain ⟨c, hc, h0⟩ := small_free hG h4 h9 (by omega) h2 hs
      obtain ⟨z, h1, h2, h3⟩ := hu.hit hc
      exact h0 z (mem_nb.2 ⟨h2, h3⟩) h1
    · have := three_five hG h5 h9 (by omega) (Z := nb x F u) (v := u) (by omega) (fun z hz => (mem_nb.1 hz).1) (fun z hz => (mem_nb.1 hz).2)
        fun c hc => by obtain ⟨z, h1, h2, h3⟩ := hu.hit hc; exact ⟨z, mem_nb.2 ⟨h2, h3⟩, h1⟩
      omega
  by_cases hs : ∑ z ∈ nb x F u, mult F z ≤ 4
  · exact main hu d1 hs
  · exact main hw d2 (by omega)

theorem cover_lift {A : Type} {φ : V → A} (hφ : Function.Injective φ) : cover (lift φ F) = φ '' cover F := by
  ext w; constructor
  · rintro ⟨t, ht, hw⟩
    obtain ⟨s, hs, h⟩ := mem_lift.1 ht
    obtain ⟨b, hb, rfl⟩ := (h w).1 hw
    exact ⟨b, ⟨s, hs, hb⟩, rfl⟩
  · rintro ⟨b, ⟨s, hs, hb⟩, rfl⟩
    exact ⟨s.map ⟨φ, hφ⟩, mem_lift.2 ⟨s, hs, fun w => by simp⟩, by simpa using hb⟩

/-- **The common perpendicular `a` of `u` and `w` can be added** if it is not yet there. -/
theorem exists_third (hx : Cutting.IsRays x) (uw : (orthGraph x).Adj u w) : ∃ (V' : Type) (x' : V' → E) (φ : V → V') (a : V'), Function.Injective φ ∧
    (∀ b, x' (φ b) = x b) ∧ Cutting.IsRays x' ∧ (orthGraph x').Adj a (φ u) ∧ (orthGraph x').Adj a (φ w) := by
  obtain ⟨n, n0, nu, nw⟩ := exists_normal (hx.ne_zero u) (hx.not_parallel u w uw.ne)
  obtain ⟨V', x', φ, a, hφ, hx', hr, r, r0, e⟩ := exists_with hx n0
  have o : ∀ b, ⟪n, x b⟫_ℝ = 0 → (orthGraph x').Adj a (φ b) := fun b hb => by
    have o : ⟪x' a, x' (φ b)⟫_ℝ = 0 := by rw [e, hx', real_inner_smul_left, hb, mul_zero]
    exact ⟨by rintro rfl; exact hr.ne_zero _ (inner_self_eq_zero.1 o), o⟩
  exact ⟨V', x', φ, a, hφ, hx', hr, o u nu, o w nw⟩

theorem Never.lift {A : Type} {x' : A → E} {φ : V → A} (hφ : Function.Injective φ) (hx' : ∀ b, x' (φ b) = x b) (hu : Never x F u) :
    Never x' (TypeCosts.lift φ F) (φ u) := fun _ hc h => hu _ (colours_down hφ hx' hc) h

/-- **056bk section 1.**  `F` is a list of nine bases, all bases on its rays.  Neither of two perpendicular rays `u`, `w` can be selected together with
the nine bases, and no ray of the bases is at a right angle to both.  Then the nine bases have **at least 22 rays**.  (`u` and `w` then lie in none of
the bases, by 027c, so they are not counted.)  Only `k ≤ 4` of 056bj is used. -/
theorem nine_perp (h4 : NineBasesUpTo 4) (h5 : CoplanarFive) (h19 : OneDegree 19) (hG : Geometric x F) (h9 : F.card = 9)
    (uw : (orthGraph x).Adj u w) (ext : ∀ a ∈ cover F, ¬((orthGraph x).Adj a u ∧ (orthGraph x).Adj a w)) (hu : Never x F u) (hw : Never x F w) :
    22 ≤ (cover F).ncard := by
  obtain ⟨V', x', φ, a, hφ, hx', hr, au, aw⟩ := exists_third hG.rays uw
  have cov := cover_lift (F := F) hφ
  have hG' : Geometric x' (lift φ F) := by
    refine ⟨hr, base_lift hφ hx' hG.base, fun t ht hc => ?_⟩
    have hsub : ∀ w ∈ t, ∃ b ∈ cover F, φ b = w := fun w hw => by have := hc w hw; rw [cov] at this; exact this
    have em : (t.preimage φ hφ.injOn).map ⟨φ, hφ⟩ = t := by
      ext w; simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
      exact ⟨by rintro ⟨b, hb, rfl⟩; exact hb, fun hw => by obtain ⟨b, -, rfl⟩ := hsub w hw; exact ⟨b, hw, rfl⟩⟩
    refine mem_lift.2 ⟨t.preimage φ hφ.injOn, hG.full _ ⟨fun p hp q hq hpq => ?_, ?_⟩ fun b hb => ?_, fun w => ?_⟩
    · exact (adj_lift hφ hx').1 (ht.isClique (by simpa using hp) (by simpa using hq) fun e => hpq (hφ e))
    · rw [← ht.card_eq, ← Finset.card_map ⟨φ, hφ⟩, em]
    · obtain ⟨b', h1, h2⟩ := hsub (φ b) (by simpa using hb)
      exact hφ h2 ▸ h1
    · conv_lhs => rw [← em]
      simp
  have := nine_perp' h4 h5 h19 hG' (by rw [card_lift hφ, h9]) au aw ((adj_lift hφ hx').2 uw) (by
    rw [cov]
    rintro ⟨b, hb, rfl⟩
    exact ext b hb ⟨(adj_lift hφ hx').1 au, (adj_lift hφ hx').1 aw⟩) (hu.lift hφ hx') (hw.lift hφ hx')
  rwa [cov, Set.ncard_image_of_injective _ hφ] at this

end ForcedCosts
