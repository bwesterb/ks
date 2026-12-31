import PentagonCut.Angles

/-!
# The rows of one side (055, section 1)

`sideRules`: inequalities (2) and (3), the deselection observation and "every vertex can be 1" for a list `F` of bases.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)

namespace PentagonCut

variable {V : Type} {x : V → E} {c : Fin 5 → V} {F : Finset (Finset V)}

theorem mult_le (F : Finset (Finset V)) (v : V) : mult F v ≤ F.card := by classical exact Finset.card_filter_le _ _

open Classical in
theorem card_avoid (F : Finset (Finset V)) (v : V) : {t ∈ F | v ∉ t}.card = F.card - mult F v := by
  have := Finset.card_filter_add_card_filter_not (s := F) (fun t => v ∈ t)
  unfold mult; omega

open Classical in
theorem card_avoid_two (F : Finset (Finset V)) {v w : V} (h : ∀ t ∈ F, v ∈ t → w ∉ t) :
    {t ∈ F | v ∉ t ∧ w ∉ t}.card = F.card - mult F v - mult F w := by
  rw [← card_avoid]
  have e : mult F w = mult {t ∈ F | v ∉ t} w := by
    unfold mult
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro t ht
    exact ⟨fun hw => ⟨fun hv => h t ht hv hw, hw⟩, fun h => h.2⟩
  rw [e, ← card_avoid, Finset.filter_filter]

theorem not_both (hF : ∀ t ∈ F, IsBase x t) {v w : V} (hvw : v ≠ w) (h : ⟪x v, x w⟫_ℝ ≠ 0) : ∀ t ∈ F, v ∈ t → w ∉ t := fun t ht hv hw =>
  h ((hF t ht).isClique hv hw hvw).2

/-- A selection that contains `c i` gives one of the three rows at `i`. -/
theorem row_of (hc : IsPentagon x c) {s : Set V} (h1 : NoRightAngle x s) (h2 : ∀ t ∈ F, ∃ a ∈ t, a ∈ s) {i : Fin 5} (hi : c i ∈ s) :
    (c (i + 2) ∈ s ∧ Pair x c F i) ∨ (c (i + 3) ∈ s ∧ Pair x c F (i + 3)) ∨ (c (i + 2) ∉ s ∧ c (i + 3) ∉ s ∧ Single x c F i) := by
  have d : ∀ i : Fin 5, i ≠ i + 1 ∧ i ≠ i + 4 ∧ i + 2 ≠ i + 3 := by decide
  obtain ⟨d1, d4, d23⟩ := d i
  have n1 : c (i + 1) ∉ s := fun h => h1 _ hi _ h (hc.ne d1) (hc.orth i)
  have n4 : c (i + 4) ∉ s := fun h => h1 _ hi _ h (hc.ne d4) (hc.back i)
  have o := hc.orth (i + 2)
  rw [i21] at o
  have e : ∀ i : Fin 5, i + 1 ≠ i ∧ i + 1 ≠ i + 2 ∧ i + 3 ≠ i ∧ i + 3 ≠ i + 2 ∧ i + 4 ≠ i ∧ i + 4 ≠ i + 2 ∧ i + 1 ≠ i + 3 ∧ i + 4 ≠ i + 3 ∧ i + 2 ≠ i := by
    decide
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := e i
  by_cases h2' : c (i + 2) ∈ s
  · have n3 : c (i + 3) ∉ s := fun h => h1 _ h2' _ h (hc.ne d23) o
    refine Or.inl ⟨h2', s, h1, h2, fun j => ?_⟩
    rcases five i j with rfl | rfl | rfl | rfl | rfl <;> simp_all
  by_cases h3' : c (i + 3) ∈ s
  · refine Or.inr (Or.inl ⟨h3', s, h1, h2, fun j => ?_⟩)
    rw [i32]
    rcases five i j with rfl | rfl | rfl | rfl | rfl <;> simp_all
  · refine Or.inr (Or.inr ⟨h2', h3', s, h1, h2, fun j => ?_⟩)
    rcases five i j with rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem pair_left {i : Fin 5} (h : Pair x c F i) : ∃ s : Set V, NoRightAngle x s ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ s) ∧ (∀ j, c j ∈ s ↔ j = i ∨ j = i + 2) := by
  obtain ⟨s, h1, h2, h3⟩ := h
  exact ⟨s, h1, h2, fun j => by rw [h3]; simp⟩

/-- Deselecting a ray that is in no base. -/
theorem drop_row {S : Finset (Fin 5)} (hinj : Function.Injective c) (h : Row x c F S) {i : Fin 5} (hi : mult F (c i) = 0) : Row x c F (S.erase i) := by
  classical
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨s \ {c i}, fun a ha b hb => h1 a ha.1 b hb.1, fun t ht => ?_, fun j => ?_⟩
  · obtain ⟨a, ha, has⟩ := h2 t ht
    refine ⟨a, ha, has, ?_⟩
    rintro rfl
    exact Finset.notMem_empty t (Finset.card_eq_zero.1 hi ▸ Finset.mem_filter.2 ⟨ht, ha⟩)
  · rw [Set.mem_sdiff, h3, Finset.mem_erase, Set.mem_singleton_iff, hinj.eq_iff]; tauto

theorem sideRules (h6 : SixBases) (hx : IsRays x) (hc : IsPentagon x c) (hF : ∀ t ∈ F, IsBase x t) :
    SideRules (lap x c) F.card (fun i => mult F (c i)) (EdgeIn c F) (Single x c F) (Pair x c F) := by
  classical
  have nz := hx.ne_zero
  have o23 : ∀ i, ⟪x (c (i + 2)), x (c (i + 3))⟫_ℝ = 0 := fun i => by have := hc.orth (i + 2); rwa [i21] at this
  have d23 : ∀ i : Fin 5, i + 2 ≠ i + 3 := by decide
  have d02 : ∀ i : Fin 5, i ≠ i + 2 := by decide
  -- selections that respect `c i`
  have put : ∀ (i : Fin 5) (s : Set V), NoRightAngle x s → (∀ t ∈ F, c i ∉ t → ∃ a ∈ t, a ∈ s) → (∀ a ∈ s, ⟪x (c i), x a⟫_ℝ ≠ 0) →
      NoRightAngle x ({c i} ∪ s) ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ ({c i} ∪ s : Set V)) := fun i s h1 h2 h3 =>
    ⟨noRight_union (noRight_single _) h1 (by rintro q rfl; exact h3), fun t ht => by
      by_cases h : c i ∈ t
      · exact ⟨c i, h, Or.inl rfl⟩
      · obtain ⟨a, ha, has⟩ := h2 t ht h; exact ⟨a, ha, Or.inr has⟩⟩
  -- the third ray of a base through the edge opposite `c i`
  have third : ∀ i, EdgeIn c F (i + 2) → ∃ t ∈ F, c i ∉ t ∧ c (i + 2) ∈ t ∧ c (i + 3) ∈ t ∧ ∃ w ∈ t, w ≠ c (i + 2) ∧ w ≠ c (i + 3) ∧
      ⟪x (c (i + 2)), x w⟫_ℝ = 0 ∧ ⟪x (c (i + 3)), x w⟫_ℝ = 0 := fun i ⟨t, ht, h1, h2⟩ => by
    rw [i21] at h2
    obtain ⟨w, hw, w1, w2⟩ := SevenApart.third_of (hF t ht) (c (i + 2)) (c (i + 3))
    exact ⟨t, ht, fun h => not_both hF (hc.ne (d02 i)) (hc.chord hx i) t ht h h1, h1, h2, w, hw, w1.symm, w2.symm,
      ((hF t ht).isClique h1 hw w1).2, ((hF t ht).isClique h2 hw w2).2⟩
  have single : ∀ i, ¬Single x c F i → ∀ G : Finset (Finset V), G ⊆ F → (∀ t ∈ F, c i ∉ t → t ∉ G → c (i + 2) ∈ t ∧ c (i + 3) ∈ t) →
      1 - lap x c i - lap x c (i + 3) ≤ cap G.card := fun i hS G hG hGF => by
    obtain ⟨n, hn, n1, n2⟩ := exists_normal (x (c (i + 2))) (x (c (i + 3)))
    have ln := lap_normal hx hc i hn n1 n2
    by_contra hcon
    rw [← ln, not_le] at hcon
    obtain ⟨s, s1, s2, s3, -⟩ := budget h6 hx (F := G) (fun t ht => hF t (hG ht)) (nz (c i)) hn hcon none (by simp) (by simp)
    have in0 : ⟪x (c i), n⟫_ℝ ≠ 0 := inner_ne_zero (by rw [ln]; linarith [lap_sum_lt hx hc i])
    have m2 : c (i + 2) ∉ s := fun h => (s3 _ h).2 (by rwa [real_inner_comm])
    have m3 : c (i + 3) ∉ s := fun h => (s3 _ h).2 (by rwa [real_inner_comm])
    let W : Set V := {w | w ≠ c (i + 2) ∧ w ≠ c (i + 3) ∧ ⟪x (c (i + 2)), x w⟫_ℝ = 0 ∧ ⟪x (c (i + 3)), x w⟫_ℝ = 0}
    have par : ∀ w ∈ W, ∀ a, ⟪a, x w⟫_ℝ = 0 → ⟪a, n⟫_ℝ = 0 := fun w hw a h =>
      normal_unique (nz _) (nz _) (nz w) (o23 i) n1 n2 hw.2.2.1 hw.2.2.2 h
    have hW : NoRightAngle x (W ∪ s) := noRight_union (fun a ha b hb _ h => by
        have h1 := par b hb _ h
        exact nz a (inner_self_eq_zero.1 (normal_unique (nz _) (nz _) hn (o23 i) ha.2.2.1 ha.2.2.2 n1 n2 h1))) s1
      (fun q hq y hy h => (s3 y hy).2 (by rw [real_inner_comm]; exact par q hq _ (by rwa [real_inner_comm])))
    obtain ⟨p1, p2⟩ := put i (W ∪ s) hW (fun t ht hi => by
        by_cases h : t ∈ G
        · obtain ⟨a, ha, has⟩ := s2 t h; exact ⟨a, ha, Or.inr has⟩
        · obtain ⟨h1, h2⟩ := hGF t ht hi h
          obtain ⟨w, hw, w1, w2⟩ := SevenApart.third_of (hF t ht) (c (i + 2)) (c (i + 3))
          exact ⟨w, hw, Or.inl ⟨w1.symm, w2.symm, ((hF t ht).isClique h1 hw w1).2, ((hF t ht).isClique h2 hw w2).2⟩⟩)
      (by rintro a (ha | ha)
          · exact fun h => in0 (par a ha _ h)
          · exact (s3 a ha).1)
    have d : ∀ i : Fin 5, i + 2 ≠ i ∧ i + 3 ≠ i := by decide
    rcases row_of hc p1 p2 (i := i) (Or.inl rfl) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
    · rcases h with h | h | h
      · exact hc.ne (d i).1 h
      · exact h.1 rfl
      · exact m2 h
    · rcases h with h | h | h
      · exact hc.ne (d i).2 h
      · exact h.2.1 rfl
      · exact m3 h
    · exact hS h
  -- inequality (3): prescribe `c i` and the projection to the plane of `u`
  have proj : ∀ i (u : E), u ≠ 0 → cosSq (x (c i)) u < 1 → ∀ D : Option (V × V × E),
      (∀ y z n, D = some (y, z, n) → ⟪x y, x z⟫_ℝ = 0 ∧ n ≠ 0 ∧ ⟪x y, n⟫_ℝ = 0 ∧ ⟪x z, n⟫_ℝ = 0) → ∀ j,
      F.card - mult F (c i) + (if D.isSome then 1 else 0) ≤ j → cap j < 1 - cosSq (x (c i)) u →
      ∃ p : E, ⟪p, u⟫_ℝ = 0 ∧ ∃ s : Set V, c i ∈ s ∧ NoRightAngle x s ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ s) ∧ (∀ a ∈ s, a ≠ c i → ⟪p, x a⟫_ℝ ≠ 0) ∧
        ∀ y z n, D = some (y, z, n) → y ∈ s ∨ z ∈ s ∨ ⟪p, n⟫_ℝ ≠ 0 := fun i u hu h1 D hD j hj hcap => by
    obtain ⟨p, hp, pu, e⟩ := projection hu (nz (c i)) h1
    rw [← e] at hcap
    obtain ⟨s, s1, s2, s3, s4⟩ := budget h6 hx (F := {t ∈ F | c i ∉ t}) (fun t ht => hF t (Finset.mem_filter.1 ht).1) (nz (c i)) hp hcap D hD
      (by rwa [card_avoid])
    obtain ⟨p1, p2⟩ := put i s s1 (fun t ht hi => s2 t (Finset.mem_filter.2 ⟨ht, hi⟩)) (fun a ha => (s3 a ha).1)
    refine ⟨p, pu, {c i} ∪ s, Or.inl rfl, p1, p2, fun a ha hne => ?_, fun y z n h => ?_⟩
    · rcases ha with ha | ha
      · exact absurd ha hne
      · exact (s3 a ha).2
    · rcases s4 y z n h with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h.2)
  have cover : ∀ i, ¬Pair x c F i → ¬Pair x c F (i + 3) → ∀ D : Option (V × V × E),
      (D = none → EdgeIn c F (i + 2)) → (∀ n : E, ∀ y z, D = some (y, z, n) → y = c (i + 2) ∧ z = c (i + 3)) →
      (∀ y z n, D = some (y, z, n) → ⟪x y, x z⟫_ℝ = 0 ∧ n ≠ 0 ∧ ⟪x y, n⟫_ℝ = 0 ∧ ⟪x z, n⟫_ℝ = 0) →
      lap x c i + lap x c (i + 3) ≤ cap (F.card - mult F (c i) + if D.isSome then 1 else 0) := fun i h1 h2 D hD0 hD1 hD2 => by
    by_contra hcon
    obtain ⟨n, hn, n1, n2⟩ := exists_normal (x (c (i + 2))) (x (c (i + 3)))
    have ln := lap_normal hx hc i hn n1 n2
    obtain ⟨p, pn, s, s0, s1, s2, s3, s4⟩ := proj i n hn (by rw [ln]; linarith [lap_pos hx hc i, lap_pos hx hc (i + 3)]) D hD2 _ le_rfl
      (by rw [ln]; linarith)
    rcases row_of hc s1 s2 s0 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨m2, m3, -⟩
    · exact h1 h
    · exact h2 h
    have par : ∀ w : E, w ≠ 0 → ⟪x (c (i + 2)), w⟫_ℝ = 0 → ⟪x (c (i + 3)), w⟫_ℝ = 0 → ⟪p, w⟫_ℝ = 0 := fun w hw w1 w2 =>
      normal_unique (nz _) (nz _) hn (o23 i) w1 w2 n1 n2 pn
    rcases hDD : D with _ | ⟨y, z, m⟩
    · obtain ⟨t, ht, ti, t2, t3, w, hw, w1, w2, w3, w4⟩ := third i (hD0 hDD)
      obtain ⟨a, ha, has⟩ := s2 t ht
      have ea : a = w := by
        by_contra hne
        obtain ⟨p, q, r, h1, h2, h3, e⟩ := Finset.card_eq_three.1 (hF t ht).card_eq
        have d := hc.ne (d23 i)
        have hs : {c (i + 2), c (i + 3), w} ⊆ t := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> assumption
        have := Finset.eq_of_subset_of_card_le hs (by rw [(hF t ht).card_eq, Finset.card_eq_three.2 ⟨_, _, _, d, w1.symm, w2.symm, rfl⟩])
        rw [← this] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact m2 has
        · exact m3 has
        · exact hne rfl
      subst ea
      exact s3 a has (fun h => ti (h ▸ ha)) (par _ (nz a) w3 w4)
    · obtain ⟨rfl, rfl⟩ := hD1 m y z hDD
      obtain ⟨-, k2, k3, k4⟩ := hD2 _ _ _ hDD
      rcases s4 _ _ _ hDD with h | h | h
      · exact m2 h
      · exact m3 h
      · exact h (par m k2 k3 k4)
  refine
    { no_pair := fun i hP => ?_
      no_single := fun i hS => ?_
      no_single' := fun i hS he => ?_
      only_right := fun i hS hP => ?_
      only_left := fun i hS hP => ?_
      only_single := fun i h1 h2 => ?_
      only_single' := fun i h1 h2 he => ?_
      some_row := fun i hi => ?_
      drop_right := fun i hP hr => ?_
      drop_left := fun i hP hr => ?_ }
  · by_contra hcon
    rw [not_le] at hcon
    have ch := hc.chord hx i
    have nb := not_both hF (hc.ne (d02 i)) ch
    rw [← card_avoid_two F nb] at hcon
    obtain ⟨s, s1, s2, s3, -⟩ := budget h6 hx (F := {t ∈ F | c i ∉ t ∧ c (i + 2) ∉ t}) (fun t ht => hF t (Finset.mem_filter.1 ht).1)
      (nz (c i)) (nz (c (i + 2))) hcon none (by simp) (by simp)
    obtain ⟨p1, p2⟩ := put i ({c (i + 2)} ∪ s) (noRight_union (noRight_single _) s1 (by rintro q rfl y hy; exact (s3 y hy).2))
      (fun t ht hi => by
        by_cases h : c (i + 2) ∈ t
        · exact ⟨_, h, Or.inl rfl⟩
        · obtain ⟨a, ha, has⟩ := s2 t (Finset.mem_filter.2 ⟨ht, hi, h⟩); exact ⟨a, ha, Or.inr has⟩)
      (by rintro a (rfl | ha)
          · exact ch
          · exact (s3 a ha).1)
    rcases row_of hc p1 p2 (i := i) (Or.inl rfl) with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -, -⟩
    · exact hP h
    · exact p1 (c (i + 2)) (Or.inr (Or.inl rfl)) _ h (hc.ne (d23 i)) (o23 i)
    · exact h (Or.inr (Or.inl rfl))
  · have := single i hS {t ∈ F | c i ∉ t} (Finset.filter_subset _ _) (fun t ht h1 h2 => absurd (Finset.mem_filter.2 ⟨ht, h1⟩) h2)
    rwa [card_avoid] at this
  · obtain ⟨t, ht, ti, t2, t3, -⟩ := third i he
    have hm : t ∈ {t ∈ F | c i ∉ t} := Finset.mem_filter.2 ⟨ht, ti⟩
    have := single i hS ({t ∈ F | c i ∉ t}.erase t) ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _)) (fun t' ht' h1 h2 => by
      by_cases h : t' = t
      · subst h; exact ⟨t2, t3⟩
      · exact absurd (Finset.mem_erase.2 ⟨h, Finset.mem_filter.2 ⟨ht', h1⟩⟩) h2)
    rwa [Finset.card_erase_of_mem hm, card_avoid] at this
  · by_contra hcon
    obtain ⟨p, pu, s, s0, s1, s2, s3, -⟩ := proj i (x (c (i + 2))) (nz _) (lap_lt_one hx hc i) none (by simp) _ le_rfl (not_le.1 hcon)
    rcases row_of hc s1 s2 s0 with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
    · exact s3 _ h (hc.ne (d02 i).symm) pu
    · exact hP h
    · exact hS h
  · by_contra hcon
    rw [← lap_symm] at hcon
    have d03 : ∀ i : Fin 5, i + 3 ≠ i := by decide
    obtain ⟨p, pu, s, s0, s1, s2, s3, -⟩ := proj i (x (c (i + 3))) (nz _) (by rw [lap_symm]; exact lap_lt_one hx hc _) none (by simp) _ le_rfl
      (not_le.1 hcon)
    rcases row_of hc s1 s2 s0 with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
    · exact hP h
    · exact s3 _ h (hc.ne (d03 i)) pu
    · exact hS h
  · obtain ⟨n, hn, n1, n2⟩ := exists_normal (x (c (i + 2))) (x (c (i + 3)))
    exact cover i h1 h2 (some (c (i + 2), c (i + 3), n)) (by simp)
      (fun m y z h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.1.symm⟩)
      (fun y z m h => by
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨o23 i, hn, n1, n2⟩)
  · simpa using cover i h1 h2 none (fun _ => he) (by simp) (by simp)
  · obtain ⟨s, s1, s2, s3⟩ := one_can hx (F := {t ∈ F | c i ∉ t}) (fun t ht => hF t (Finset.mem_filter.1 ht).1) (by rwa [card_avoid]) (nz (c i))
    obtain ⟨p1, p2⟩ := put i s s1 (fun t ht h => s2 t (Finset.mem_filter.2 ⟨ht, h⟩)) s3
    rcases row_of hc p1 p2 (i := i) (Or.inl rfl) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · have := drop_row hc.inj hP hr
    have e : ∀ i : Fin 5, ({i, i + 2} : Finset (Fin 5)).erase (i + 2) = {i} := by decide
    rwa [e] at this
  · have := drop_row hc.inj hP hr
    have e : ∀ i : Fin 5, ({i, i + 2} : Finset (Fin 5)).erase i = {i + 2} := by decide
    rwa [e] at this

end PentagonCut
