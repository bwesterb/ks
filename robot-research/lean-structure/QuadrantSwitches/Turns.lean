import QuadrantSwitches.Five

/-! `t = 4`: the four untouched bases are the four turns of one of them (the equality case, math-model 024d), and the
list of weights at `t = 5`. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace QuadrantSwitches

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}

theorem turned_coord (hp : p ≠ 0) (X : Axes p a b) (y : E) :
    ⟪turned p a b y, a⟫_ℝ = -⟪y, b⟫_ℝ ∧ ⟪turned p a b y, b⟫_ℝ = ⟪y, a⟫_ℝ ∧ ⟪p, turned p a b y⟫_ℝ = ⟪p, y⟫_ℝ := by
  have F := X.frame hp
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact X.ab
  have np := norm_ne_zero_iff.2 hp
  unfold turned
  refine ⟨?_, ?_, ?_⟩
  · simp only [inner_add_left, real_inner_smul_left, X.pa, ba, real_inner_self_eq_norm_sq, X.norm_a]; ring
  · simp only [inner_add_left, real_inner_smul_left, X.pb, X.ab, real_inner_self_eq_norm_sq, X.norm_b]; ring
  · simp only [inner_add_right, real_inner_smul_right, X.pa, X.pb, real_inner_self_eq_norm_sq, real_inner_comm p y]
    field_simp; ring

theorem turned_quadrant (hp : p ≠ 0) (X : Axes p a b) {y : E} (hy : ∀ r : ℝ, y ≠ r • p) :
    quadrant p a b (turned p a b y) = quadrant p a b y + 1 ∧ angle p a b (turned p a b y) = angle p a b y := by
  obtain ⟨h1, h2, h3⟩ := turned_coord hp X y
  have s : side p (turned p a b y) = side p y := by unfold side; rw [h3]
  unfold quadrant angle
  rw [s, h1, h2, mul_neg]
  exact quarter (X.plane' hp hy)

theorem turned_inner (hp : p ≠ 0) (X : Axes p a b) (y z : E) : ⟪turned p a b y, turned p a b z⟫_ℝ = ⟪y, z⟫_ℝ := by
  obtain ⟨h1, h2, h3⟩ := turned_coord hp X y
  obtain ⟨k1, k2, k3⟩ := turned_coord hp X z
  rw [X.inner hp, X.inner hp y z, h1, h2, h3, k1, k2, k3]; ring

theorem turned_off (hp : p ≠ 0) (X : Axes p a b) {y : E} (hy : ∀ r : ℝ, y ≠ r • p) (r : ℝ) : turned p a b y ≠ r • p := by
  intro e
  obtain ⟨h1, h2, -⟩ := turned_coord hp X y
  rw [e, real_inner_smul_left, X.pa] at h1
  rw [e, real_inner_smul_left, X.pb] at h2
  exact X.plane hp hy ⟨by linarith, by linarith⟩

/-- **Four untouched bases are the four turns of one of them** (math-model 024d). -/
theorem rotations (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b)
    (h4 : (untouched x T p).card = 4) : ∃ B : ZMod 4 → Finset V, (∀ t, t ∈ untouched x T p ↔ ∃ j, t = B j) ∧
      ∀ j, ∀ u ∈ B j, ∃ w ∈ B (j + 1), ∃ r : ℝ, x w = r • turned p a b (x u) := by
  have fit : Fits x p (fun u => quadrant p a b (x u)) :=
    ⟨fun _ _ hh hu o => (geo_right hx hp X hh hu o).1, fun _ _ _ _ hu hw o _ _ => (geo_obtuse hp X hu hw o).1⟩
  have prop : Proper x p (fun u => quadrant p a b (x u)) := fun _ _ hu hw o => (geo_obtuse hp X hu hw o).1
  choose B hB1 hB2 using fun j => missed hx hT hp hB fit (prop.free j)
  have z : ∀ j : ZMod 4, j + 1 + 1 = j + 2 ∧ j + 1 + 2 = j + 3 ∧ j + 1 + 3 = j ∧ j + 2 + 1 = j + 3 ∧ j + 3 + 1 = j := by decide
  have inj : Function.Injective B := by
    intro i j e
    by_contra n
    -- a base would miss two colours
    have hc : ((B i).image fun u => quadrant p a b (x u)).card = 3 := by
      rw [Finset.card_image_of_injOn fun u hu w hw e => three_colours hx hT prop (hB1 i) hu hw e]
      exact (hT _ (mem_untouched.1 (hB1 i)).1).2
    have : ((B i).image fun u => quadrant p a b (x u)) ⊆ (Finset.univ.erase i).erase j := fun q hq => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
      exact Finset.mem_erase.2 ⟨hB2 j u (e ▸ hu), Finset.mem_erase.2 ⟨hB2 i u hu, Finset.mem_univ _⟩⟩
    have := Finset.card_le_card this
    rw [hc, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨fun q => n q.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)] at this
    exact absurd this (by decide)
  have onto : Finset.univ.image B = untouched x T p := by
    refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hB1 j
    · rw [Finset.card_image_of_injective _ inj, h4]; rfl
  refine ⟨B, fun t => ?_, fun j u hu => ?_⟩
  · rw [← onto, Finset.mem_image]
    exact ⟨fun ⟨j, _, e⟩ => ⟨j, e.symm⟩, fun ⟨j, e⟩ => ⟨j, Finset.mem_univ _, e.symm⟩⟩
  obtain ⟨e, he, o, k0, k1, k2, l0, l1, te⟩ := ordered hx hT hp X (hB1 j) (hB2 j)
  obtain ⟨f, hf, o', k0', k1', k2', l0', l1', te'⟩ := ordered hx hT hp X (hB1 (j + 1)) (hB2 (j + 1))
  have ae := fun i => active_of_untouched hx hT (hB1 j) (he i)
  have af := fun i => active_of_untouched hx hT (hB1 (j + 1)) (hf i)
  -- every group of a ray of the first base meets the second one
  have meet : ∀ i, ∃ i', angle p a b (x (f i')) = angle p a b (x (e i)) := by
    intro i
    have h0 : mult x T p (e i) ≠ 0 := Finset.card_ne_zero.2 ⟨_, Finset.mem_filter.2 ⟨hB1 j, he i⟩⟩
    have := mult_le hx hT hp hB (e i)
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, all⟩ :=
      top_structure hx hT hp hB (u := e i) (by omega)
    obtain ⟨w, hw, s⟩ := all _ (hB1 (j + 1))
    have hg := (angle_group hx hp X s).symm
    rw [te'] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> exact ⟨_, hg⟩
  have g : ∀ i, angle p a b (x (e i)) = angle p a b (x (f i)) := by
    have mem : ∀ i, angle p a b (x (e i)) = angle p a b (x (f 0)) ∨ angle p a b (x (e i)) = angle p a b (x (f 1)) ∨
        angle p a b (x (e i)) = angle p a b (x (f 2)) := by
      intro i
      obtain ⟨i', h⟩ := meet i
      fin_cases i'
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
    have m0 := mem 0; have m1 := mem 1; have m2 := mem 2
    have r1 : angle p a b (x (e 1)) = angle p a b (x (f 1)) := by
      rcases m1 with h | h | h
      · rcases m0 with h' | h' | h' <;> linarith
      · exact h
      · rcases m2 with h' | h' | h' <;> linarith
    intro i
    fin_cases i
    · show angle p a b (x (e 0)) = angle p a b (x (f 0))
      rcases m0 with h | h | h <;> linarith
    · exact r1
    · show angle p a b (x (e 2)) = angle p a b (x (f 2))
      rcases m2 with h | h | h <;> linarith
  obtain ⟨z1, z2, z3, z4, z5⟩ := z j
  have q : ∀ i, quadrant p a b (x (f i)) = quadrant p a b (x (e i)) + 1 := by
    intro i
    fin_cases i
    · show quadrant p a b (x (f 0)) = quadrant p a b (x (e 0)) + 1
      rw [k0', k0]
    · show quadrant p a b (x (f 1)) = quadrant p a b (x (e 1)) + 1
      rw [k1', k1, z2, z4]
    · show quadrant p a b (x (f 2)) = quadrant p a b (x (e 2)) + 1
      rw [k2', k2, z3, z5]
  have key := same_line hp X (u := fun i => turned p a b (x (e i))) (u' := fun i => x (f i))
    (fun i => ⟨by rw [(turned_coord hp X _).2.2]; exact (ae i).1, turned_off hp X (ae i).2⟩) af
    (fun i i' n => by show ⟪_, _⟫_ℝ = 0; rw [turned_inner hp X]; exact o i i' n) o'
    (fun i => by rw [(turned_quadrant hp X (ae i).2).1, q i])
    (fun i => by rw [(turned_quadrant hp X (ae i).2).2, g i])
  obtain ⟨i, rfl⟩ : ∃ i, u = e i := by
    rw [te] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with e | e | e <;> exact ⟨_, e⟩
  exact ⟨f i, hf i, key i⟩

theorem list_five : ∀ a b c d : Fin 6, (a : ℕ) + b + c + d ≤ 5 →
    ((b : ℕ) - a) + (c - b) + (d - c) + (a - d) ≤ 1 → (a : ℕ) + b + c + d ≠ 0 →
    let L : List (ℕ × ℕ × ℕ × ℕ) := [(1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 1, 0), (1, 1, 1, 1), (2, 1, 1, 1)]
    ((a : ℕ), (b : ℕ), (c : ℕ), (d : ℕ)) ∈ L ∨ ((b : ℕ), (c : ℕ), (d : ℕ), (a : ℕ)) ∈ L ∨
      ((c : ℕ), (d : ℕ), (a : ℕ), (b : ℕ)) ∈ L ∨ ((d : ℕ), (a : ℕ), (b : ℕ), (c : ℕ)) ∈ L := by decide +kernel

/-- **The weights at `t = 5`**: up to a turn, a group that meets an untouched base has the weights `(1,0,0,0)`, `(1,1,0,0)`,
`(1,1,1,0)`, `(1,1,1,1)` or `(2,1,1,1)`. -/
theorem weights_five (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b)
    (h5 : (untouched x T p).card = 5) {u : V} (hu : u ∈ usedRays x T p) :
    ∃ q : ZMod 4, (weight x T p a b u q, weight x T p a b u (q + 1), weight x T p a b u (q + 2), weight x T p a b u (q + 3)) ∈
      ([(1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 1, 0), (1, 1, 1, 1), (2, 1, 1, 1)] : List (ℕ × ℕ × ℕ × ℕ)) := by
  have h1 := weights hx hT hp hB X u
  have h2 := sum_weight_le (a := a) (b := b) hx hT hp u
  have h0 := mem_used.1 hu
  have h3 := le_weight (T := T) (a := a) (b := b) (SameGroup.refl (mult_active hx hT h0))
  have h4 := Finset.single_le_sum (f := weight x T p a b u) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (quadrant p a b (x u)))
  rw [h5] at h1 h2
  rw [steps_turned 0] at h1
  rw [sum_turned 0] at h2 h4
  generalize weight x T p a b u = W at *
  simp only [zero_add] at h1 h2 h4
  have key := list_five ⟨W 0, by omega⟩ ⟨W 1, by omega⟩ ⟨W 2, by omega⟩ ⟨W 3, by omega⟩ (by simpa using h2)
    (by simp only []; omega) (by simp only []; omega)
  rcases key with h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

end QuadrantSwitches
