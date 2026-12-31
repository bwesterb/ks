import HeightSupports.Bounds
import CommonMate.Main
import CommonMate.Private

/-!
# Section 4 of 056bc: an ordinary ray in the neighbourhood of `X`

`x : V → E` is a finite set of rays, `o` the pole `X`; bases, `r`, `k`, `a` as in `CommonMate` (056y).

* `needs_edge`: the observation of 056ba, section 1 (a selected ray that can be restored needs an extra pair), where some mates may be inactive.
* `reduced_bound`: the inequality 056ba (1), first part, for **any** pole and any kind of common perpendicular.
* `mate_case`, `extra_case`: the two cases of the text.
* `ordinary_count`, `slots_count`: four ordinary active rays, and `b` = (extra degree of `X`) + 1.
-/

open scoped InnerProductSpace
open Classical TriangleRules TwoThreefold CommonMate

namespace HeightSupports

/-! ### Rays that need an extra pair -/

/-- **"Omit one base and restore the ray."**  `F` has at most nine triples and cannot be met.  `v` is an active ray of the triple `A`; in every other
triple through `v` each other ray is inactive or lies in no further triple.  Then `v` has a specified perpendicular pair with an active ray that is
in no common triple.  (No minimality is needed.) -/
theorem needs_edge {V : Type} {H : SimpleGraph V} {S : Set V} {F : Finset (Finset V)} {x : V → E} {X : E} (h : Realises H S F x X)
    (h9 : F.card ≤ 9) (hF : ¬∃ c, Indep H S c ∧ Meets F c) {v : V} (hv : v ∈ S) {A : Finset V} (hA : A ∈ F) (hvA : v ∈ A)
    (hp : ∀ t ∈ F, v ∈ t → t ≠ A → ∀ u ∈ t, u ≠ v → u ∉ S ∨ ∀ s ∈ F, u ∈ s → s = t) :
    ∃ u ∈ S, H.Adj v u ∧ ∀ t ∈ F, v ∈ t → u ∉ t := by
  obtain ⟨c, c1, c2⟩ := can_meet h (Finset.erase_subset A F) (by rw [Finset.card_erase_of_mem hA]; omega)
  by_contra hcon
  push Not at hcon
  have missA : ∀ a ∈ A, a ∉ c := fun a ha hac => hF ⟨c, c1, fun t ht => by
    by_cases e : t = A
    · exact ⟨a, e ▸ ha, hac⟩
    · exact c2 t (Finset.mem_erase.2 ⟨e, ht⟩)⟩
  refine hF ⟨insert v {a | a ∈ c ∧ ¬H.Adj v a}, ⟨?_, ?_⟩, fun t ht => ?_⟩
  · rintro a (rfl | ha)
    · exact hv
    · exact c1.1 ha.1
  · rintro a (rfl | ha) b (rfl | hb) hab
    · exact H.loopless.irrefl _ hab
    · exact hb.2 hab
    · exact ha.2 hab.symm
    · exact c1.2 a ha.1 b hb.1 hab
  · by_cases hvt : v ∈ t
    · exact ⟨v, hvt, Or.inl rfl⟩
    have tA : t ≠ A := by rintro rfl; exact hvt hvA
    obtain ⟨a, a1, a2⟩ := c2 t (Finset.mem_erase.2 ⟨tA, ht⟩)
    refine ⟨a, a1, Or.inr ⟨a2, fun hva => ?_⟩⟩
    obtain ⟨s, hs, s1, s2⟩ := hcon a (c1.1 a2) hva
    have sA : s ≠ A := by rintro rfl; exact missA a s2 a2
    rcases hp s hs s1 sA a s2 (by rintro rfl; exact hvt a1) with e | e
    · exact e (c1.1 a2)
    · exact hvt (e t ht a1 ▸ s1)

/-! ### The count on the reduced graph -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (o : V)

/-- The bases that miss the pole. -/
noncomputable def away : Finset (Finset V) := {t ∈ bases G | o ∉ t}

/-- The multiplicity among the bases that miss the pole. -/
noncomputable def mulAway (y : V) : ℕ := ((away G o).filter fun t => y ∈ t).card

/-- **`k_F(v)`**: a mate `y` adds (its number of bases away from `X`) - 1, a partner in a retained pair of `P` its number of bases. -/
noncomputable def loadF (P : SimpleGraph V) (v : V) : ℕ :=
  ∑ y with G.Adj v y, if Together G v y then mulAway G o y - 1 else if P.Adj v y then mulAway G o y else 0

/-- **`ε(v)`**: 1 if `v` has a mate that is perpendicular to `X`. -/
noncomputable def eps (v : V) : ℕ := if ∃ y, Mate G v y ∧ G.Adj o y then 1 else 0

/-- `P` is a set of right angles between active rays. -/
def ActivePairs (P : SimpleGraph V) : Prop := ∀ a b, P.Adj a b → G.Adj a b ∧ Act G o a ∧ Act G o b

variable {G o}

theorem mulAway_le (y : V) : mulAway G o y ≤ mul G y := by
  unfold mulAway mul SixResidual.times away
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))

/-- A mate of the pole has lost at least one occurrence. -/
theorem mulAway_mate {y : V} (h : Together G o y) : mulAway G o y + 1 ≤ mul G y := by
  obtain ⟨t, ht, h1, h2⟩ := h
  unfold mulAway mul SixResidual.times away
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).2 ⟨t, ?_, ?_⟩)
  · exact Finset.mem_filter.2 ⟨ht, h2⟩
  · intro h; exact (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2 h1

theorem term_le (P : SimpleGraph V) (v y : V) :
    (if Together G v y then mulAway G o y - 1 else if P.Adj v y then mulAway G o y else 0) ≤ cost G v y := by
  have := mulAway_le (G := G) (o := o) y
  unfold cost
  split_ifs <;> omega

/-- "Restricting to `F` can only decrease `k`": so every upper bound for `k`, as `k(u) + k(v) ≤ 8` in 056n, holds for `k_F`. -/
theorem loadF_le (P : SimpleGraph V) (v : V) : loadF G o P v ≤ load G v := Finset.sum_le_sum fun y _ => term_le P v y

/-- One neighbour `y` with a smaller term lowers the whole count. -/
theorem loadF_drop (P : SimpleGraph V) {v y : V} (hy : G.Adj v y) {m : ℕ}
    (h : (if Together G v y then mulAway G o y - 1 else if P.Adj v y then mulAway G o y else 0) + m ≤ cost G v y) : loadF G o P v + m ≤ load G v := by
  have hm : y ∈ Finset.univ.filter fun y => G.Adj v y := Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
  unfold loadF load
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
  have := Finset.sum_le_sum fun z (_ : z ∈ (Finset.univ.filter fun y => G.Adj v y).erase y) => term_le (G := G) (o := o) P v z
  omega

end

section
variable {V : Type} [Fintype V] {x : V → E} {o v y : V}

local notation "G" => orthGraph x

/-- **"If `Y` is a mate of `v`"** (and of `X`): the correction is two, and `k_F(v) ≤ k(v) - 1`.  Any multiplicity of `Y`. -/
theorem mate_case (h : IsKS x) (P : SimpleGraph V) (ha : Act G v o) (h1 : Mate G v y) (h2 : Mate G o y) :
    both G v o = 2 ∧ loadF G o P v + 1 ≤ load G v ∧ mul G v + loadF G o P v + mul G o + 4 ≤ (bases G).card + eps G o v := by
  have hx := (QuadrantSwitches.ks_cannotBeZero h v).1
  have b := (both_eq hx ha).2 y h1.1 h2.1
  rw [ite_eq_left h1.2, ite_eq_left h2.2] at b
  have m := mulAway_mate h2.2
  have two : 1 ≤ mulAway G o y := by
    obtain ⟨-, t, ht, t1, t2⟩ := h1
    unfold mulAway away
    refine Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ht, fun h3 => ?_⟩, t2⟩⟩
    exact ha.2 (((SimpleGraph.mem_cliqueFinset_iff.1 ht).isClique) t1 h3 ha.1.symm)
  have d : loadF G o P v + 1 ≤ load G v := loadF_drop P h1.1 (by unfold cost; rw [ite_eq_left h1.2, ite_eq_left h1.2]; omega)
  have s := second_inequality h ha
  have := le_max_left (load G v) (load G o)
  have e : eps G o v = 1 := ite_eq_left ⟨y, h1, h2.1⟩
  exact ⟨b, d, by omega⟩

/-- **"If `Y` is an extra neighbour of `v`, it disappears from the count altogether."**  It then takes `r(Y)` with it, so the bound is even
`r(v) + k_F(v) ≤ T - 4 - r(X) + [X, Y mates] - r(Y)`. -/
theorem extra_case (h : IsKS x) (P : SimpleGraph V) (hP : ActivePairs G o P) (ha : Act G v o) (h1 : Extra G v y) (h2 : (G).Adj o y) :
    loadF G o P v + mul G y ≤ load G v ∧
      mul G v + loadF G o P v + mul G y + mul G o + 4 ≤ (bases G).card + if Together G o y then 1 else 0 := by
  have hx := (QuadrantSwitches.ks_cannotBeZero h v).1
  have b := (both_eq hx ha).2 y h1.1 h2
  rw [ite_eq_right h1.2] at b
  have np : ¬P.Adj v y := fun h3 => (hP _ _ h3).2.2.2 h2
  have d : loadF G o P v + mul G y ≤ load G v := loadF_drop P h1.1 (by unfold cost; rw [ite_eq_right h1.2, ite_eq_right h1.2, ite_eq_right np]; omega)
  have s := second_inequality h ha
  have := le_max_left (load G v) (load G o)
  exact ⟨d, by omega⟩

/-- **056ba (1), first inequality, for every pole**: `r(v) + k_F(v) ≤ T - 4 - r(X) + ε(v)` for every active `v` in a Kochen-Specker system, where `ε(v) = 1`
if `v` has a mate perpendicular to `X`.  Nothing is assumed about the neighbours of `X`: they may be private or not, mates or not. -/
theorem reduced_bound (h : IsKS x) (P : SimpleGraph V) (hP : ActivePairs G o P) (ha : Act G v o) :
    mul G v + loadF G o P v + mul G o + 4 ≤ (bases G).card + eps G o v := by
  have hx := (QuadrantSwitches.ks_cannotBeZero h v).1
  have s := second_inequality h ha
  have m := le_max_left (load G v) (load G o)
  have l := @loadF_le V _ (orthGraph x) o P v
  by_cases hy : ∃ y, (G).Adj v y ∧ (G).Adj o y
  · obtain ⟨y, h1, h2⟩ := hy
    by_cases t1 : Together G v y
    · by_cases t2 : Together G o y
      · have := (mate_case h P ha ⟨h1, t1⟩ ⟨h2, t2⟩).2.2; omega
      · have b := (both_eq hx ha).2 y h1 h2
        rw [ite_eq_left t1, ite_eq_right t2] at b
        have e : eps G o v = 1 := ite_eq_left ⟨y, ⟨h1, t1⟩, h2⟩
        omega
    · have c := (extra_case h P hP ha ⟨h1, t1⟩ h2).2
      split_ifs at c with t2
      · have : 1 ≤ mul G y := by have := mulAway_mate t2; omega
        omega
      · omega
  · push Not at hy
    have := (both_eq hx ha).1 hy
    omega

/-- **The numbers of the text**: twelve bases, `X` in three: `r(v) + k_F(v) ≤ 5 + ε(v)`; at most 6 always, at most 5 if `v` has no mate among the
neighbours of `X`. -/
theorem reduced_twelve (h : IsKS x) (h12 : (bases G).card = 12) (h3 : mul G o = 3) (P : SimpleGraph V) (hP : ActivePairs G o P) (ha : Act G v o) :
    mul G v + loadF G o P v ≤ 5 + eps G o v := by
  have := reduced_bound h P hP ha; omega

/-! ### Counting -/

/-- **The number of ordinary rays**: `X` in three bases, every other ray in one or two: `3 T - n - 2` rays lie in two bases. -/
theorem ordinary_count (h3 : mul G o = 3) (h12 : ∀ v, v ≠ o → mul G v = 1 ∨ mul G v = 2) :
    (Finset.univ.filter fun v => mul G v = 2).card + Fintype.card V + 2 = 3 * (bases G).card := by
  have a := sum_mul (x := x)
  have b : ∑ v, mul G v = ∑ v, (1 + (if mul G v = 2 then 1 else 0) + if v = o then 2 else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases e : v = o
    · subst e; rw [h3]; simp
    · rcases h12 v e with e' | e' <;> rw [e'] <;> simp [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ o] at b
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Finset.mem_univ, ite_true, Finset.sum_boole, Nat.cast_id] at b
  omega

/-- **Four ordinary active rays** on 29 rays, if `Y` is the only ordinary neighbour of `X`. -/
theorem four_active (h3 : mul G o = 3) (h12 : ∀ v, v ≠ o → mul G v = 1 ∨ mul G v = 2) (hT : (bases G).card = 12) (hn : Fintype.card V = 29)
    (hy : (G).Adj o y) (y2 : mul G y = 2) (only : ∀ u, (G).Adj o u → mul G u = 2 → u = y) :
    (Finset.univ.filter fun v => mul G v = 2 ∧ Act G o v).card = 4 := by
  have a := ordinary_count h3 h12
  have e : (Finset.univ.filter fun v => mul G v = 2 ∧ Act G o v) = (Finset.univ.filter fun v => mul G v = 2).erase y := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rintro rfl; exact h2.2 hy, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by rintro rfl; omega, fun h4 => h1 (only v h4 h2)⟩
  rw [e, Finset.card_erase_of_mem (by simp [y2])]
  omega

/-- **`Y` occurs only once among the nine bases.** -/
theorem once_away (hy : Mate G o y) (y2 : mul G y = 2) : mulAway G o y ≤ 1 := by have := mulAway_mate hy.2; omega

/-- **The number `b`** of bases away from `X` that contain a neighbour of `X` is the load `k(X)`, for any system. -/
theorem slots_eq_load (hx : BowTies.IsRays x) : ((away G o).filter fun t => ∃ u ∈ t, (G).Adj o u).card = load G o := by
  have a := untouched_count hx o
  have b : (bases G).card = mul G o + (away G o).card := by
    unfold mul SixResidual.times away
    exact (Finset.card_filter_add_card_filter_not _).symm
  have c := Finset.card_filter_add_card_filter_not (s := away G o) fun t => ∃ u ∈ t, (G).Adj o u
  have d : (away G o).filter (fun t => ¬∃ u ∈ t, (G).Adj o u) = free G o := by
    ext t
    unfold away free
    simp only [Finset.mem_filter, not_exists, not_and]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, fun h3 => ?_⟩, h2⟩
      have hc := SimpleGraph.mem_cliqueFinset_iff.1 h1
      obtain ⟨u, hu, hne⟩ := Finset.exists_mem_ne (by rw [hc.card_eq]; norm_num : 1 < t.card) o
      exact h2 u hu (hc.isClique h3 hu hne.symm)
  rw [d] at c
  omega

/-- **"`b` now counts one more than the extra degree of `X`"**: `Y` is a mate of `X` in two bases, all other neighbours of `X` are private. -/
theorem slots_count (hx : BowTies.IsRays x) (hy : Mate G o y) (y2 : mul G y = 2) (only : ∀ u, (G).Adj o u → u ≠ y → mul G u = 1) :
    ((away G o).filter fun t => ∃ u ∈ t, (G).Adj o u).card = extraDeg G o + 1 := by
  rw [slots_eq_load hx]
  unfold load extraDeg
  have e : ∀ u ∈ Finset.univ.filter (fun u => (G).Adj o u), cost G o u = (if ¬Together G o u then 1 else 0) + if u = y then 1 else 0 := by
    intro u hu
    have hu := (Finset.mem_filter.1 hu).2
    unfold cost
    by_cases h : u = y
    · subst h; simp [hy.2, y2]
    · rw [only u hu h]; by_cases t : Together G o u <;> simp [t, h]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq' _ y]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hy.1, ite_true, Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
  congr 2
  ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl

end

end HeightSupports
