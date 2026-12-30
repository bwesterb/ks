import OddHoles.Rays

/-! # Counting holes for one direction, and the components away from a ray (052, sections 2 and 4) -/

open Classical TriangleRules StarBases
open scoped InnerProductSpace

namespace OddHoles
variable {V : Type} {x : V → E}

/-! ### Definitions -/

/-- The rays that remain when `v` and all rays orthogonal to `v` are deleted. -/
def away (x : V → E) (v : V) : Set V := {u | u ≠ v ∧ ⟪x v, x u⟫_ℝ ≠ 0}

/-- A component of the right angles between the remaining rays. -/
abbrev Component (x : V → E) (v : V) := ((orthGraph x).induce (away x v)).ConnectedComponent

/-- The rays of a component. -/
def part {v : V} (K : Component x v) : Set V := {u | ∃ h : u ∈ away x v, ((orthGraph x).induce (away x v)).connectedComponentMk ⟨u, h⟩ = K}

/-- The bases of `F` with a ray in the component: its *contexts*.  (The text takes the two or three remaining rays of the base.) -/
noncomputable def contexts {v : V} (F : Finset (Finset V)) (K : Component x v) : Finset (Finset V) := {t ∈ F | ∃ u ∈ t, u ∈ part K}

/-- The bases in `F` rule out `v = 1`: an independent set that contains `v` misses a base of `F`. -/
def RulesOut (x : V → E) (F : Finset (Finset V)) (v : V) : Prop :=
  ∀ A : Finset V, Indep (orthGraph x) A → v ∈ A → ∃ t ∈ F, ∀ u ∈ t, u ∉ A

/-- A component is contradictory: no independent set of its rays meets all its contexts. -/
def Contradictory {v : V} (F : Finset (Finset V)) (K : Component x v) : Prop :=
  ∀ A : Finset V, Indep (orthGraph x) A → ↑A ⊆ part K → ∃ t ∈ contexts F K, ∀ u ∈ t, u ∉ A

/-! ### One direction -/

variable [Fintype V]

/-- The odd holes inside `W`. -/
noncomputable def holesIn (x : V → E) (W : Set V) : Finset (Finset V) := {C | IsOddHole (orthGraph x) C ∧ ↑C ⊆ W}

/-- **The same minimum-cost choice as in (3) of 052**: one vertex of every odd hole is a hitting set. -/
theorem choice_within (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) {F : Finset (Finset V)} (hF : Turns.Bases x F) {p : E} (hp : p ≠ 0)
    {W : Set V} (hW : ∀ t ∈ F, ∀ v ∈ t, v ∈ W ∨ ⟪p, x v⟫_ℝ = 0)
    (unc : ∀ A : Finset V, Indep (orthGraph x) A → ↑A ⊆ W → ∃ t ∈ F, ∀ v ∈ t, v ∉ A)
    (y : Finset V → V) (hy : ∀ C ∈ holesIn x W, y C ∈ C) : 1 ≤ ∑ C ∈ holesIn x W, (mult F (y C) : ℝ) * cosSq x p (y C) := by
  refine (cost_within hd hx hF hp hW unc ((holesIn x W).image y) fun C hC hCW => ?_).trans ?_
  · have : C ∈ holesIn x W := by simp [holesIn, hC, hCW]
    exact ⟨y C, hy C this, Finset.mem_image_of_mem y this⟩
  · exact Finset.sum_image_le_of_nonneg (fun v _ => mul_nonneg (Nat.cast_nonneg _) (cosSq_nonneg p v))

/-- **Three, counted with multiplicity**: the largest multiplicities on the odd holes inside `W` sum to at least 3. -/
theorem three_within (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) {F : Finset (Finset V)} (hF : Turns.Bases x F) {p : E} (hp : p ≠ 0)
    {W : Set V} (hW : ∀ t ∈ F, ∀ v ∈ t, v ∈ W ∨ ⟪p, x v⟫_ℝ = 0)
    (unc : ∀ A : Finset V, Indep (orthGraph x) A → ↑A ⊆ W → ∃ t ∈ F, ∀ v ∈ t, v ∉ A) :
    3 ≤ ∑ C ∈ holesIn x W, C.sup (mult F) := by
  have hh : ∀ C ∈ holesIn x W, ∃ v ∈ C, cosSq x p v < 1 / 2 := fun C hC => below_half hx (by simp [holesIn] at hC; exact hC.1) hp
  by_cases ne : Nonempty V
  · obtain ⟨v₀⟩ := ne
    let y : Finset V → V := fun C => if h : ∃ v ∈ C, cosSq x p v < 1 / 2 then h.choose else v₀
    have y1 : ∀ C ∈ holesIn x W, y C ∈ C := fun C hC => by simp only [y, hh C hC, dite_eq_left]; exact (hh C hC).choose_spec.1
    have y2 : ∀ C ∈ holesIn x W, cosSq x p (y C) < 1 / 2 := fun C hC => by simp only [y, hh C hC, dite_eq_left]; exact (hh C hC).choose_spec.2
    have h1 := choice_within hd hx hF hp hW unc y y1
    have le : ∀ C ∈ holesIn x W, (mult F (y C) : ℝ) * cosSq x p (y C) ≤ (C.sup (mult F) : ℕ) * (1 / 2) := fun C hC =>
      mul_le_mul (by exact_mod_cast Finset.le_sup (y1 C hC)) (y2 C hC).le (cosSq_nonneg _ _) (Nat.cast_nonneg _)
    obtain ⟨C, hC, hpos⟩ : ∃ C ∈ holesIn x W, 0 < (mult F (y C) : ℝ) * cosSq x p (y C) := by
      by_contra hn
      push Not at hn
      linarith [Finset.sum_nonpos hn]
    have m0 : (0 : ℝ) < mult F (y C) := by
      refine lt_of_le_of_ne (Nat.cast_nonneg _) fun e => ?_
      rw [← e, zero_mul] at hpos; exact lt_irrefl _ hpos
    have h2 := Finset.sum_lt_sum le ⟨C, hC, by
      calc _ < (mult F (y C) : ℝ) * (1 / 2) := mul_lt_mul_of_pos_left (y2 C hC) m0
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.le_sup (y1 C hC)) (by norm_num)⟩
    rw [← Finset.sum_mul] at h2
    have h3 : (2 : ℝ) < ((∑ C ∈ holesIn x W, C.sup (mult F) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  · obtain ⟨t, ht, -⟩ := unc ∅ (by simp [Indep]) (by simp)
    obtain ⟨v, -⟩ := Finset.card_pos.1 (by rw [(hF t ht).card_eq]; norm_num : 0 < t.card)
    exact absurd ⟨v⟩ ne

/-- With multiplicities at most `m` there are at least `3/m` odd holes inside `W`. -/
theorem holes_within (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) {F : Finset (Finset V)} (hF : Turns.Bases x F) {p : E} (hp : p ≠ 0)
    {W : Set V} (hW : ∀ t ∈ F, ∀ v ∈ t, v ∈ W ∨ ⟪p, x v⟫_ℝ = 0)
    (unc : ∀ A : Finset V, Indep (orthGraph x) A → ↑A ⊆ W → ∃ t ∈ F, ∀ v ∈ t, v ∉ A) {m : ℕ} (hm : ∀ v, mult F v ≤ m) :
    3 ≤ (holesIn x W).card * m :=
  (three_within hd hx hF hp hW unc).trans ((Finset.sum_le_card_nsmul _ _ m fun _ _ => Finset.sup_le fun v _ => hm v).trans (by simp))

/-! ### Components -/

omit [Fintype V] in
lemma part_away {v : V} {K : Component x v} {u : V} (h : u ∈ part K) : u ∈ away x v := h.1

omit [Fintype V] in
/-- A base with a ray in the component has its other rays there too, or orthogonal to `v`. -/
lemma contexts_inside {v : V} {F : Finset (Finset V)} (hF : Turns.Bases x F) (hv : ∀ t ∈ F, v ∉ t) (K : Component x v) :
    ∀ t ∈ contexts F K, ∀ w ∈ t, w ∈ part K ∨ ⟪x v, x w⟫_ℝ = 0 := by
  intro t ht w hw
  simp only [contexts, Finset.mem_filter] at ht
  obtain ⟨htF, u, hu, hu', huK⟩ := ht
  by_cases h : ⟪x v, x w⟫_ℝ = 0
  · exact .inr h
  · left
    have hw' : w ∈ away x v := ⟨fun e => hv t htF (e ▸ hw), h⟩
    refine ⟨hw', ?_⟩
    by_cases e : w = u
    · subst e; exact huK
    · rw [← huK]
      exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (show (orthGraph x).Adj w u from (hF t htF).isClique hw hu e))

/-- **At least one component is contradictory** if the bases in `F`, none through `v`, rule out `v = 1`. -/
theorem exists_contradictory (hx : BowTies.IsRays x) {v : V} {F : Finset (Finset V)} (hF : Turns.Bases x F) (hv : ∀ t ∈ F, v ∉ t) (h0 : RulesOut x F v) :
    ∃ K : Component x v, Contradictory F K := by
  by_contra hn
  simp only [Contradictory] at hn
  push Not at hn
  choose A iA sA mA using hn
  let B : Finset V := Finset.univ.filter fun u => u = v ∨ ∃ K : Component x v, u ∈ A K
  have memB : ∀ u, u ∈ B ↔ u = v ∨ ∃ K : Component x v, u ∈ A K := fun u => by simp [B]
  have hva : ∀ K, ∀ u ∈ A K, ¬(orthGraph x).Adj v u := fun K u hu h => (part_away (sA K hu)).2 h.2
  obtain ⟨t, ht, hmiss⟩ := h0 B (by
    intro a ha b hb hab
    rw [memB] at ha hb
    rcases ha with rfl | ⟨K, ha⟩ <;> rcases hb with rfl | ⟨K', hb⟩
    · exact hab.ne rfl
    · exact hva K' b hb hab
    · exact hva K a ha hab.symm
    · obtain ⟨h1, e1⟩ := sA K ha
      obtain ⟨h2, e2⟩ := sA K' hb
      have : K = K' := by
        rw [← e1, ← e2]
        exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (show (orthGraph x).Adj a b from hab))
      subst this
      exact iA K a ha b hb hab) ((memB v).2 (.inl rfl))
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ t, cosSq x (x v) u ≠ 0 := by
    by_contra hz
    push Not at hz
    have := cosSq_base hx (hx.ne_zero v) (hF t ht)
    rw [Finset.sum_eq_zero hz] at this; norm_num at this
  have hu' : u ∈ away x v := ⟨fun e => hv t ht (e ▸ hu), fun e => hu0 (cosSq_zero e)⟩
  let K : Component x v := ((orthGraph x).induce (away x v)).connectedComponentMk ⟨u, hu'⟩
  obtain ⟨w, hw, hwA⟩ := mA K t (by simp only [contexts, Finset.mem_filter]; exact ⟨ht, u, hu, hu', rfl⟩)
  exact hmiss w hw ((memB w).2 (.inr ⟨K, hwA⟩))

omit [Fintype V] in
lemma contexts_bases {v : V} {F : Finset (Finset V)} (hF : Turns.Bases x F) (K : Component x v) : Turns.Bases x (contexts F K) :=
  fun t ht => hF t (Finset.mem_filter.1 ht).1

/-- **Inequality (1) inside a contradictory component**, for the direction of `v`: `S` has to meet only the odd holes of that
component, and `r` counts only its contexts. -/
theorem component_cost (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) {v : V} {F : Finset (Finset V)} (hF : Turns.Bases x F) (hv : ∀ t ∈ F, v ∉ t)
    {K : Component x v} (hK : Contradictory F K) (S : Finset V) (hS : ∀ C ∈ holesIn x (part K), ∃ u ∈ C, u ∈ S) :
    1 ≤ ∑ u ∈ S, (mult (contexts F K) u : ℝ) * cosSq x (x v) u :=
  cost_within hd hx (contexts_bases hF K) (hx.ne_zero v) (contexts_inside hF hv K) hK S fun C h1 h2 => hS C (by simp [holesIn, h1, h2])

/-- **Section 4**: the largest context counts on the odd holes of a contradictory component sum to at least 3. -/
theorem component_three (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) {v : V} {F : Finset (Finset V)} (hF : Turns.Bases x F) (hv : ∀ t ∈ F, v ∉ t)
    {K : Component x v} (hK : Contradictory F K) : 3 ≤ ∑ C ∈ holesIn x (part K), C.sup (mult (contexts F K)) :=
  three_within hd hx (contexts_bases hF K) (hx.ne_zero v) (contexts_inside hF hv K) hK

/-- **The type statement** (section 2): in a component without an odd hole, every ray `y` lies in an independent set
of the component that meets all its contexts; and every set `Q` of rays of the component with `∑ (v·q)² < 1` (for example a
clique that is no whole context) can be missed by such a set. -/
theorem component_type (hd : HolesDecide (orthGraph x)) (hx : BowTies.IsRays x) {v : V} {F : Finset (Finset V)} (hF : Turns.Bases x F) (hv : ∀ t ∈ F, v ∉ t)
    {K : Component x v} (hK : holesIn x (part K) = ∅) :
    (∀ y ∈ part K, ∃ A, Indep (orthGraph x) A ∧ ↑A ⊆ part K ∧ (∀ t ∈ contexts F K, ∃ u ∈ t, u ∈ A) ∧ y ∈ A) ∧
    ∀ Q : Finset V, ↑Q ⊆ part K → ∑ q ∈ Q, cosSq x (x v) q < 1 →
      ∃ A, Indep (orthGraph x) A ∧ ↑A ⊆ part K ∧ (∀ t ∈ contexts F K, ∃ u ∈ t, u ∈ A) ∧ ∀ q ∈ Q, q ∉ A := by
  let w : V → ℝ := fun u => if u ∈ part K then cosSq x (x v) u else 0
  have cw := cosWeights hx (hx.ne_zero v)
  have w0 : ∀ u, 0 ≤ w u := fun u => by simp only [w]; split_ifs; exacts [cosSq_nonneg _ _, le_refl _]
  have wl : ∀ u, w u ≤ cosSq x (x v) u := fun u => by simp only [w]; split_ifs; exacts [le_refl _, cosSq_nonneg _ _]
  have hw : CliqueWeights (orthGraph x) w := ⟨w0, fun K hK => (Finset.sum_le_sum fun u _ => wl u).trans (cw.clique K hK)⟩
  have sub : ∀ u, w u ≠ 0 → u ∈ part K := fun u h => by by_contra hn; exact h (by simp [w, hn])
  have hFw : ∀ t ∈ contexts F K, (orthGraph x).IsClique ↑t ∧ ∑ u ∈ t, w u = 1 := by
    intro t ht
    refine ⟨(contexts_bases hF K t ht).isClique, ?_⟩
    rw [← cosSq_base hx (hx.ne_zero v) (contexts_bases hF K t ht)]
    refine Finset.sum_congr rfl fun u hu => ?_
    rcases contexts_inside hF hv K t ht u hu with h | h
    · simp [w, h]
    · simp only [w, cosSq_zero h, ite_self]
  have hP : PerfectOn (orthGraph x) {u | w u ≠ 0} := hd _ (by
    intro C hC
    have : ¬↑C ⊆ part K := fun h => by
      have : C ∈ holesIn x (part K) := by simp [holesIn, hC, h]
      rw [hK] at this; simp at this
    obtain ⟨u, h1, h2⟩ := Set.not_subset.1 this
    exact ⟨u, h1, fun h => h2 (sub u h)⟩)
  constructor
  · intro y hy
    obtain ⟨A, h1, h2, h3, h4⟩ := extends_member hw hFw hP (y := y) (by
      simp only [w, hy, ite_true]
      exact cosSq_pos hx (hx.ne_zero v) (part_away hy).2)
    exact ⟨A, h1, fun u hu => sub u (h2 u hu), h3, h4⟩
  · intro Q _ hs
    obtain ⟨A, h1, h2, h3, h4⟩ := extends_empty hw hFw hP (Q := Q) ((Finset.sum_le_sum fun u _ => wl u).trans_lt hs)
    exact ⟨A, h1, fun u hu => sub u (h2 u hu), h3, h4⟩

end OddHoles
