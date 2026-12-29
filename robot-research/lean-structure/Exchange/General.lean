import Exchange.Main

/-!
# Exchange: general forms

1. `loose_exact`: the number of loose sets of any finite family, exactly; what equality in `2n - 5T`
   means; a ray in many bases (`star_29`, `star_30`).
2. `exchange_general`, `common_general`: any number of values, any local constraints.
3. `linked_general`: any uncolourable hypergraph whose edges are cliques of a conflict relation, any
   first assignment, any second assignment without a conflict; `linked_weights`: "more than 1/2" for
   weights with sum at most 1 on conflicting pairs; `linked_space`: circles of 45 degrees in a real or
   complex inner product space of any dimension, with full or partial bases.
4. `lemmaH_general`, `lemmaH_space`: `p` in the gaps of several bases.
-/

open scoped InnerProductSpace
open TriangleRules

namespace Exchange.General

/-! ### 1. Loose sets, counted exactly -/

section Loose
variable {V : Type*} [DecidableEq V]

/-- The number of sets of `T` that contain `v`. -/
def deg (T : Finset (Finset V)) (v : V) : ℕ := (T.filter fun t => v ∈ t).card

/-- The number of vertices of `t` that lie in two or more sets of `T`. -/
def shared (T : Finset (Finset V)) (t : Finset V) : ℕ := (t.filter fun v => 2 ≤ deg T v).card

theorem mem_loose_iff {T : Finset (Finset V)} {t : Finset V} (ht : t ∈ T) :
    (∀ s ∈ T, s ≠ t → Disjoint s t) ↔ shared T t = 0 := by
  rw [shared, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h v hv h2
    obtain ⟨s, hs, hne⟩ := Finset.exists_mem_ne h2 t
    obtain ⟨hs, hvs⟩ := Finset.mem_filter.1 hs
    exact Finset.disjoint_left.1 (h s hs hne) hvs hv
  · intro h s hs hne
    rw [Finset.disjoint_left]
    intro v hvs hvt
    exact h hvt (Finset.one_lt_card.2
      ⟨s, Finset.mem_filter.2 ⟨hs, hvs⟩, t, Finset.mem_filter.2 ⟨ht, hvt⟩, hne⟩)

theorem double_count (T : Finset (Finset V)) (P : V → Prop) [DecidablePred P] :
    ∑ t ∈ T, (t.filter P).card = ∑ v ∈ T.biUnion id, if P v then deg T v else 0 := by
  have h1 : ∀ t ∈ T, (t.filter P).card =
      ∑ v ∈ T.biUnion id, if (v ∈ t ∧ P v) then 1 else 0 := by
    intro t ht
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_biUnion, id]
    exact ⟨fun h => ⟨⟨t, ht, h.1⟩, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hP : P v
  · simp only [hP, and_true, ite_true, deg, Finset.card_filter]
  · simp [hP]

/-- **Loose sets, exactly.**  For every finite family `T` of finite sets, with `n` the number of
covered vertices:  `loose = 2n + |T| - 2 Σ|t| + Σ_v (deg v - 2)⁺ + Σ_t (shared t - 1)⁺`.
(Subtraction in `ℕ` is the positive part.) -/
theorem loose_exact (T : Finset (Finset V)) :
    (loose T).card + 2 * ∑ t ∈ T, t.card =
      2 * (T.biUnion id).card + T.card + ∑ v ∈ T.biUnion id, (deg T v - 2) +
        ∑ t ∈ T, (shared T t - 1) := by
  have hS : ∑ t ∈ T, t.card = ∑ v ∈ T.biUnion id, deg T v := by
    have := double_count T fun _ => True
    simpa using this
  have hH : ∑ t ∈ T, shared T t = ∑ v ∈ T.biUnion id, if 2 ≤ deg T v then deg T v else 0 :=
    double_count T fun v => 2 ≤ deg T v
  have hpos : ∀ v ∈ T.biUnion id, 1 ≤ deg T v := by
    intro v hv
    obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.1 hv
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hvt⟩⟩
  have e1 : (loose T).card + ∑ t ∈ T, shared T t = T.card + ∑ t ∈ T, (shared T t - 1) := by
    have hl : loose T = T.filter fun t => shared T t = 0 :=
      Finset.filter_congr fun t ht => mem_loose_iff ht
    rw [hl, Finset.card_filter, Finset.card_eq_sum_ones T, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> omega
  have e2 : (∑ v ∈ T.biUnion id, if 2 ≤ deg T v then deg T v else 0) +
      (2 * (T.biUnion id).card + ∑ v ∈ T.biUnion id, (deg T v - 2)) =
      2 * ∑ v ∈ T.biUnion id, deg T v := by
    rw [Finset.mul_sum, mul_comm 2 (T.biUnion id).card, ← smul_eq_mul (a := (T.biUnion id).card),
      ← Finset.sum_const, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := hpos v hv
    split_ifs <;> omega
  omega

variable {T : Finset (Finset V)}

theorem loose_sub : loose T ⊆ T := Finset.filter_subset _ _

theorem star_disjoint (v : V) (hv : 2 ≤ deg T v) :
    Disjoint (T.filter fun t => v ∈ t) (loose T) := by
  rw [Finset.disjoint_left]
  intro t ht hl
  obtain ⟨htT, hvt⟩ := Finset.mem_filter.1 ht
  have h0 := (mem_loose_iff htT).1 (Finset.mem_filter.1 hl).2
  rw [shared, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact h0 hvt hv

variable [Fintype V]

/-- Triples that cover all `n` vertices:
`loose = 2n - 5|T| + Σ_v (deg v - 2)⁺ + Σ_t (shared t - 1)⁺`. -/
theorem loose_triples (h3 : ∀ t ∈ T, t.card = 3) (hc : ∀ v, ∃ t ∈ T, v ∈ t) :
    (loose T).card + 5 * T.card =
      2 * Fintype.card V + ∑ v, (deg T v - 2) + ∑ t ∈ T, (shared T t - 1) := by
  have h := loose_exact T
  rw [show T.biUnion id = Finset.univ by ext v; simpa using hc v, Finset.card_univ,
    Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul] at h
  omega

/-- **Equality.**  There are exactly `2n - 5|T|` loose triples iff every vertex lies in at most two
triples and every triple has at most one shared vertex: the other triples form disjoint pairs with
one common vertex (bow-ties). -/
theorem loose_equality (h3 : ∀ t ∈ T, t.card = 3) (hc : ∀ v, ∃ t ∈ T, v ∈ t) :
    (loose T).card + 5 * T.card = 2 * Fintype.card V ↔
      (∀ v, deg T v ≤ 2) ∧ ∀ t ∈ T, shared T t ≤ 1 := by
  have h := loose_triples h3 hc
  have a : (∑ v, (deg T v - 2) = 0) ↔ ∀ v, deg T v ≤ 2 := by
    simp [Finset.sum_eq_zero_iff, Nat.sub_eq_zero_iff_le]
  have b : (∑ t ∈ T, (shared T t - 1) = 0) ↔ ∀ t ∈ T, shared T t ≤ 1 := by
    simp [Finset.sum_eq_zero_iff, Nat.sub_eq_zero_iff_le]
  rw [← a, ← b]
  omega

/-- A vertex in `k` triples adds `k - 2` loose ones. -/
theorem loose_with_star (h3 : ∀ t ∈ T, t.card = 3) (hc : ∀ v, ∃ t ∈ T, v ∈ t) (v : V) :
    2 * Fintype.card V + (deg T v - 2) ≤ (loose T).card + 5 * T.card := by
  have h := loose_triples h3 hc
  have : deg T v - 2 ≤ ∑ v, (deg T v - 2) :=
    Finset.single_le_sum (f := fun v => deg T v - 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  omega

/-- **A vertex in many triples.**  A vertex lies in at most `3|T| - n + 1` triples.  If it lies in
exactly that many (and in at least two), every other triple is loose. -/
theorem star (h3 : ∀ t ∈ T, t.card = 3) (hc : ∀ v, ∃ t ∈ T, v ∈ t) (v : V) (hv : 2 ≤ deg T v) :
    Fintype.card V + deg T v ≤ 3 * T.card + 1 ∧
    (Fintype.card V + deg T v = 3 * T.card + 1 → ∀ t ∈ T, v ∈ t ∨ t ∈ loose T) := by
  have h1 := loose_with_star h3 hc v
  have hd := star_disjoint (T := T) v hv
  have hsub : (T.filter fun t => v ∈ t) ∪ loose T ⊆ T :=
    Finset.union_subset (Finset.filter_subset _ _) loose_sub
  have hcard := Finset.card_union_of_disjoint hd
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  change deg T v + _ ≤ _ at hle
  refine ⟨by omega, fun he t ht => ?_⟩
  have hu : (T.filter fun t => v ∈ t) ∪ loose T = T := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hcard]
    change _ ≤ deg T v + _
    omega
  rw [← hu] at ht
  rcases Finset.mem_union.1 ht with h | h
  · exact Or.inl (Finset.mem_filter.1 h).2
  · exact Or.inr h

end Loose

section Eleven
open Classical

variable {V : Type} [Fintype V] {x : V → E}

theorem crit_cover {G : SimpleGraph V} (h : Critical G) :
    (∀ t ∈ G.cliqueFinset 3, t.card = 3) ∧ ∀ v, ∃ t ∈ G.cliqueFinset 3, v ∈ t :=
  ⟨fun _ ht => (SimpleGraph.mem_cliqueFinset_iff.1 ht).card_eq, fun q => by
    obtain ⟨a, b, qa, qb, ab⟩ := h.in_triangle q
    exact ⟨{q, a, b}, tri_of_adj qa qb ab, by simp⟩⟩

/-- **11 bases on 29 rays** (system with fewest rays).  (a) With exactly three loose bases every ray
lies in at most two bases and every base shares at most one ray.  (b) A ray lies in at most five
bases.  (c) If one lies in five, the other six bases are loose. -/
theorem star_29 (h : IsSmallestKS x) (hn : Fintype.card V = 29)
    (hT : ((orthGraph x).cliqueFinset 3).card = 11) :
    ((loose ((orthGraph x).cliqueFinset 3)).card = 3 →
      (∀ v, deg ((orthGraph x).cliqueFinset 3) v ≤ 2) ∧
      ∀ t ∈ (orthGraph x).cliqueFinset 3, shared ((orthGraph x).cliqueFinset 3) t ≤ 1) ∧
    ∀ v, deg ((orthGraph x).cliqueFinset 3) v ≤ 5 ∧
      (deg ((orthGraph x).cliqueFinset 3) v = 5 → ∀ t ∈ (orthGraph x).cliqueFinset 3,
        v ∈ t ∨ t ∈ loose ((orthGraph x).cliqueFinset 3)) := by
  obtain ⟨h3, hc⟩ := crit_cover h.critical
  refine ⟨fun hl => (loose_equality h3 hc).1 (by omega), fun v => ?_⟩
  by_cases hv : 2 ≤ deg ((orthGraph x).cliqueFinset 3) v
  · obtain ⟨h1, h2⟩ := star h3 hc v hv
    exact ⟨by omega, fun h5 => h2 (by omega)⟩
  · exact ⟨by omega, fun h5 => by omega⟩

/-- **11 bases on 30 rays**: the same with five loose bases, and at most four bases through a ray;
if there are four, the other seven are loose. -/
theorem star_30 (h : IsSmallestKS x) (hn : Fintype.card V = 30)
    (hT : ((orthGraph x).cliqueFinset 3).card = 11) :
    ((loose ((orthGraph x).cliqueFinset 3)).card = 5 →
      (∀ v, deg ((orthGraph x).cliqueFinset 3) v ≤ 2) ∧
      ∀ t ∈ (orthGraph x).cliqueFinset 3, shared ((orthGraph x).cliqueFinset 3) t ≤ 1) ∧
    ∀ v, deg ((orthGraph x).cliqueFinset 3) v ≤ 4 ∧
      (deg ((orthGraph x).cliqueFinset 3) v = 4 → ∀ t ∈ (orthGraph x).cliqueFinset 3,
        v ∈ t ∨ t ∈ loose ((orthGraph x).cliqueFinset 3)) := by
  obtain ⟨h3, hc⟩ := crit_cover h.critical
  refine ⟨fun hl => (loose_equality h3 hc).1 (by omega), fun v => ?_⟩
  by_cases hv : 2 ≤ deg ((orthGraph x).cliqueFinset 3) v
  · obtain ⟨h1, h2⟩ := star h3 hc v hv
    exact ⟨by omega, fun h5 => h2 (by omega)⟩
  · exact ⟨by omega, fun h5 => by omega⟩

end Eleven

/-! ### 2. Exchange for any local constraints -/

section Constraints
variable {V A ι : Type*}

/-- Constraint `i` only looks at the vertices of `scope i`. -/
def Local (scope : ι → Set V) (ok : ι → (V → A) → Prop) : Prop :=
  ∀ i c d, (∀ v ∈ scope i, c v = d v) → (ok i c ↔ ok i d)

/-- `c` and `d` differ at `v` and at `w`, and some constraint looks at both. -/
def Link (scope : ι → Set V) (c d : V → A) (v w : V) : Prop :=
  c v ≠ d v ∧ c w ≠ d w ∧ ∃ i, v ∈ scope i ∧ w ∈ scope i

open Classical in
/-- `d` on `K`, `c` elsewhere. -/
noncomputable def swap (K : Set V) (c d : V → A) (v : V) : A := if v ∈ K then d v else c v

variable {scope : ι → Set V} {ok : ι → (V → A) → Prop}

/-- **Exchange, general.**  Any set `A` of values, any constraints.  If `K` is closed under links,
constraint `i` sees only `d` after the exchange if it looks at a vertex of `K` where `c` and `d`
differ, and only `c` otherwise. -/
theorem exchange_general (hl : Local scope ok) (c d : V → A) (K : Set V)
    (hK : ∀ v ∈ K, ∀ w, Link scope c d v w → w ∈ K) (i : ι) :
    ((∃ v ∈ scope i, v ∈ K ∧ c v ≠ d v) → (ok i (swap K c d) ↔ ok i d)) ∧
    ((¬∃ v ∈ scope i, v ∈ K ∧ c v ≠ d v) → (ok i (swap K c d) ↔ ok i c)) := by
  constructor
  · rintro ⟨v, hv, hvK, hne⟩
    refine hl i _ _ fun w hw => ?_
    unfold swap
    split_ifs with hwK
    · rfl
    · by_contra hw'
      exact hwK (hK v hvK w ⟨hne, hw', i, hv, hw⟩)
  · intro hn
    refine hl i _ _ fun w hw => ?_
    unfold swap
    split_ifs with hwK
    · by_contra hw'
      exact hn ⟨w, hw, hwK, fun e => hw' e.symm⟩
    · rfl

/-- **A mistake of both, general.**  If the constraints cannot all be met, any two assignments
violate a common constraint, or a chain of links joins a constraint violated by `c` to one violated
by `d`. -/
theorem common_general (hl : Local scope ok) (hno : ∀ c : V → A, ∃ i, ¬ok i c) (c d : V → A) :
    (∃ i, ¬ok i c ∧ ¬ok i d) ∨
    ∃ i j v w, ¬ok i c ∧ ¬ok j d ∧ v ∈ scope i ∧ w ∈ scope j ∧ c v ≠ d v ∧ c w ≠ d w ∧
      Relation.ReflTransGen (Link scope c d) v w := by
  let K : Set V := {w | ∃ i v, ¬ok i c ∧ v ∈ scope i ∧ c v ≠ d v ∧
    Relation.ReflTransGen (Link scope c d) v w}
  have hK : ∀ v ∈ K, ∀ w, Link scope c d v w → w ∈ K := by
    rintro v ⟨i, u, h1, h2, h3, h4⟩ w hvw
    exact ⟨i, u, h1, h2, h3, h4.tail hvw⟩
  obtain ⟨j, hj⟩ := hno (swap K c d)
  obtain ⟨h1, h2⟩ := exchange_general hl c d K hK j
  by_cases hm : ∃ v ∈ scope j, v ∈ K ∧ c v ≠ d v
  · obtain ⟨w, hw, ⟨i, v, a1, a2, a3, a4⟩, hne⟩ := id hm
    exact Or.inr ⟨i, j, v, w, a1, fun e => hj ((h1 hm).2 e), a2, hw, a3, hne, a4⟩
  · have hc : ¬ok j c := fun e => hj ((h2 hm).2 e)
    refine Or.inl ⟨j, hc, fun e => hc ((hl j c d fun v hv => ?_).2 e)⟩
    by_contra hne
    exact hm ⟨v, hv, ⟨j, v, hc, hv, hne, Relation.ReflTransGen.refl⟩, hne⟩

end Constraints

/-! ### 3. Linked gaps without space -/

section Linked
variable {V : Type*} (R : V → V → Prop) (T : Set (Set V)) (c d : Set V)

/-- The 1s of `c` (0 in `d`) that a chain joins to a mistake of `c`.  The chain is in turn 1 in `c`
only and 1 in `d` only.  It starts at a 1 of `c` in conflict with another 1 of `c`, or next to a
1 of `d` in a set of `T` without a 1 of `c`. -/
inductive Linked : V → Prop
  | conflict {v w : V} : v ∈ c → v ∉ d → w ∈ c → v ≠ w → R v w → Linked v
  | missed {t : Set V} {y v : V} : t ∈ T → (∀ w ∈ t, w ∉ c) → y ∈ t → y ∈ d → v ∈ c → v ∉ d →
      R y v → Linked v
  | step {v y w : V} : Linked v → y ∈ d → y ∉ c → R v y → w ∈ c → w ∉ d → R y w → Linked w

variable {R T c d}

theorem Linked.mem {v : V} (h : Linked R T c d v) : v ∈ c ∧ v ∉ d := by
  cases h <;> exact ⟨by assumption, by assumption⟩

/-- **Linked gaps, general.**  `R` is a symmetric conflict relation, `T` a family of cliques of `R`,
finite or not, and every set without a conflict misses a member of `T`.  `c` is any assignment, `d`
any set without a conflict.  Then a member of `T` missed by `d` is also missed by `c` or contains
a 1 of `c` that is linked to a mistake of `c`. -/
theorem linked_general (hs : ∀ v w, R v w → R w v)
    (hT : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → R v w)
    (hno : ∀ e : Set V, (∀ v ∈ e, ∀ w ∈ e, v ≠ w → ¬R v w) → ∃ t ∈ T, ∀ v ∈ t, v ∉ e)
    (c : Set V) (hd : ∀ v ∈ d, ∀ w ∈ d, v ≠ w → ¬R v w) :
    ∃ t ∈ T, (∀ v ∈ t, v ∉ d) ∧ ((∀ v ∈ t, v ∉ c) ∨ ∃ v ∈ t, Linked R T c d v) := by
  let L := Linked R T c d
  let N : Set V := {y | y ∈ d ∧ y ∉ c ∧ ((∃ v, L v ∧ R v y) ∨ ∃ t ∈ T, (∀ w ∈ t, w ∉ c) ∧ y ∈ t)}
  have mixed : ∀ a y, a ∈ c → ¬L a → y ∈ N → ¬R y a := by
    rintro a y ha hL ⟨hy, hyc, h⟩ hR
    have hne : y ≠ a := by rintro rfl; exact hyc ha
    by_cases had : a ∈ d
    · exact hd y hy a had hne hR
    · rcases h with ⟨v, hv, hvy⟩ | ⟨t, ht, hm, hyt⟩
      · exact hL (Linked.step hv hy hyc hvy ha had hR)
      · exact hL (Linked.missed ht hm hyt hy ha had hR)
  obtain ⟨t, ht, hm⟩ := hno ({v | v ∈ c ∧ ¬L v} ∪ N) (by
    rintro a (⟨ha, hLa⟩ | ha) b (⟨hb, hLb⟩ | hb) hne hR
    · by_cases had : a ∈ d
      · by_cases hbd : b ∈ d
        · exact hd a had b hbd hne hR
        · exact hLb (Linked.conflict hb hbd ha hne.symm (hs _ _ hR))
      · exact hLa (Linked.conflict ha had hb hne hR)
    · exact mixed a b ha hLa hb (hs _ _ hR)
    · exact mixed b a hb hLb ha hR
    · exact hd a ha.1 b hb.1 hne hR)
  have hin : ∀ v ∈ t, v ∈ c → L v := fun v hv hvc => by
    by_contra hn; exact hm v hv (Or.inl ⟨hvc, hn⟩)
  refine ⟨t, ht, ?_, ?_⟩
  · intro y hy hyd
    by_cases hyc : y ∈ c
    · exact (hin y hy hyc).mem.2 hyd
    · refine hm y hy (Or.inr ⟨hyd, hyc, ?_⟩)
      by_cases hz : ∃ z ∈ t, z ∈ c
      · obtain ⟨z, hz, hzc⟩ := hz
        exact Or.inl ⟨z, hin z hz hzc, hT t ht z hz y hy (by rintro rfl; exact hyc hzc)⟩
      · push Not at hz
        exact Or.inr ⟨t, ht, hz, hy⟩
  · by_cases hz : ∃ z ∈ t, z ∈ c
    · obtain ⟨z, hz, hzc⟩ := hz
      exact Or.inr ⟨z, hz, hin z hz hzc⟩
    · push Not at hz
      exact Or.inl hz

/-- **With weights** in place of a direction: `f v + f w ≤ 1` for vertices in conflict.  The second
assignment is "1 iff `f > 1/2`".  (Example: `f v` = probability of `v` in any quantum state.) -/
theorem linked_weights (hs : ∀ v w, R v w → R w v)
    (hT : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → R v w)
    (hno : ∀ e : Set V, (∀ v ∈ e, ∀ w ∈ e, v ≠ w → ¬R v w) → ∃ t ∈ T, ∀ v ∈ t, v ∉ e)
    (c : Set V) (f : V → ℝ) (hf : ∀ v w, v ≠ w → R v w → f v + f w ≤ 1) :
    ∃ t ∈ T, (∀ v ∈ t, f v ≤ 1 / 2) ∧
      ((∀ v ∈ t, v ∉ c) ∨ ∃ v ∈ t, Linked R T c {v | 1 / 2 < f v} v) := by
  obtain ⟨t, ht, h1, h2⟩ := linked_general (d := {v | 1 / 2 < f v}) hs hT hno c
    fun v hv w hw hne hR => by
      have := hf v w hne hR
      simp only [Set.mem_ofPred_eq] at hv hw
      linarith
  exact ⟨t, ht, fun v hv => not_lt.1 (h1 v hv), h2⟩

/-- **Lemma H, general.**  `d` and `J` are sets without a conflict, and `J` has a member in every
set of `T` that `d` misses.  Then some member of `J` is in conflict with a member of `d`. -/
theorem lemmaH_general (hs : ∀ v w, R v w → R w v)
    (hno : ∀ e : Set V, (∀ v ∈ e, ∀ w ∈ e, v ≠ w → ¬R v w) → ∃ t ∈ T, ∀ v ∈ t, v ∉ e)
    (hd : ∀ v ∈ d, ∀ w ∈ d, v ≠ w → ¬R v w) {J : Set V}
    (hJ : ∀ v ∈ J, ∀ w ∈ J, v ≠ w → ¬R v w)
    (hhit : ∀ t ∈ T, (∀ v ∈ t, v ∉ d) → ∃ j ∈ J, j ∈ t) :
    ∃ j ∈ J, ∃ w ∈ d, j ≠ w ∧ R j w := by
  by_contra hn
  push Not at hn
  obtain ⟨t, ht, hm⟩ := hno (d ∪ J) (by
    rintro a (ha | ha) b (hb | hb) hne hR
    · exact hd a ha b hb hne hR
    · exact hn b hb a ha hne.symm (hs _ _ hR)
    · exact hn a ha b hb hne hR
    · exact hJ a ha b hb hne hR)
  obtain ⟨j, hj, hjt⟩ := hhit t ht fun v hv hvd => hm v hv (Or.inl hvd)
  exact hm j hjt (Or.inr hj)

end Linked

/-! ### 4. Any real or complex inner product space -/

section Space
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- Less than 45 degrees between the lines of `p` and `v`: `|⟨p,v⟩|² > |p|²|v|²/2`. -/
def NearK (p v : H) : Prop := ‖p‖ ^ 2 * ‖v‖ ^ 2 < 2 * ‖inner 𝕜 p v‖ ^ 2

/-- Two orthogonal vectors are not both less than 45 degrees from `p`, in any dimension. -/
theorem nearK_not_orth {p a b : H} (ha : NearK 𝕜 p a) (hb : NearK 𝕜 p b) : inner 𝕜 a b ≠ 0 := by
  intro h
  unfold NearK at ha hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hA : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hB : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hon : Orthonormal 𝕜 ![((‖a‖⁻¹ : ℝ) : 𝕜) • a, ((‖b‖⁻¹ : ℝ) : 𝕜) • b] := by
    rw [orthonormal_vecCons_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hA), inv_mul_cancel₀ hA.ne']
    · intro i
      fin_cases i
      simp [inner_smul_left, inner_smul_right, h]
    · rw [orthonormal_vecCons_iff]
      refine ⟨?_, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hB), inv_mul_cancel₀ hB.ne']
  have hsum := hon.sum_inner_products_le (x := p) (s := Finset.univ)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_left,
    norm_mul, RCLike.conj_ofReal, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hA),
    abs_of_pos (inv_pos.2 hB), mul_pow, norm_inner_symm a p, norm_inner_symm b p] at hsum
  have ea : ‖p‖ ^ 2 < 2 * ((‖a‖⁻¹) ^ 2 * ‖inner 𝕜 p a‖ ^ 2) := by
    rw [← mul_lt_mul_iff_of_pos_right (pow_pos hA 2)]
    calc _ < _ := ha
      _ = _ := by field_simp
  have eb : ‖p‖ ^ 2 < 2 * ((‖b‖⁻¹) ^ 2 * ‖inner 𝕜 p b‖ ^ 2) := by
    rw [← mul_lt_mul_iff_of_pos_right (pow_pos hB 2)]
    calc _ < _ := hb
      _ = _ := by field_simp
  linarith

variable {V : Type*} {x : V → H} {T : Set (Set V)}

/-- **Linked gaps in any real or complex inner product space.**  `T` is any family of sets of pairwise
orthogonal vectors (full or partial bases, infinite allowed) without a colouring; `c` is any
assignment.  For every `p` some member of `T` has no ray within 45 degrees of `p` and has no 1 of
`c` or a 1 of `c` linked to a mistake of `c`. -/
theorem linked_space (hT : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → inner 𝕜 (x v) (x w) = 0)
    (hno : ∀ e : Set V, (∀ v ∈ e, ∀ w ∈ e, v ≠ w → inner 𝕜 (x v) (x w) ≠ 0) →
      ∃ t ∈ T, ∀ v ∈ t, v ∉ e) (c : Set V) (p : H) :
    ∃ t ∈ T, (∀ v ∈ t, ¬NearK 𝕜 p (x v)) ∧ ((∀ v ∈ t, v ∉ c) ∨
      ∃ v ∈ t, Linked (fun v w => inner 𝕜 (x v) (x w) = 0) T c {v | NearK 𝕜 p (x v)} v) :=
  linked_general (R := fun v w => inner 𝕜 (x v) (x w) = 0)
    (fun _ _ h => inner_eq_zero_symm.1 h) hT hno c fun _ hv _ hw _ => nearK_not_orth hv hw

/-- **Lemma H for several gaps.**  `J` is a set of rays, no two orthogonal, with a ray in every base
that has `p` in its gap.  Then a ray of `J` has a neighbour less than 45 degrees from `p`.
(One gap: `J = {b}` is `lemmaH`.  A ray common to all bases with `p` in their gap: also
`J = {b}`.  Two gaps: `b`, `b'` not orthogonal, one from each base.) -/
theorem lemmaH_space (hno : ∀ e : Set V, (∀ v ∈ e, ∀ w ∈ e, v ≠ w → inner 𝕜 (x v) (x w) ≠ 0) →
      ∃ t ∈ T, ∀ v ∈ t, v ∉ e) (p : H) {J : Set V}
    (hJ : ∀ v ∈ J, ∀ w ∈ J, v ≠ w → inner 𝕜 (x v) (x w) ≠ 0)
    (hhit : ∀ t ∈ T, (∀ v ∈ t, ¬NearK 𝕜 p (x v)) → ∃ j ∈ J, j ∈ t) :
    ∃ j ∈ J, ∃ w, inner 𝕜 (x j) (x w) = 0 ∧ NearK 𝕜 p (x w) := by
  obtain ⟨j, hj, w, hw, -, h⟩ := lemmaH_general (R := fun v w => inner 𝕜 (x v) (x w) = 0)
    (d := {v | NearK 𝕜 p (x v)}) (fun _ _ h => inner_eq_zero_symm.1 h) hno
    (fun _ hv _ hw _ => nearK_not_orth hv hw) hJ hhit
  exact ⟨j, hj, w, h, hw⟩

end Space

end Exchange.General
