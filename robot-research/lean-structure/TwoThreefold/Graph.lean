import TwoThreefold.Statement

/-!
# The numbers `k(x)` (math-model 056n, section 4), for any graph without a ring of four

* `touched_card`: the number of bases that contain a neighbour of `x` is `k(x) + r(x)`;
* `touched_pair`: for an extra pair `x`, `y` the number of bases that contain a neighbour of `x` or of `y` is `k(x) + k(y)`.
-/

open Classical
open SixResidual (times)

namespace TwoThreefold

variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma mem_bases {t : Finset V} : t ∈ bases G ↔ (∀ v ∈ t, ∀ w ∈ t, v ≠ w → G.Adj v w) ∧ t.card = 3 := by
  rw [bases, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  exact and_congr_left' ⟨fun h v hv w hw hvw => h hv hw hvw, fun h v hv w hw hvw => h v hv w hw hvw⟩

lemma triangle {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj a c) (h3 : G.Adj b c) : ({a, b, c} : Finset V) ∈ bases G :=
  SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_iff.2 ⟨a, b, c, h1, h2, h3, rfl⟩)

lemma mem_free {a : V} {t : Finset V} : t ∈ free G a ↔ t ∈ bases G ∧ ∀ v ∈ t, ¬G.Adj a v := by simp [free]

/-- A base has a third ray. -/
lemma third {t : Finset V} (ht : t ∈ bases G) (a b : V) : ∃ c ∈ t, c ≠ a ∧ c ≠ b := by
  obtain ⟨c, hc, h⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := t)
    (by rw [(mem_bases.1 ht).2]; exact lt_of_le_of_lt Finset.card_le_two (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  exact ⟨c, hc, h⟩

/-- No ring of four. -/
def NoSquare (G : SimpleGraph V) : Prop := ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬G.Adj d a

section
variable (sq : NoSquare G)
include sq

/-- A ray joined to two rays of a base belongs to it. -/
lemma close {t : Finset V} (ht : t ∈ bases G) {x y z : V} (hy : y ∈ t) (hz : z ∈ t) (hyz : y ≠ z) (h1 : G.Adj x y) (h2 : G.Adj x z) :
    x ∈ t := by
  obtain ⟨w, hw, h3, h4⟩ := third ht y z
  by_cases e : x = w
  · rwa [e]
  · exact absurd ((mem_bases.1 ht).1 w hw y hy h3).symm
      (fun h => sq x y w z e hyz h1 h ((mem_bases.1 ht).1 w hw z hz h4) h2.symm)

/-- Two bases with two common rays are equal. -/
lemma base_eq {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) {a b : V} (hab : a ≠ b) (as : a ∈ s) (bs : b ∈ s)
    (at' : a ∈ t) (bt : b ∈ t) : s = t := by
  refine Finset.eq_of_subset_of_card_le (fun d hd => ?_) (by rw [(mem_bases.1 ht).2, (mem_bases.1 hs).2])
  by_cases h1 : d = a
  · rwa [h1]
  by_cases h2 : d = b
  · rwa [h2]
  exact close sq ht at' bt hab ((mem_bases.1 hs).1 d hd a as h1) ((mem_bases.1 hs).1 d hd b bs h2)

/-- What `y` adds is the number of bases through `y` that miss `x`. -/
lemma cost_eq {x y : V} (h : G.Adj x y) : cost G x y = {t ∈ bases G | y ∈ t ∧ x ∉ t}.card := by
  have split : mul G y = {t ∈ bases G | y ∈ t ∧ x ∉ t}.card + {t ∈ bases G | y ∈ t ∧ x ∈ t}.card := by
    unfold mul times
    rw [← Finset.card_filter_add_card_filter_not (s := (bases G).filter fun t => y ∈ t) (fun t => x ∉ t), Finset.filter_filter,
      Finset.filter_filter]
    simp only [not_not]
  unfold cost
  split_ifs with ht
  · obtain ⟨t, ht, hx, hy⟩ := ht
    have : {t ∈ bases G | y ∈ t ∧ x ∈ t} = {t} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2, h3⟩ => base_eq sq h1 ht h.ne h3 h2 hx hy, by rintro rfl; exact ⟨ht, hy, hx⟩⟩
    rw [split, this]; simp
  · have : {t ∈ bases G | y ∈ t ∧ x ∈ t} = ∅ := Finset.filter_eq_empty_iff.2 fun t h1 h2 => ht ⟨t, h1, h2.2, h2.1⟩
    rw [split, this]; simp

/-- The bases that contain a neighbour of `x`. -/
noncomputable def touched (G : SimpleGraph V) (x : V) : Finset (Finset V) := {t ∈ bases G | ∃ y ∈ t, G.Adj x y}

omit sq in
lemma mem_touched {x : V} {t : Finset V} : t ∈ touched G x ↔ t ∈ bases G ∧ ∃ y ∈ t, G.Adj x y := by simp [touched]

omit sq in
/-- A base through `x` contains a neighbour of `x`. -/
lemma touched_of_mem {x : V} {t : Finset V} (ht : t ∈ bases G) (hx : x ∈ t) : t ∈ touched G x := by
  obtain ⟨y, hy, h, -⟩ := third ht x x
  exact mem_touched.2 ⟨ht, y, hy, (mem_bases.1 ht).1 x hx y hy h.symm⟩

lemma load_eq (x : V) : load G x = {t ∈ touched G x | x ∉ t}.card := by
  have : {t ∈ touched G x | x ∉ t} = (Finset.univ.filter fun y => G.Adj x y).biUnion fun y => {t ∈ bases G | y ∈ t ∧ x ∉ t} := by
    ext t
    simp only [Finset.mem_filter, mem_touched, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨h1, y, h2, h3⟩, h4⟩ => ⟨y, h3, h1, h2, h4⟩, fun ⟨y, h3, h1, h2, h4⟩ => ⟨⟨h1, y, h2, h3⟩, h4⟩⟩
  rw [this, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun y hy => cost_eq sq (Finset.mem_filter.1 hy).2
  · intro y hy z hz hyz
    rw [Function.onFun, Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨ht, h1, h3⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, h2, -⟩ := Finset.mem_filter.1 h2
    exact h3 (close sq ht h1 h2 hyz (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2 (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2)

/-- **The number of bases that contain a neighbour of `x` is `k(x) + r(x)`.** -/
theorem touched_card (x : V) : (touched G x).card = load G x + mul G x := by
  rw [load_eq sq, ← Finset.card_filter_add_card_filter_not (s := touched G x) (fun t => x ∉ t)]
  congr 1
  unfold mul times
  congr 1; ext t
  simp only [Finset.mem_filter, not_not]
  exact ⟨fun h => ⟨(mem_touched.1 h.1).1, h.2⟩, fun h => ⟨touched_of_mem h.1 h.2, h.2⟩⟩

/-- **For an extra pair the number of bases that contain a neighbour of `x` or of `y` is `k(x) + k(y)`.** -/
theorem touched_pair {x y : V} (h : G.Adj x y) (hn : ¬Together G x y) : (touched G x ∪ touched G y).card = load G x + load G y := by
  have inter : (touched G x ∩ touched G y).card = mul G x + mul G y := by
    unfold mul times
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t
      simp only [Finset.mem_inter, mem_touched, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨⟨ht, u, hu, xu⟩, -, v, hv, yv⟩
        by_contra hc
        have hx : x ∉ t := fun h => hc (Or.inl ⟨ht, h⟩)
        have hy : y ∉ t := fun h => hc (Or.inr ⟨ht, h⟩)
        by_cases huv : u = v
        · subst huv; exact hn ⟨_, triangle h xu yv, by simp, by simp⟩
        · exact sq x u v y (fun e => hx (e ▸ hv)) (fun e => hy (e ▸ hu)) xu ((mem_bases.1 ht).1 u hu v hv huv) yv.symm h.symm
      · rintro (⟨ht, hx⟩ | ⟨ht, hy⟩)
        · exact ⟨mem_touched.1 (touched_of_mem ht hx), ht, x, hx, h.symm⟩
        · exact ⟨⟨ht, y, hy, h⟩, mem_touched.1 (touched_of_mem ht hy)⟩
    · rw [Finset.disjoint_left]
      intro t h1 h2
      exact hn ⟨t, (Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2⟩
  have := Finset.card_union_add_card_inter (touched G x) (touched G y)
  rw [inter, touched_card sq, touched_card sq] at this
  omega

end

/-- Untouched and touched bases. -/
lemma free_add_touched (x : V) : (free G x).card + (touched G x).card = (bases G).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := bases G) (fun t => ∀ v ∈ t, ¬G.Adj x v)]
  congr 2
  ext t; simp only [mem_touched, Finset.mem_filter, not_forall, not_not, exists_prop]

end TwoThreefold
