import ThreeLoose.Statement
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-! # Critical graphs: pieces that always extend, rays of degree 3 -/

open Classical TriangleRules

namespace ThreeLoose

variable {V : Type} {G : SimpleGraph V}

/-! ### Extension -/

/-- `d` is a colouring of the part `S` of the graph: a subset of `S`, no two members joined, a
member in every triangle inside `S`. -/
structure IsCol (G : SimpleGraph V) (S d : Set V) : Prop where
  subset : d ⊆ S
  indep : ∀ v ∈ d, ∀ w ∈ d, ¬G.Adj v w
  meets : ∀ t, G.IsNClique 3 t → (∀ v ∈ t, v ∈ S) → ∃ v ∈ t, v ∈ d

/-- `v` lies in at most one triangle. -/
def Private (G : SimpleGraph V) (v : V) : Prop :=
  ∀ t s, G.IsNClique 3 t → G.IsNClique 3 s → v ∈ t → v ∈ s → t = s

theorem Partner.symm' {v w : V} (h : Partner G v w) : Partner G w v := (extraGraph G).adj_symm h

/-- A piece that always extends: `U ∪ Y` has no joined pair, every ray of `Y` is in at most one
triangle, and every triangle through a neighbour of a ray of `U`, or through an outside neighbour of
a ray of `Y`, contains a ray of `U ∪ Y`. -/
structure Extends (G : SimpleGraph V) (U Y : Set V) : Prop where
  indep : ∀ v ∈ U ∪ Y, ∀ w ∈ U ∪ Y, ¬G.Adj v w
  priv : ∀ y ∈ Y, Private G y
  nbU : ∀ u ∈ U, ∀ z, G.Adj u z → ∀ t, G.IsNClique 3 t → z ∈ t → ∃ v ∈ t, v ∈ U ∪ Y
  nbY : ∀ y ∈ Y, ∀ z, Partner G y z → ∀ t, G.IsNClique 3 t → z ∈ t → ∃ v ∈ t, v ∈ U ∪ Y

/-- The rays of the piece: `U`, `Y`, the neighbours of `U`, the outside neighbours of `Y`. -/
def piece (G : SimpleGraph V) (U Y : Set V) : Set V :=
  {v | v ∈ U ∪ Y ∨ (∃ u ∈ U, G.Adj u v) ∨ ∃ y ∈ Y, Partner G y v}

/-- **Pieces that always extend.**  Every colouring of the rest is part of a colouring of the whole
graph in which all rays of `U` are 1. -/
theorem extend {U Y d : Set V} (h : Extends G U Y) (hd : IsCol G (piece G U Y)ᶜ d) :
    ∃ c, IsCol G Set.univ c ∧ c ∩ (piece G U Y)ᶜ = d ∧ U ⊆ c := by
  let Y' : Set V := {y | y ∈ Y ∧ ∀ t, G.IsNClique 3 t → y ∈ t → ∀ v ∈ t, v ∉ d}
  have dU : ∀ v ∈ d, ∀ u ∈ U, ¬G.Adj u v := fun v hv u hu a =>
    hd.subset hv (Or.inr (Or.inl ⟨u, hu, a⟩))
  have dY : ∀ v ∈ d, ∀ y ∈ Y', ¬G.Adj y v := by
    intro v hv y hy a
    by_cases hp : ∃ z, G.Adj y z ∧ G.Adj v z
    · obtain ⟨z, h1, h2⟩ := hp
      exact hy.2 {y, v, z} (SimpleGraph.is3Clique_iff.2 ⟨y, v, z, a, h1, h2, rfl⟩) (by simp) v
        (by simp) hv
    · exact hd.subset hv (Or.inr (Or.inr ⟨y, hy.1, a, hp⟩))
  have UY : ∀ v ∈ U ∪ Y', v ∈ U ∪ Y := fun v hv => hv.imp id (fun h => h.1)
  refine ⟨d ∪ (U ∪ Y'), ⟨fun _ _ => trivial, ?_, ?_⟩, ?_, fun u hu => Or.inr (Or.inl hu)⟩
  · rintro v (hv | hv) w (hw | hw)
    · exact hd.indep v hv w hw
    · rcases hw with hw | hw
      · exact fun a => dU v hv w hw a.symm
      · exact fun a => dY v hv w hw a.symm
    · rcases hv with hv | hv
      · exact dU w hw v hv
      · exact dY w hw v hv
    · exact h.indep v (UY v hv) w (UY w hw)
  · intro t ht _
    by_cases hm : ∃ v ∈ t, v ∈ U ∪ Y
    · obtain ⟨v, hvt, hv⟩ := hm
      by_cases hdt : ∃ w ∈ t, w ∈ d
      · obtain ⟨w, hw, hwd⟩ := hdt
        exact ⟨w, hw, Or.inl hwd⟩
      · refine ⟨v, hvt, Or.inr (hv.imp id fun hy => ⟨hy, fun s hs hvs w hw hwd => hdt ⟨w, ?_, hwd⟩⟩)⟩
        rwa [h.priv v hy t s ht hs hvt hvs]
    · obtain ⟨v, hvt, hv⟩ := hd.meets t ht (by
        rintro v hvt (hv | ⟨u, hu, a⟩ | ⟨y, hy, a⟩)
        · exact hm ⟨v, hvt, hv⟩
        · exact hm (h.nbU u hu v a t ht hvt)
        · exact hm (h.nbY y hy v a t ht hvt))
      exact ⟨v, hvt, Or.inl hv⟩
  · ext v
    constructor
    · rintro ⟨hv | hv, hp⟩
      · exact hv
      · exact absurd (Or.inl (UY v hv)) hp
    · exact fun hv => ⟨Or.inl hv, hd.subset hv⟩

variable [Fintype V]

/-- In a critical graph every set that leaves out a ray has a colouring. -/
theorem _root_.TriangleRules.Critical.col (h : Critical G) {P : Set V} {q : V} (hq : q ∈ P) :
    ∃ d, IsCol G Pᶜ d := by
  obtain ⟨c, -, hc, ht⟩ := h.needed q
  refine ⟨c ∩ Pᶜ, Set.inter_subset_right, fun v hv w hw => hc v hv.1 w hw.1, fun t htc hs => ?_⟩
  obtain ⟨v, hv, hvc⟩ := ht t (SimpleGraph.mem_cliqueFinset_iff.2 htc) (fun e => hs q e hq)
  exact ⟨v, hv, hvc, hs v hv⟩

/-- **A critical graph has no piece that always extends**, except the empty one. -/
theorem _root_.TriangleRules.Critical.no_piece (h : Critical G) {U Y : Set V} (hE : Extends G U Y) :
    U ∪ Y = ∅ := by
  by_contra hne
  obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨d, hd⟩ := h.col (P := piece G U Y) (q := q) (Or.inl hq)
  obtain ⟨c, hc, -, -⟩ := extend hE hd
  obtain ⟨t, ht, hn⟩ := h.uncol c hc.indep
  obtain ⟨v, hv, hvc⟩ := hc.meets t (SimpleGraph.mem_cliqueFinset_iff.1 ht) (fun _ _ => trivial)
  exact hn v hv hvc

/-- Rays `R`, no two in one triangle; every triangle through a mate of a ray of `R` contains a ray
of `R`.  Then some ray of `R` has an outside neighbour. -/
theorem _root_.TriangleRules.Critical.chosen (h : Critical G) {R : Set V} (hR : R.Nonempty)
    (h2 : ∀ t, G.IsNClique 3 t → ∀ v ∈ t, ∀ w ∈ t, v ∈ R → w ∈ R → v = w)
    (h1 : ∀ t s, G.IsNClique 3 t → G.IsNClique 3 s → (∃ v ∈ t, v ∈ R) → (∃ z ∈ t, z ∈ s) →
      ∃ v ∈ s, v ∈ R) : ∃ v ∈ R, ∃ y, Partner G v y := by
  by_contra hn
  push Not at hn
  have mate : ∀ v ∈ R, ∀ w, G.Adj v w → ∃ t, G.IsNClique 3 t ∧ v ∈ t ∧ w ∈ t := by
    intro v hv w a
    by_cases hp : ∃ z, G.Adj v z ∧ G.Adj w z
    · obtain ⟨z, h3, h4⟩ := hp
      exact ⟨{v, w, z}, SimpleGraph.is3Clique_iff.2 ⟨v, w, z, a, h3, h4, rfl⟩, by simp, by simp⟩
    · exact absurd ⟨a, hp⟩ (hn v hv w)
  have := h.no_piece (U := R) (Y := ∅) ⟨?_, by simp, ?_, by simp⟩
  · rw [Set.union_empty] at this
    exact hR.ne_empty this
  · rw [Set.union_empty]
    intro v hv w hw a
    obtain ⟨t, ht, hvt, hwt⟩ := mate v hv w a
    exact a.ne (h2 t ht v hvt w hwt hv hw)
  · rw [Set.union_empty]
    intro u hu z a s hs hz
    obtain ⟨t, ht, hut, hzt⟩ := mate u hu z a
    exact h1 t s ht hs ⟨u, hut, hu⟩ ⟨z, hzt, hz⟩

/-! ### Low vertices -/

theorem Loose.priv {v : V} (h : Loose G v) : Private G v := by
  intro t s ht hs hvt hvs
  obtain ⟨t0, -, hu⟩ := h
  rw [hu t ⟨SimpleGraph.mem_cliqueFinset_iff.2 ht, hvt⟩,
    hu s ⟨SimpleGraph.mem_cliqueFinset_iff.2 hs, hvs⟩]

/-- The triangle of a loose vertex, its two mates. -/
theorem Loose.base {v : V} (h : Loose G v) : ∃ t, G.IsNClique 3 t ∧ v ∈ t :=
  let ⟨t, ht, _⟩ := h
  ⟨t, SimpleGraph.mem_cliqueFinset_iff.1 ht.1, ht.2⟩

omit [Fintype V] in
/-- A joined pair is a partner or lies in a triangle. -/
theorem partner_or {v w : V} (a : G.Adj v w) :
    Partner G v w ∨ ∃ t, G.IsNClique 3 t ∧ v ∈ t ∧ w ∈ t := by
  by_cases hp : ∃ z, G.Adj v z ∧ G.Adj w z
  · obtain ⟨z, h3, h4⟩ := hp
    exact Or.inr ⟨{v, w, z}, SimpleGraph.is3Clique_iff.2 ⟨v, w, z, a, h3, h4, rfl⟩, by simp, by simp⟩
  · exact Or.inl ⟨a, hp⟩

omit [Fintype V] in
theorem partner_not {v w : V} (h : Partner G v w) {t : Finset V} (ht : G.IsNClique 3 t)
    (hv : v ∈ t) : w ∉ t := by
  intro hw
  obtain ⟨a, b, h1, h2, h3, rfl⟩ := tri_mem ht hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact G.loopless.irrefl _ h.1
  · exact h.2 ⟨b, h2, h3⟩
  · exact h.2 ⟨a, h1, h3.symm⟩

/-- The degree of a loose vertex is 2 more than its number of partners. -/
theorem Loose.degree {v : V} (h : Loose G v) : G.degree v = (extraGraph G).degree v + 2 := by
  obtain ⟨t, ht, hvt⟩ := Loose.base h
  obtain ⟨a, b, h1, h2, h3, rfl⟩ := tri_mem ht hvt
  have e : G.neighborFinset v = (extraGraph G).neighborFinset v ∪ {a, b} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hw
      rcases partner_or hw with h' | ⟨s, hs, hvs, hws⟩
      · exact Or.inl h'
      · rw [Loose.priv h s _ hs ht hvs hvt] at hws
        simp only [Finset.mem_insert, Finset.mem_singleton] at hws
        exact Or.inr (hws.resolve_left hw.ne')
    · rintro (h' | rfl | rfl)
      · exact h'.1
      · exact h1
      · exact h2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, e,
    Finset.card_union_of_disjoint, Finset.card_pair h3.ne]
  rw [Finset.disjoint_left]
  intro w hw hw'
  rw [SimpleGraph.mem_neighborFinset] at hw
  refine partner_not (G := G) hw ht hvt ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw' ⊢
  exact Or.inr hw'

theorem Low.extra {v : V} (h : Low G v) : (extraGraph G).degree v = 1 := by
  have := Loose.degree h.loose
  have := h.degree
  omega

theorem Low.partner_unique {v w w' : V} (h : Low G v) (hw : Partner G v w) (hw' : Partner G v w') :
    w = w' := by
  have h1 := Low.extra h
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
  exact Finset.card_le_one.1 h1.le w ((SimpleGraph.mem_neighborFinset ..).2 hw) w'
    ((SimpleGraph.mem_neighborFinset ..).2 hw')

/-! ### Rings -/

/-- A cycle as a function on the numbers modulo its length. -/
theorem cycle_fun {W : Type*} {H : SimpleGraph W} {u : W} {p : H.Walk u u} (hp : p.IsCycle) :
    ∃ f : ZMod p.length → W, Function.Injective f ∧ (∀ i, H.Adj (f i) (f (i + 1))) ∧
      ∀ w, w ∈ p.support ↔ ∃ i, f i = w := by
  have h3 := hp.three_le_length
  have : NeZero p.length := ⟨by omega⟩
  have wrap : ∀ k ≤ p.length, p.getVert ((k : ZMod p.length).val) = p.getVert k := by
    intro k hk
    rcases hk.lt_or_eq with h | h
    · rw [ZMod.val_natCast_of_lt h]
    · rw [h, ZMod.natCast_self, ZMod.val_zero, SimpleGraph.Walk.getVert_zero,
        SimpleGraph.Walk.getVert_length]
  refine ⟨fun i => p.getVert i.val, ?_, ?_, ?_⟩
  · intro i j e
    have hi := ZMod.val_lt i
    have hj := ZMod.val_lt j
    exact ZMod.val_injective _ (hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) e)
  · intro i
    have hi := ZMod.val_lt i
    have e := wrap (i.val + 1) hi
    push_cast at e
    rw [ZMod.natCast_zmod_val] at e
    show H.Adj (p.getVert i.val) (p.getVert (i + 1).val)
    rw [e]
    exact p.adj_getVert_succ hi
  · intro w
    rw [SimpleGraph.Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨n, rfl, hn⟩
      exact ⟨(n : ZMod p.length), wrap n hn⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, rfl, (ZMod.val_lt i).le⟩

theorem zmod_ne {n k : ℕ} (hk : 0 < k) (hkn : k < n) : (k : ZMod n) ≠ 0 := by
  intro h
  exact absurd (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff _ _).1 h)) (by omega)

/-- No ring of low vertices, in terms of a function on the numbers modulo `n`. -/
theorem no_ring_fun (h : Critical G) {n : ℕ} (hn : 3 ≤ n) {f : ZMod n → V}
    (hf : Function.Injective f) (ha : ∀ i, G.Adj (f i) (f (i + 1))) (hl : ∀ i, Low G (f i)) :
    n = 3 := by
  by_contra hne
  have two : (2 : ZMod n) ≠ 0 := by exact_mod_cast zmod_ne (n := n) (k := 2) (by omega) (by omega)
  have three : (3 : ZMod n) ≠ 0 := by
    exact_mod_cast zmod_ne (n := n) (k := 3) (by omega) (by omega)
  -- the step from `i` to `i + 1` leaves the base
  let O : ZMod n → Prop := fun i => Partner G (f i) (f (i + 1))
  have next : ∀ i, ¬O i → ∀ t, G.IsNClique 3 t → f i ∈ t → f (i + 1) ∈ t := by
    intro i hi t ht hit
    obtain ⟨s, hs, h1, h2⟩ := (partner_or (ha i)).resolve_left hi
    rwa [Loose.priv (hl i).loose t s ht hs hit h1]
  -- three steps in one base are impossible
  have stay : ∀ i t, G.IsNClique 3 t → f i ∈ t → f (i + 1) ∈ t → f (i + 1 + 1) ∈ t →
      f (i + 1 + 1 + 1) ∈ t → False := by
    intro i t ht h0 h1 h2 h3
    have hc := ht.card_eq
    have hsub : ({f i, f (i + 1), f (i + 1 + 1), f (i + 1 + 1 + 1)} : Finset V) ⊆ t := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have one : (1 : ZMod n) ≠ 0 := by
      exact_mod_cast zmod_ne (n := n) (k := 1) (by omega) (by omega)
    have h4 : ({f i, f (i + 1), f (i + 1 + 1), f (i + 1 + 1 + 1)} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun e => one (by linear_combination -(hf e))
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => one (by linear_combination -(hf e)),
          fun e => two (by linear_combination -(hf e))⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => one (by linear_combination -(hf e)),
          fun e => two (by linear_combination -(hf e)),
          fun e => three (by linear_combination -(hf e))⟩
    have := Finset.card_le_card hsub
    omega
  -- a step out of the base comes within three steps
  have out : ∀ i t, G.IsNClique 3 t → f i ∈ t → O i ∨ (f (i + 1) ∈ t ∧ O (i + 1)) ∨
      (f (i + 1 + 1) ∈ t ∧ O (i + 1 + 1)) := by
    intro i t ht h0
    by_contra hno
    push Not at hno
    obtain ⟨a0, a1, a2⟩ := hno
    have h1 := next i a0 t ht h0
    have h2 := next _ (a1 h1) t ht h1
    exact stay i t ht h0 h1 h2 (next _ (a2 h2) t ht h2)
  have key := h.no_piece (U := ∅) (Y := {v | ∃ i, O i ∧ f i = v}) ⟨?_, ?_, by simp, ?_⟩
  · obtain ⟨t, ht, h0⟩ := Loose.base (hl 0).loose
    have mem : ∀ i, O i → False := by
      intro i hi
      have : f i ∈ (∅ : Set V) ∪ {v | ∃ i, O i ∧ f i = v} := Or.inr ⟨i, hi, rfl⟩
      rw [key] at this
      exact this
    rcases out 0 t ht h0 with h | h | h
    exacts [mem _ h, mem _ h.2, mem _ h.2]
  · rw [Set.empty_union]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ a
    rcases partner_or a with hp | ⟨t, ht, hit, hjt⟩
    · -- `f j` is the outside neighbour of `f i` and the other way round
      have e1 := hf (Low.partner_unique (hl i) hp hi)
      have e2 := hf (Low.partner_unique (hl j) (Partner.symm' hp) hj)
      exact two (by linear_combination -e1 - e2)
    · -- both are left from the same base
      have back : ∀ k, O k → f k ∈ t → f (k - 1) ∈ t := by
        intro k hk hkt
        have a' := ha (k - 1)
        rw [sub_add_cancel] at a'
        rcases partner_or a'.symm with hp | ⟨s, hs, h1, h2⟩
        · have := hf (Low.partner_unique (hl k) hp hk)
          exact absurd (by linear_combination -this) two
        · rwa [Loose.priv (hl k).loose t s ht hs hkt h1]
      have b1 := back i hi hit
      have b2 := back j hj hjt
      have hij : i ≠ j := fun e => a.ne (by rw [e])
      have n1 : i - 1 ≠ j := by
        intro e
        have : O (i - 1) := by rw [e]; exact hj
        refine partner_not this ht b1 ?_
        rwa [sub_add_cancel]
      have n2 : j - 1 ≠ i := by
        intro e
        have : O (j - 1) := by rw [e]; exact hi
        refine partner_not this ht b2 ?_
        rwa [sub_add_cancel]
      have one : (1 : ZMod n) ≠ 0 := by
        exact_mod_cast zmod_ne (n := n) (k := 1) (by omega) (by omega)
      have hsub : ({f i, f j, f (i - 1), f (j - 1)} : Finset V) ⊆ t := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have h4 : ({f i, f j, f (i - 1), f (j - 1)} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
        · exact fun e => hij (by linear_combination hf e)
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => n1 (hf e).symm, fun e => one (by linear_combination hf e)⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hij (hf e), fun e => one (by linear_combination hf e),
            fun e => n2 (hf e).symm⟩
      have := Finset.card_le_card hsub
      have := ht.card_eq
      omega
  · rintro _ ⟨i, -, rfl⟩
    exact Loose.priv (hl i).loose
  · rintro _ ⟨i, hi, rfl⟩ z hz t ht hzt
    rw [Low.partner_unique (hl i) hz hi] at hzt
    rw [Set.empty_union]
    rcases out _ t ht hzt with h | h | h
    exacts [⟨_, hzt, _, h, rfl⟩, ⟨_, h.1, _, h.2, rfl⟩, ⟨_, h.1, _, h.2, rfl⟩]

/-! ### The count -/

/-- The bases with a low vertex. -/
abbrev LowBase (G : SimpleGraph V) : Type := {t : Finset V // G.IsNClique 3 t ∧ ∃ v ∈ t, Low G v}

/-- Bases with low vertices, joined if an extra pair of low vertices joins them. -/
def lowGraph (G : SimpleGraph V) : SimpleGraph (LowBase G) where
  Adj t s := ∃ v ∈ t.1, ∃ w ∈ s.1, Low G v ∧ Low G w ∧ Partner G v w
  symm := ⟨fun _ _ ⟨v, hv, w, hw, a, b, p⟩ => ⟨w, hw, v, hv, b, a, Partner.symm' p⟩⟩
  loopless := ⟨fun t ⟨_, hv, _, hw, _, _, p⟩ => partner_not p t.2.1 hv hw⟩

theorem lowGraph_acyclic (h : Critical G) : (lowGraph G).IsAcyclic := by
  intro u p hp
  obtain ⟨B, hB, ha, -⟩ := cycle_fun hp
  have hn := hp.three_le_length
  have two : (2 : ZMod p.length) ≠ 0 := by
    exact_mod_cast zmod_ne (n := p.length) (k := 2) (by omega) (by omega)
  choose y hy z hz ly lz hp' using ha
  have uni : ∀ {v i j}, Low G v → v ∈ (B i).1 → v ∈ (B j).1 → i = j := fun hv h1 h2 =>
    hB (Subtype.ext (Loose.priv hv.loose _ _ (B _).2.1 (B _).2.1 h1 h2))
  have key := h.no_piece (U := ∅) (Y := Set.range y) ⟨?_, ?_, by simp, ?_⟩
  · have : y 0 ∈ (∅ : Set V) ∪ Set.range y := Or.inr ⟨0, rfl⟩
    rw [key] at this
    exact this
  · rw [Set.empty_union]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ a
    rcases partner_or a with hq | ⟨t, ht, hit, hjt⟩
    · have e1 := Low.partner_unique (ly i) hq (hp' i)
      have e2 := Low.partner_unique (ly j) (Partner.symm' hq) (hp' j)
      have f1 : j = i + 1 := uni (ly j) (hy j) (by rw [e1]; exact hz i)
      have f2 : i = j + 1 := uni (ly i) (hy i) (by rw [e2]; exact hz j)
      exact two (by linear_combination -f1 - f2)
    · have e1 := Loose.priv (ly i).loose _ _ ht (B i).2.1 hit (hy i)
      rw [e1] at hjt
      have := uni (ly j) (hy j) hjt
      subst this
      exact G.loopless.irrefl _ a
  · rintro _ ⟨i, rfl⟩
    exact Loose.priv (ly i).loose
  · rintro _ ⟨i, rfl⟩ w hw t ht hwt
    rw [Low.partner_unique (ly i) hw (hp' i)] at hwt
    rw [Loose.priv (lz i).loose _ _ ht (B (i + 1)).2.1 hwt (hz i), Set.empty_union]
    exact ⟨_, hy (i + 1), _, rfl⟩

/-- An acyclic graph has fewer edges than vertices. -/
theorem acyclic_card {W : Type*} [Fintype W] [Nonempty W] {H : SimpleGraph W} (hH : H.IsAcyclic) :
    H.edgeFinset.card + 1 ≤ Fintype.card W := by
  obtain ⟨T, hT, -, ht⟩ := (SimpleGraph.connected_top (V := W)).exists_isTree_le_of_le_of_isAcyclic
    le_top hH
  rw [← ht.card_edgeFinset]
  exact Nat.succ_le_succ (Finset.card_le_card (SimpleGraph.edgeFinset_mono hT))

/-- The extra pairs of which both ends are low. -/
def lowPairs (G : SimpleGraph V) : SimpleGraph V where
  Adj v w := Low G v ∧ Low G w ∧ Partner G v w
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, Partner.symm' h.2.2⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.2.2.1⟩

theorem lowPairs_card (h : Critical G) :
    (lowPairs G).edgeFinset.card ≤ (lowGraph G).edgeFinset.card := by
  -- the base of a low vertex
  have hb : ∀ v, ∃ t : Finset V, Low G v → G.IsNClique 3 t ∧ v ∈ t := by
    intro v
    by_cases hv : Low G v
    · obtain ⟨t, ht⟩ := Loose.base hv.loose; exact ⟨t, fun _ => ht⟩
    · exact ⟨∅, fun e => absurd e hv⟩
  choose b hb using hb
  -- two extra pairs between the same bases are equal
  have uni : ∀ {v w v' w'}, Low G v → Low G w → Low G v' → Low G w' → Partner G v w →
      Partner G v' w' → b v = b v' → b w = b w' → v = v' ∧ w = w' := by
    intro v w v' w' lv lw lv' lw' p p' e1 e2
    by_cases hv : v = v'
    · subst hv; exact ⟨rfl, Low.partner_unique lv p p'⟩
    exfalso
    have hw : w ≠ w' := by
      rintro rfl
      exact hv (Low.partner_unique lw (Partner.symm' p) (Partner.symm' p'))
    have key := h.no_piece (U := ∅) (Y := {v, w'}) ⟨?_, ?_, by simp, ?_⟩
    · have : v ∈ (∅ : Set V) ∪ {v, w'} := by simp
      rw [key] at this
      exact this
    · have hvw : ¬G.Adj v w' := by
        intro a
        rcases partner_or a with hq | ⟨t, ht, h1, h2⟩
        · exact hw (Low.partner_unique lv p hq)
        · have f1 := Loose.priv lv.loose _ _ ht (hb v lv).1 h1 (hb v lv).2
          have f2 := Loose.priv lw'.loose _ _ ht (hb w' lw').1 h2 (hb w' lw').2
          refine partner_not p (hb v lv).1 (hb v lv).2 ?_
          rw [← f1, f2, ← e2]; exact (hb w lw).2
      rw [Set.empty_union]
      rintro a (rfl | rfl) c (rfl | rfl)
      · exact G.loopless.irrefl _
      · exact hvw
      · exact fun h => hvw h.symm
      · exact G.loopless.irrefl _
    · rintro a (rfl | rfl)
      exacts [Loose.priv lv.loose, Loose.priv lw'.loose]
    · rw [Set.empty_union]
      rintro a (rfl | rfl) z hz t ht hzt
      · rw [Low.partner_unique lv hz p] at hzt
        refine ⟨w', ?_, by simp⟩
        rw [Loose.priv lw.loose _ _ ht (hb w lw).1 hzt (hb w lw).2, e2]
        exact (hb w' lw').2
      · rw [Low.partner_unique lw' hz (Partner.symm' p')] at hzt
        refine ⟨v, ?_, by simp⟩
        rw [Loose.priv lv'.loose _ _ ht (hb v' lv').1 hzt (hb v' lv').2, ← e1]
        exact (hb v lv).2
  let g : V → Option (LowBase G) := fun v =>
    if hv : Low G v then some ⟨b v, (hb v hv).1, v, (hb v hv).2, hv⟩ else none
  have hg : ∀ v (hv : Low G v), g v = some ⟨b v, (hb v hv).1, v, (hb v hv).2, hv⟩ := fun v hv => by
    simp [g, hv]
  rw [← Finset.card_image_of_injective (lowGraph G).edgeFinset
    (Sym2.map.injective (Option.some_injective _))]
  refine Finset.card_le_card_of_injOn (Sym2.map g) ?_ ?_
  · intro e he
    induction e with
    | _ v w =>
      simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      obtain ⟨lv, lw, p⟩ := he
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, SimpleGraph.mem_edgeFinset]
      exact ⟨s(⟨b v, (hb v lv).1, v, (hb v lv).2, lv⟩, ⟨b w, (hb w lw).1, w, (hb w lw).2, lw⟩),
        ⟨v, (hb v lv).2, w, (hb w lw).2, lv, lw, p⟩, by simp [hg v lv, hg w lw]⟩
  · intro e he e' he' hee
    induction e with
    | _ v w =>
      induction e' with
      | _ v' w' =>
        simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he he'
        obtain ⟨lv, lw, p⟩ := he
        obtain ⟨lv', lw', p'⟩ := he'
        simp only [Sym2.map_mk, hg v lv, hg w lw, hg v' lv', hg w' lw', Sym2.eq_iff,
          Option.some.injEq, Subtype.mk.injEq] at hee
        rcases hee with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · obtain ⟨rfl, rfl⟩ := uni lv lw lv' lw' p p' e1 e2; rfl
        · obtain ⟨rfl, rfl⟩ := uni lv lw lw' lv' p (Partner.symm' p') e1 e2; exact Sym2.eq_swap

/-- The number of low vertices. -/
noncomputable def numLow (G : SimpleGraph V) : ℕ := (Finset.univ.filter fun v => Low G v).card

/-- Every low vertex uses one extra pair, and a pair serves two only if both ends are low. -/
theorem low_le (G : SimpleGraph V) : numLow G ≤ numExtra G + (lowPairs G).edgeFinset.card := by
  set L : Finset V := Finset.univ.filter fun v => Low G v with hL
  have h1 : ∑ v ∈ L, ((extraGraph G).edgeFinset.filter fun e => v ∈ e).card = L.card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Low.extra (Finset.mem_filter.1 hv).2, ← SimpleGraph.card_incidenceFinset_eq_degree]
    congr 1
    ext e
    simp [SimpleGraph.incidenceSet, SimpleGraph.mem_incidenceFinset]
  have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := L)
    (t := (extraGraph G).edgeFinset) (fun v e => v ∈ e)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h2
  have h3 : ∀ e ∈ (extraGraph G).edgeFinset, (L.filter fun v => v ∈ e).card ≤
      1 + if e ∈ (lowPairs G).edgeFinset then 1 else 0 := by
    intro e he
    induction e with
    | _ v w =>
      have hsub : (L.filter fun a => a ∈ s(v, w)) ⊆ {v, w} := by
        intro a ha
        simpa using (Finset.mem_filter.1 ha).2
      split_ifs with hh
      · exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [add_zero, Finset.card_le_one]
        intro a ha c hc
        by_contra hac
        have ha' := hsub ha
        have hc' := hsub hc
        have la : Low G a := (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2
        have lc : Low G c := (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).2
        have p : Partner G v w := by
          rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        apply hh
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hc'
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl
        · exact absurd rfl hac
        · exact ⟨la, lc, p⟩
        · exact ⟨lc, la, p⟩
        · exact absurd rfl hac
  have h4 := Finset.sum_le_sum h3
  rw [← h2, h1, Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, ← Finset.card_filter] at h4
  refine h4.trans (Nat.add_le_add_left (Finset.card_le_card ?_) _)
  exact fun e he => (Finset.mem_filter.1 he).2

/-- **At most (extra pairs) + (bases) − 1 low vertices.** -/
theorem low_count (h : Critical G) : numLow G + 1 ≤ numExtra G + (G.cliqueFinset 3).card := by
  have hT : 1 ≤ (G.cliqueFinset 3).card := by
    obtain ⟨t, ht, -⟩ := h.uncol ∅ (by simp)
    exact Finset.card_pos.2 ⟨t, ht⟩
  have h1 := low_le G
  by_cases hne : Nonempty (LowBase G)
  · have h2 := lowPairs_card h
    have h3 := acyclic_card (lowGraph_acyclic h)
    have h4 : Fintype.card (LowBase G) ≤ (G.cliqueFinset 3).card := by
      rw [Fintype.card_subtype]
      refine Finset.card_le_card fun t ht => ?_
      exact SimpleGraph.mem_cliqueFinset_iff.2 (Finset.mem_filter.1 ht).2.1
    omega
  · have : numLow G = 0 := by
      rw [numLow, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hv
      obtain ⟨t, ht, hvt⟩ := Loose.base hv.loose
      exact hne ⟨t, ht, v, hvt, hv⟩
    omega

/-- **The count of extra pairs**: `3 E ≥ 4 n − 7 T + 1`. -/
theorem extra_count (h : Critical G) :
    4 * Fintype.card V + 1 ≤ 3 * numExtra G + 7 * (G.cliqueFinset 3).card := by
  have h1 := low_count h
  set S : Finset V := Finset.univ.filter fun v => Loose G v with hS
  -- vertices in one base: `s ≥ 2 n - 3 T`
  have hs : 2 * Fintype.card V ≤ 3 * (G.cliqueFinset 3).card + S.card := by
    have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (Finset.univ : Finset V))
      (t := G.cliqueFinset 3) (fun v t => v ∈ t)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h2
    have h3 : ∑ t ∈ G.cliqueFinset 3, (Finset.univ.filter fun v => v ∈ t).card =
        3 * (G.cliqueFinset 3).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [show (Finset.univ.filter fun v => v ∈ t) = t by ext; simp]
      exact (SimpleGraph.mem_cliqueFinset_iff.1 ht).card_eq
    have h4 : ∀ v ∈ (Finset.univ : Finset V), 2 ≤ ((G.cliqueFinset 3).filter fun t => v ∈ t).card +
        if Loose G v then 1 else 0 := by
      intro v _
      obtain ⟨a, b, qa, qb, ab⟩ := h.in_triangle v
      have hm : ({v, a, b} : Finset V) ∈ (G.cliqueFinset 3).filter fun t => v ∈ t :=
        Finset.mem_filter.2 ⟨tri_of_adj qa qb ab, by simp⟩
      have hpos := Finset.card_pos.2 ⟨_, hm⟩
      split_ifs with hl
      · omega
      · by_contra hlt
        refine hl ⟨{v, a, b}, Finset.mem_filter.1 hm, fun t ht => ?_⟩
        have h7 : ((G.cliqueFinset 3).filter fun t => v ∈ t).card ≤ 1 := by omega
        exact Finset.card_le_one.1 h7 t (Finset.mem_filter.2 ht) _ hm
    have h5 := Finset.sum_le_sum h4
    rw [Finset.sum_add_distrib, h2, h3, ← Finset.card_filter, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, ← hS] at h5
    omega
  -- `2 E ≥ 2 s - l`
  have he : 2 * S.card ≤ 2 * numExtra G + numLow G := by
    have h2 := (extraGraph G).sum_degrees_eq_twice_card_edges
    have h3 : ∑ v ∈ S, (extraGraph G).degree v ≤ ∑ v, (extraGraph G).degree v :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h4 : ∀ v ∈ S, 2 ≤ (extraGraph G).degree v + if Low G v then 1 else 0 := by
      intro v hv
      have hv : Loose G v := (Finset.mem_filter.1 hv).2
      have h5 := Loose.degree hv
      have h6 := h.three_le_degree v
      split_ifs with hl
      · omega
      · have : G.degree v ≠ 3 := fun e => hl ⟨hv, e⟩
        omega
    have h5 := Finset.sum_le_sum h4
    rw [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, smul_eq_mul] at h5
    have h6 : (S.filter fun v => Low G v).card ≤ numLow G :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    unfold numExtra
    omega
  omega

end ThreeLoose
