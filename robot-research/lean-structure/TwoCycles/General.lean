import TwoCycles.Main

/-!
# General forms: contexts with `q` elements, `q - 1` cycles

`K` is a finite field with `q` elements (`q` a prime power).  A context (a base of a space of dimension `q`, say) is a family of `q` points, one for every
label in `K`; the labels are arbitrary.  A colouring takes exactly one label in every context and never both ends of an extra pair.
-/

open Set

namespace TwoCycles

section contexts
variable {V B P K : Type*} [Field K]

/-- `c` takes exactly one place of every context `ray b` and not both ends of any extra pair `(x e, y e)`. -/
def IsChoice (ray : B → K → V) (x y : P → V) (c : Set V) : Prop := (∀ b, ∃! i, ray b i ∈ c) ∧ ∀ e, ¬(x e ∈ c ∧ y e ∈ c)

/-- The equations of the contexts: from label `i` to label `j` the gain is `j - i`. -/
def contextEqs (ray : B → K → V) : Set (V × V × K) := {r | ∃ b i j, r = (ray b i, ray b j, j - i)}

/-- **Contexts of `q` elements: `q - 1` disjoint sets of extra pairs.**  No choice exists; the labels of the contexts are arbitrary, every extra pair has any
gain `g e ≠ 0`.  Delete any set `Z` of extra pairs: for every `m < q` with `|Z| + m ≤ q` there remain `m` disjoint sets of extra pairs, each unbalanced
together with the contexts. -/
theorem packs_contexts [Finite V] [Fintype P] [Fintype K] (ray : B → K → V) (x y : P → V) (g : P → K) (hg : ∀ e, g e ≠ 0)
    (hn : ¬∃ c, IsChoice ray x y c) (Z : Finset P) {m : ℕ} (hm : m < Fintype.card K) (hZ : Z.card + m ≤ Fintype.card K) :
    Packs (contextEqs ray) x y g {e | e ∉ Z} m := by
  classical
  by_contra hc
  by_cases hD : Balanced (contextEqs ray)
  · obtain ⟨h, h1, h2, h3⟩ := choice (s := x) (t := y) (g := g) (a := fun _ => 0) (b := fun _ => 0) (X := Z)
      (p := fun e => x e.1) (r := fun e => y e.1) (a' := fun _ => 0) (b' := fun _ => 0) (fun e => by simpa using (hg e).symm) (m := m) hm
      (by rwa [Fintype.card_coe]) (Finset.univ.filter fun e => e ∉ Z) _ hD (by simpa using hc)
    refine hn ⟨{v | h v = 0}, fun b => ⟨-h (ray b 0), ?_, fun i hi => ?_⟩, fun e => ?_⟩
    · have := h1 _ _ _ ⟨b, 0, -h (ray b 0), rfl⟩
      show h _ = 0
      linear_combination this
    · have := h1 _ _ _ ⟨b, 0, i, rfl⟩
      have hi : h (ray b i) = 0 := hi
      linear_combination hi - this
    · by_cases he : e ∈ Z
      · exact h3 ⟨e, he⟩
      · exact h2 e (by simpa using he)
  · exact hc ⟨fun _ => ∅, fun _ => empty_subset _, fun _ _ _ => disjoint_empty _, fun _ hb => hD (hb.imp fun h hh => hh.mono subset_union_left)⟩

/-- The multigraph of the contexts (every place joined to the place with label 0) and the extra pairs: starting points, end points, gains. -/
def allS (ray : B → K → V) (x : P → V) : (B × K) ⊕ P → V := Sum.elim (fun b => ray b.1 0) x
/-- End points. -/
def allT (ray : B → K → V) (y : P → V) : (B × K) ⊕ P → V := Sum.elim (fun b => ray b.1 b.2) y
/-- Gains. -/
def allG (g : P → K) : (B × K) ⊕ P → K := Sum.elim (fun b => b.2) g

/-- **`q - 1` unbalanced simple cycles, no two with a common extra pair**, when contexts with `q` elements and extra pairs admit no choice. -/
theorem cycles_contexts [Finite V] [Fintype P] [Fintype K] (ray : B → K → V) (x y : P → V) (g : P → K) (hg : ∀ e, g e ≠ 0)
    (hn : ¬∃ c, IsChoice ray x y c) : ∃ l : Fin (Fintype.card K - 1) → List (V × ((B × K) ⊕ P)),
      (∀ i, IsUnbalancedCycle (allS ray x) (allT ray y) (allG g) (l i)) ∧
      ∀ i j, i ≠ j → ∀ e : P, .inr e ∈ (l i).map Prod.snd → .inr e ∉ (l j).map Prod.snd := by
  have hq := Fintype.card_pos (α := K)
  obtain ⟨S, -, h2, h3⟩ := packs_contexts ray x y g hg hn ∅ (m := Fintype.card K - 1) (by omega) (by simp)
  have h4 : ∀ i, ¬Balanced (eqs (allS ray x) (allT ray y) (allG g) (range Sum.inl ∪ Sum.inr '' S i)) := by
    rintro i ⟨h, hh⟩
    rw [sat_eqs] at hh
    refine h3 i ⟨h, sat_union.2 ⟨?_, sat_eqs.2 fun e he => hh (.inr e) (Or.inr ⟨e, he, rfl⟩)⟩⟩
    rintro u v c ⟨b, i, j, h5⟩
    simp only [Prod.mk.injEq] at h5
    obtain ⟨rfl, rfl, rfl⟩ := h5
    have e1 : h (ray b i) - h (ray b 0) = i := hh (.inl (b, i)) (Or.inl ⟨_, rfl⟩)
    have e2 : h (ray b j) - h (ray b 0) = j := hh (.inl (b, j)) (Or.inl ⟨_, rfl⟩)
    linear_combination e2 - e1
  choose l hl hS using fun i => not_balanced_iff.1 (h4 i)
  have h5 : ∀ i, ∀ e : P, .inr e ∈ (l i).map Prod.snd → e ∈ S i := fun i e he => by
    rcases hS i _ he with ⟨_, h⟩ | ⟨_, h, h'⟩
    · simp at h
    · rwa [← Sum.inr_injective h']
  exact ⟨l, hl, fun i j hij e he he' => Set.disjoint_left.1 (h2 hij) (h5 i e he) (h5 j e he')⟩

end contexts

/-! ### More forbidden pairs, fewer cycles -/

/-- **The lemma for `q` values and `q - m` more prohibitions.**  A finite multigraph with gains in a field with `q` elements that has no `m` edge-disjoint
unbalanced cycles, `m < q`; every edge forbids one pair that violates its equation.  Then all values can be chosen, even with `q - m` more forbidden pairs. -/
theorem q_choice {V E K : Type*} [Field K] [Fintype K] [Finite V] [Finite E] (s t : E → V) (g a b : E → K) (hab : ∀ e, b e - a e ≠ g e) {m : ℕ}
    (hm : m < Fintype.card K)
    (h2 : ¬∃ l : Fin m → List (V × E), (∀ i, IsUnbalancedCycle s t g (l i)) ∧ ∀ i j, i ≠ j → ∀ e ∈ (l i).map Prod.snd, e ∉ (l j).map Prod.snd)
    (p r : Fin (Fintype.card K - m) → V) (a' b' : Fin (Fintype.card K - m) → K) :
    ∃ h : V → K, (∀ e, ¬(h (s e) = a e ∧ h (t e) = b e)) ∧ ∀ i, ¬(h (p i) = a' i ∧ h (r i) = b' i) := by
  have := Fintype.ofFinite E
  obtain ⟨h, -, h3, h4⟩ := choice hab (p := p) (r := r) (a' := a') (b' := b') hm (by rw [Fintype.card_fin]; omega) Finset.univ ∅
    ⟨0, fun _ _ _ h => h.elim⟩ (by
      rintro ⟨S, -, h3, h4⟩
      simp only [Set.empty_union] at h4
      choose l hl hS using fun i => not_balanced_iff.1 (h4 i)
      exact h2 ⟨l, hl, fun i j hij e he he' => Set.disjoint_left.1 (h3 hij) (hS i e he) (hS j e he')⟩)
  exact ⟨h, fun e => h3 e (Finset.mem_univ _), h4⟩

/-- **At least three extra pairs** if the bases alone are balanced. -/
theorem three_extra {V : Type} {G : SimpleGraph V} [Finite V] (O : Orientation G) (hG : ¬FrameRings.Colourable G)
    (hb : ∀ (a : V) (c : (baseGraph G).Walk a a), c.IsCycle → gain O.arrow c = 0) : 3 ≤ Nat.card (ExtraEdge G) := by
  classical
  have := Fintype.ofFinite (ExtraEdge G)
  by_contra hc
  rw [Nat.card_eq_fintype_card] at hc
  obtain ⟨S, h1, -, h3⟩ := packs_extra O hG Finset.univ (m := 1) (by norm_num) (by rw [Finset.card_univ]; omega)
  have h0 : S 0 = ∅ := Set.eq_empty_of_forall_notMem fun e he => by simpa using h1 0 he
  refine h3 0 ((balanced_base hb).imp fun h hh => sat_union.2 ⟨hh, sat_eqs.2 fun e he => ?_⟩)
  rw [h0] at he; exact he.elim

end TwoCycles
