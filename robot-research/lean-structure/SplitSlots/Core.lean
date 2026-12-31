import SplitSlots.Statement
import SplitSlots.Kernel
import Mathlib.Combinatorics.Compactness

/-!
# Contexts of any size: from independent picks to one set without joined vertices

`resolve` is the general form of 056al, section 1.  It has no geometry and no bases: the contexts `E i` are arbitrary sets, and a pick may be
joined to another one as soon as one of the two lies in the context of the other.
-/

namespace SplitSlots

variable {ι V : Type*} {G : SimpleGraph V} {E : ι → Set V}

/-- Finitely many contexts. -/
theorem resolve_finite [Finite ι] (f : ι → V) (hf : ∀ i, f i ∈ E i)
    (hm : ∀ i j, G.Adj (f i) (f j) → f i ∈ E j ∨ f j ∈ E i)
    (odd : ∀ k : ℕ, 1 < k → Odd k → ∀ c r, Ring E k c r → ¬∀ i, G.Adj (r i) (r (i + 1))) :
    ∃ S ⊆ Set.range f, Free G S ∧ ∀ i, ∃ a ∈ E i, a ∈ S := by
  classical
  -- equal contexts get the same pick
  let rep : ι → ι := fun i => (⟨i, rfl⟩ : ∃ j, E j = E i).choose
  have hr : ∀ i, E (rep i) = E i := fun i => (⟨i, rfl⟩ : ∃ j, E j = E i).choose_spec
  have rr : ∀ i j, E i = E j → rep i = rep j := fun i j h => by simp only [rep, h]
  let g : ι → V := fun i => f (rep i)
  have hg : ∀ i, g i ∈ E i := fun i => hr i ▸ hf (rep i)
  have gm : ∀ i j, G.Adj (g i) (g j) → g i ∈ E j ∨ g j ∈ E i := fun i j h => by
    have := hm _ _ h; rwa [hr, hr] at this
  -- an arrow from `a` to `b`: joined, and `a` lies in every context with the pick `b`
  let A : Set.range g → Set.range g → Prop := fun a b => G.Adj a.1 b.1 ∧ ∀ i, g i = b.1 → a.1 ∈ E i
  obtain ⟨S, S1, S2⟩ := kernel (A := A) (fun a h => G.irrefl h.1) (by
    intro k k1 ko r hr' h
    choose c hc using fun i => (r (i + 1)).2
    refine odd k k1 ko c (fun i => (r i).1) ⟨fun i j hij => ?_, fun i j hij => hr' (Subtype.ext hij), fun i => ⟨(h i).2 _ (hc i), ?_⟩⟩
      fun i => (h i).1
    · have : g (c i) = g (c j) := congrArg f (rr _ _ hij)
      rw [hc, hc] at this
      exact add_right_cancel (hr' (Subtype.ext this))
    · have := hg (c i); rwa [hc] at this)
  refine ⟨Subtype.val '' S, ?_, ?_, fun i => ?_⟩
  · rintro _ ⟨⟨_, i, rfl⟩, -, rfl⟩; exact ⟨_, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    by_cases h : ∀ i, g i = b.1 → a.1 ∈ E i
    · exact S1 a ha b hb ⟨hab, h⟩
    · push Not at h
      obtain ⟨j, hj, hn⟩ := h
      refine S1 b hb a ha ⟨hab.symm, fun i hi => ?_⟩
      have := gm i j (by rw [hi, hj]; exact hab)
      rw [hi, hj] at this
      exact this.resolve_left hn
  · by_cases h : (⟨g i, i, rfl⟩ : Set.range g) ∈ S
    · exact ⟨_, hg i, _, h, rfl⟩
    · obtain ⟨a, ha, -, h⟩ := S2 _ h
      exact ⟨a.1, h i rfl, a, ha, rfl⟩

/-- **056al, section 1, in general.**  `E i` are any contexts (finite sets, of any size, finitely or infinitely many, repeated or not) in any
graph `G`; `f` picks a member of each, such that joined picks `f i`, `f j` satisfy `f i ∈ E j` or `f j ∈ E i`.  If no simple cycle of the
incidence graph with an odd number of contexts has consecutive members joined, then some of the picks, no two of them joined, meet every
context. -/
theorem resolve (fin : ∀ i, (E i).Finite) (f : ι → V) (hf : ∀ i, f i ∈ E i)
    (hm : ∀ i j, G.Adj (f i) (f j) → f i ∈ E j ∨ f j ∈ E i)
    (odd : ∀ k : ℕ, 1 < k → Odd k → ∀ c r, Ring E k c r → ¬∀ i, G.Adj (r i) (r (i + 1))) :
    ∃ S ⊆ Set.range f, Free G S ∧ ∀ i, ∃ a ∈ E i, a ∈ S := by
  classical
  have key : ∀ s : Finset ι, ∃ g : ∀ i, E i, ∀ i ∈ s, (g i).1 ∈ Set.range f ∧ ∀ j ∈ s, ¬G.Adj (g i).1 (g j).1 := by
    intro s
    obtain ⟨S, S0, S1, S2⟩ := resolve_finite (G := G) (E := fun i : s => E i.1) (fun i => f i.1) (fun i => hf i.1)
      (fun i j => hm i.1 j.1) (fun k k1 ko c r h => odd k k1 ko (fun i => (c i).1) r ⟨h.contexts, h.rays, h.mem⟩)
    choose p hp hS using S2
    refine ⟨fun i => if h : i ∈ s then ⟨p ⟨i, h⟩, hp ⟨i, h⟩⟩ else ⟨f i, hf i⟩, fun i hi => ⟨?_, fun j hj => ?_⟩⟩
    · obtain ⟨j, hj⟩ := S0 (hS ⟨i, hi⟩)
      simp only [hi, dite_true]
      exact ⟨j.1, hj⟩
    · simp only [hi, hj, dite_true]
      exact S1 _ (hS _) _ (hS _)
  choose g hg using key
  have : ∀ i, Finite (E i) := fun i => (fin i).to_subtype
  obtain ⟨χ, hχ⟩ := Finset.rado_selection (β := fun i => E i) g
  refine ⟨Set.range fun i => (χ i).1, ?_, ?_, fun i => ⟨_, (χ i).2, i, rfl⟩⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨t, ht, h⟩ := hχ {i}
    have hi : i ∈ ({i} : Finset ι) := Finset.mem_singleton_self i
    show (χ i).1 ∈ _
    rw [h i hi]; exact (hg t i (ht hi)).1
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨t, ht, h⟩ := hχ {i, j}
    have hi : i ∈ ({i, j} : Finset ι) := by simp
    have hj : j ∈ ({i, j} : Finset ι) := by simp
    show ¬G.Adj (χ i).1 (χ j).1
    rw [h i hi, h j hj]; exact (hg t i (ht hi)).2 j (ht hj)

/-- **The equivalence in general.**  Contexts of any size in any graph: a set without joined vertices meets all contexts if and only if one can
pick a member of each context such that joined picks satisfy `f i ∈ E j` or `f j ∈ E i`.  This is the form for bases of a space of any
dimension: only right angles between two picks that both lie outside the other context are forbidden. -/
theorem resolve_iff (fin : ∀ i, (E i).Finite) (odd : NoOddRing E) :
    (∃ S, Free G S ∧ ∀ i, ∃ a ∈ E i, a ∈ S) ↔
      ∃ f : ι → V, (∀ i, f i ∈ E i) ∧ ∀ i j, G.Adj (f i) (f j) → f i ∈ E j ∨ f j ∈ E i := by
  constructor
  · rintro ⟨S, S1, S2⟩
    choose f h1 h2 using S2
    exact ⟨f, h1, fun i j h => absurd h (S1 _ (h2 i) _ (h2 j))⟩
  · rintro ⟨f, h1, h2⟩
    obtain ⟨S, -, h⟩ := resolve fin f h1 h2 fun k k1 ko c r h _ => odd k k1 ko c r h
    exact ⟨S, h⟩

end SplitSlots
