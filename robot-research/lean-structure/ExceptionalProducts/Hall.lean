import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Powerset
/-!
# The combinatorial part of section 2 of 050c: a smallest collection that violates the inequality has an assignment
-/

namespace ExceptionalProducts.Hall

variable {ι α : Type} [Fintype ι] [DecidableEq α]

/-- The number of `e` with `T e` meeting `W` (each counted once). -/
def inc (T : ι → Finset α) (W : Finset α) : ℕ := (Finset.univ.filter fun e => (T e ∩ W).Nonempty).card

/-- If the inequality holds for all smaller collections and fails for `W`, the `e` that meet `W` can be assigned to different members of `W`. -/
theorem assign (T : ι → Finset α) (W : Finset α) (small : ∀ U ⊂ W, U.Nonempty → U.card + 1 ≤ inc T U) (fail : inc T W ≤ W.card) :
    ∃ f : {e // (T e ∩ W).Nonempty} → α, Function.Injective f ∧ ∀ e, f e ∈ T e.1 ∩ W := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective fun e : {e // (T e ∩ W).Nonempty} => T e.1 ∩ W).1
  intro S
  rcases S.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · simp
  set U := S.biUnion fun e => T e.1 ∩ W with hU
  have UW : U ⊆ W := by
    intro a ha; obtain ⟨e, -, h⟩ := Finset.mem_biUnion.1 ha; exact (Finset.mem_inter.1 h).2
  -- the members of `S`, as elements of `ι`
  have cS : (S.map (Function.Embedding.subtype _)).card = S.card := Finset.card_map _
  by_cases h : U = W
  · rw [h, ← cS]
    refine le_trans (Finset.card_le_card ?_) fail
    intro e he
    obtain ⟨e', -, rfl⟩ := Finset.mem_map.1 he
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e'.2⟩
  · have ne : (W \ U).Nonempty := Finset.sdiff_nonempty.2 fun q => h (UW.antisymm q)
    have Une : U.Nonempty := by
      obtain ⟨a, ha⟩ := e₀.2; exact ⟨a, Finset.mem_biUnion.2 ⟨e₀, he₀, ha⟩⟩
    have lt : W \ U ⊂ W := Finset.sdiff_ssubset UW Une
    have k1 := small _ lt ne
    have k2 := Finset.card_sdiff_add_card_eq_card UW
    -- `S` and the `e` that meet `W \ U` are disjoint and meet `W`
    have dis : Disjoint (S.map (Function.Embedding.subtype _)) (Finset.univ.filter fun e => (T e ∩ (W \ U)).Nonempty) := by
      rw [Finset.disjoint_left]
      intro e he h'
      obtain ⟨e', hS, rfl⟩ := Finset.mem_map.1 he
      obtain ⟨a, ha⟩ := (Finset.mem_filter.1 h').2
      obtain ⟨a1, a2⟩ := Finset.mem_inter.1 ha
      obtain ⟨a3, a4⟩ := Finset.mem_sdiff.1 a2
      exact a4 (Finset.mem_biUnion.2 ⟨e', hS, Finset.mem_inter.2 ⟨a1, a3⟩⟩)
    have k3 : (S.map (Function.Embedding.subtype _)).card + inc T (W \ U) ≤ inc T W := by
      unfold inc
      rw [← Finset.card_union_of_disjoint dis]
      apply Finset.card_le_card
      intro e he
      rcases Finset.mem_union.1 he with he | he
      · obtain ⟨e', -, rfl⟩ := Finset.mem_map.1 he
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e'.2⟩
      · obtain ⟨a, ha⟩ := (Finset.mem_filter.1 he).2
        obtain ⟨a1, a2⟩ := Finset.mem_inter.1 ha
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, Finset.mem_inter.2 ⟨a1, (Finset.mem_sdiff.1 a2).1⟩⟩
    omega

/-- **The incidence inequality**, abstractly: if no nonempty collection `W` allows an assignment of the incident `e` to different members, then
every nonempty `W` meets at least `|W| + 1` of the `e`. -/
theorem incidence (T : ι → Finset α)
    (no : ∀ W : Finset α, W.Nonempty → ∀ f : {e // (T e ∩ W).Nonempty} → α, Function.Injective f → (∀ e, f e ∈ T e.1 ∩ W) → False) :
    ∀ W : Finset α, W.Nonempty → W.card + 1 ≤ inc T W := by
  intro W
  induction W using Finset.strongInduction with
  | H W ih =>
    intro hW
    by_contra q
    obtain ⟨f, h1, h2⟩ := assign T W ih (by omega)
    exact no W hW f h1 h2

end ExceptionalProducts.Hall
