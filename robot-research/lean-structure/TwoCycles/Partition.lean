import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The packing fact for lists of vectors (matroid partition)

`partition`: a finite labelled list of vectors `w e` (`e ∈ F`) can be split into independent lists, one for each `i : ι`, or there is a
nonempty part `R` of it with disjoint parts `T i ⊆ R`, each of which spans all of `R`.  For two lists this is the "linear packing fact" of
060l, section 2.  Mathlib has no matroid partition or matroid union.  The proof exchanges single entries and needs no shortest path.
-/

namespace TwoCycles.Partition

open Submodule Set

variable {K X E ι : Type*} [Field K] [AddCommGroup X] [Module K X] {w : E → X}

/-- A member of a combination of independent vectors that really occurs can be exchanged. -/
theorem mem_span_exchangeable {I : Set E} (hI : LinearIndepOn K w I) {x : E} (hx : w x ∈ span K (w '' I)) {R : Set E}
    (h : ∀ y ∈ I, LinearIndepOn K w (insert x (I \ {y})) → y ∈ R) : w x ∈ span K (w '' (I ∩ R)) := by
  classical
  obtain ⟨l, hl, e⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hx
  rw [← e, Finsupp.linearCombination_apply, Finsupp.sum]
  refine sum_mem fun y hy => smul_mem _ _ (subset_span ⟨y, ⟨hl hy, h y (hl hy) ?_⟩, rfl⟩)
  have hy0 : l y ≠ 0 := Finsupp.mem_support_iff.1 hy
  refine (hI.mono sdiff_subset).insert fun h1 => ?_
  have h2 : w y ∉ span K (w '' (I \ {y})) := by
    refine ((linearIndepOn_insert (s := I \ {y}) (a := y) (by simp)).1 ?_).2
    rwa [insert_sdiff_singleton, insert_eq_of_mem (hl hy)]
  refine h2 ?_
  have h3 : l y • w y = w x - ∑ z ∈ l.support.erase y, l z • w z := by
    rw [← e, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.add_sum_erase _ _ hy]; abel
  have h4 : l y • w y ∈ span K (w '' (I \ {y})) := by
    rw [h3]
    refine sub_mem h1 (sum_mem fun z hz => smul_mem _ _ (subset_span ⟨z, ⟨hl (Finset.mem_of_mem_erase hz), ?_⟩, rfl⟩))
    exact Finset.ne_of_mem_erase hz
  simpa [smul_smul, hy0] using smul_mem _ (l y)⁻¹ h4

/-- The entries on the list `i`; `none` means: on no list. -/
def part (f : E → Option ι) (i : ι) : Set E := {e | f e = some i}

/-- All lists are independent. -/
def Good (K : Type*) {X E ι : Type*} [Field K] [AddCommGroup X] [Module K X] (w : E → X) (f : E → Option ι) : Prop :=
  ∀ i, LinearIndepOn K w (part f i)

open Classical in
/-- `x` comes on the list `i` in the place of `y`. -/
noncomputable def swap (f : E → Option ι) (x y : E) (i : ι) : E → Option ι := Function.update (Function.update f y none) x (some i)

/-- What can be reached by exchanges of single entries. -/
inductive Reach (K : Type*) {X E ι : Type*} [Field K] [AddCommGroup X] [Module K X] (w : E → X) (f₀ : E → Option ι) : (E → Option ι) → Prop
  | refl : Reach K w f₀ f₀
  | step {f x y i} : Reach K w f₀ f → f x = none → f y = some i → Good K w (swap f x y i) → Reach K w f₀ (swap f x y i)

/-- The number of entries on no list. -/
noncomputable def left [Fintype E] (f : E → Option ι) : ℕ := by classical exact (Finset.univ.filter fun e => f e = none).card

/-- Independent lists with as few entries left over as possible. -/
def Best (K : Type*) {X E ι : Type*} [Field K] [AddCommGroup X] [Module K X] [Fintype E] (w : E → X) (f : E → Option ι) : Prop :=
  Good K w f ∧ ∀ g : E → Option ι, Good K w g → left f ≤ left g

variable {f f₀ : E → Option ι} {x y : E} {i j : ι}

open Classical in
theorem swap_apply (e : E) : swap f x y i e = if e = x then some i else if e = y then none else f e := by
  simp [swap, Function.update_apply]

theorem swap_y (hx : f x = none) (hy : f y = some i) : swap f x y i y = none := by
  have : y ≠ x := by rintro rfl; simp [hx] at hy
  simp [swap_apply, this]

theorem part_swap_self (hx : f x = none) : part (swap f x y i) i = insert x (part f i \ {y}) := by
  classical
  ext e
  by_cases h1 : e = x
  · subst h1; simp [part, swap]
  by_cases h2 : e = y
  · subst h2; simp [part, swap, h1]
  · simp [part, swap, h1, h2]

theorem part_swap_ne (hx : f x = none) (hy : f y = some i) (hj : j ≠ i) : part (swap f x y i) j = part f j := by
  classical
  ext e
  by_cases h1 : e = x
  · subst h1; simp [part, swap, hx, hj.symm]
  by_cases h2 : e = y
  · subst h2; simp [part, swap, h1, hy, hj.symm]
  · simp [part, swap, h1, h2]

theorem left_swap [Fintype E] (hx : f x = none) (hy : f y = some i) : left (swap f x y i) = left f := by
  classical
  have hxy : y ≠ x := by rintro rfl; simp [hx] at hy
  unfold left
  have : (Finset.univ.filter fun e => swap f x y i e = none) = insert y ((Finset.univ.filter fun e => f e = none).erase x) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, swap_apply]
    by_cases h1 : e = x
    · subst h1; simp [hxy.symm]
    by_cases h2 : e = y
    · subst h2; simp [h1]
    · simp [h1, h2]
  rw [this, Finset.card_insert_of_notMem (by simp [hy]), Finset.card_erase_add_one (by simp [hx])]

theorem Reach.best [Fintype E] (h0 : Best K w f₀) (h : Reach K w f₀ f) : Best K w f := by
  induction h with
  | refl => exact h0
  | step _ hx hy hg ih => exact ⟨hg, fun g hgg => by rw [left_swap hx hy]; exact ih.2 g hgg⟩

theorem Best.mem_span [Fintype E] (h : Best K w f) (hx : f x = none) (i : ι) : w x ∈ span K (w '' part f i) := by
  classical
  by_contra hn
  have e1 : part (Function.update f x (some i)) i = insert x (part f i) := by
    ext e; by_cases h1 : e = x
    · subst h1; simp [part]
    · simp [part, h1]
  have hg : Good K w (Function.update f x (some i)) := fun j => by
    by_cases hj : j = i
    · subst hj; rw [e1]; exact (h.1 j).insert hn
    · have : part (Function.update f x (some i)) j = part f j := by
        ext e; by_cases h1 : e = x
        · subst h1; simp [part, hx, Ne.symm hj]
        · simp [part, h1]
      rw [this]; exact h.1 j
  have h2 := h.2 _ hg
  refine absurd h2 (not_le.2 (Finset.card_lt_card ⟨fun e he => ?_, fun hs => ?_⟩))
  · by_cases h1 : e = x
    · subst h1; simp at he
    · simpa [h1] using he
  · have := hs (show x ∈ _ by simp [hx]); simp at this

/-- The entries that can be left over. -/
def loose (K : Type*) {X E ι : Type*} [Field K] [AddCommGroup X] [Module K X] (w : E → X) (f₀ : E → Option ι) : Set E :=
  {x | ∃ f, Reach K w f₀ f ∧ f x = none}

theorem Reach.mem_span [Fintype E] (h0 : Best K w f₀) (h : Reach K w f₀ f) (hx : f x = none) (i : ι) :
    w x ∈ span K (w '' (part f i ∩ loose K w f₀)) := by
  refine mem_span_exchangeable ((h.best h0).1 i) ((h.best h0).mem_span hx i) fun y hy hi => ?_
  refine ⟨_, h.step hx hy (fun j => ?_), swap_y hx hy⟩
  by_cases hj : j = i
  · subst hj; rw [part_swap_self hx]; exact hi
  · rw [part_swap_ne hx hy hj]; exact (h.best h0).1 j

theorem Reach.span_eq [Fintype E] (h0 : Best K w f₀) (h : Reach K w f₀ f) (j : ι) :
    span K (w '' (part f j ∩ loose K w f₀)) = span K (w '' (part f₀ j ∩ loose K w f₀)) := by
  induction h with
  | refl => rfl
  | @step f x y i h hx hy hg ih =>
    rw [← ih]
    by_cases hj : j = i
    · subst hj
      have h' := h.step hx hy hg
      refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
      · rintro _ ⟨e, ⟨he, hR⟩, rfl⟩
        rw [part_swap_self hx] at he
        rcases he with rfl | he
        · exact h.mem_span h0 hx j
        · exact subset_span ⟨e, ⟨he.1, hR⟩, rfl⟩
      · rintro _ ⟨e, ⟨he, hR⟩, rfl⟩
        by_cases hey : e = y
        · subst hey; exact h'.mem_span h0 (swap_y hx hy) j
        · refine subset_span ⟨e, ⟨?_, hR⟩, rfl⟩
          rw [part_swap_self hx]; exact Or.inr ⟨he, hey⟩
    · rw [part_swap_ne hx hy hj]

/-- The packing fact for all entries of a finite list. -/
theorem partition_univ [Finite E] (w : E → X) : (∃ f : E → Option ι, (∀ e, f e ≠ none) ∧ Good K w f) ∨
    ∃ (R : Set E) (T : ι → Set E), R.Nonempty ∧ (∀ i, T i ⊆ R) ∧ Pairwise (Function.onFun Disjoint T) ∧
      ∀ e ∈ R, ∀ i, w e ∈ span K (w '' T i) := by
  classical
  have := Fintype.ofFinite E
  have hex : ∃ n, ∃ f : E → Option ι, Good K w f ∧ left f = n :=
    ⟨_, fun _ => none, fun i => by simp [part], rfl⟩
  obtain ⟨f₀, hg, hn⟩ := Nat.find_spec hex
  have h0 : Best K w f₀ := ⟨hg, fun g hg' => by rw [hn]; exact Nat.find_min' hex ⟨g, hg', rfl⟩⟩
  by_cases hc : ∀ e, f₀ e ≠ none
  · exact Or.inl ⟨f₀, hc, hg⟩
  · push Not at hc
    obtain ⟨x, hx⟩ := hc
    refine Or.inr ⟨loose K w f₀, fun i => part f₀ i ∩ loose K w f₀, ⟨x, f₀, .refl, hx⟩, fun i => inter_subset_right, ?_, ?_⟩
    · intro i j hij
      refine Set.disjoint_left.2 fun e h1 h2 => hij ?_
      exact Option.some_injective _ (h1.1.symm.trans h2.1)
    · rintro e ⟨f, h, he⟩ i
      rw [← h.span_eq h0]
      exact h.mem_span h0 he i

/-- **The packing fact.**  A finite list of vectors splits into independent lists, one for each `i : ι`, or a nonempty part `R` of it has
disjoint parts `T i`, each of which spans `R`. -/
theorem partition (K : Type*) {X E ι : Type*} [Field K] [AddCommGroup X] [Module K X] (w : E → X) (F : Finset E) :
    (∃ f : E → Option ι, (∀ e ∈ F, f e ≠ none) ∧ ∀ i, LinearIndepOn K w {e | e ∈ F ∧ f e = some i}) ∨
    ∃ (R : Set E) (T : ι → Set E), R.Nonempty ∧ R ⊆ F ∧ (∀ i, T i ⊆ R) ∧ Pairwise (Function.onFun Disjoint T) ∧
      ∀ e ∈ R, ∀ i, w e ∈ span K (w '' T i) := by
  classical
  rcases partition_univ (K := K) (ι := ι) (fun e : F => w e) with ⟨f, h1, h2⟩ | ⟨R, T, h1, h2, h3, h4⟩
  · refine Or.inl ⟨fun e => if h : e ∈ F then f ⟨e, h⟩ else none, fun e he => by simpa [he] using h1 ⟨e, he⟩, fun i => ?_⟩
    have e1 : {e | e ∈ F ∧ (if h : e ∈ F then f ⟨e, h⟩ else none) = some i} = Subtype.val '' part f i := by
      ext e
      constructor
      · rintro ⟨h, h'⟩; exact ⟨⟨e, h⟩, by simpa [h, part] using h', rfl⟩
      · rintro ⟨⟨e, h⟩, h', rfl⟩; exact ⟨h, by simpa [h, part] using h'⟩
    rw [e1]
    exact LinearIndepOn.image_of_comp Subtype.val w (h2 i)
  · refine Or.inr ⟨Subtype.val '' R, fun i => Subtype.val '' T i, h1.image _, ?_, fun i => image_mono (h2 i), fun i j hij => ?_, ?_⟩
    · rintro _ ⟨e, -, rfl⟩; exact e.2
    · exact (Set.disjoint_image_iff Subtype.val_injective).2 (h3 hij)
    · rintro _ ⟨e, he, rfl⟩ i
      rw [image_image]; exact h4 e he i

end TwoCycles.Partition
