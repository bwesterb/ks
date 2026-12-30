import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Zorn
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Closed walks through a literal and its opposite

Pure combinatorics: satisfiability with two literals per clause, and shortest contradictions.
-/

open Relation

namespace TwoChoices

/-! ### Walks as lists of steps -/

section Walks
variable {α : Type*} {R : α → α → Prop}

/-- `L` is the list of steps of a walk from `s` to `t` along `R`. -/
def IsWalk (R : α → α → Prop) : α → List (α × α) → α → Prop
  | s, [], t => s = t
  | s, e :: L, t => e.1 = s ∧ R e.1 e.2 ∧ IsWalk R e.2 L t

theorem isWalk_append {s t : α} {L M : List (α × α)} :
    IsWalk R s (L ++ M) t ↔ ∃ u, IsWalk R s L u ∧ IsWalk R u M t := by
  induction L generalizing s with
  | nil => simp [IsWalk]
  | cons e L ih => simp only [List.cons_append, IsWalk, ih]; tauto

theorem exists_walk {s t : α} (h : ReflTransGen R s t) : ∃ L, IsWalk R s L t := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨L ++ [(b, c)], isWalk_append.2 ⟨b, hL, rfl, hbc, rfl⟩⟩

theorem IsWalk.rel {s t : α} {L : List (α × α)} (h : IsWalk R s L t) : ∀ e ∈ L, R e.1 e.2 := by
  induction L generalizing s with
  | nil => simp
  | cons e L ih =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact h.2.1
    · exact ih h.2.2 f hf

/-- A walk as a function on the natural numbers. -/
theorem IsWalk.toFun {s t : α} {L : List (α × α)} (h : IsWalk R s L t) :
    ∃ w : ℕ → α, w 0 = s ∧ w L.length = t ∧ (∀ i < L.length, R (w i) (w (i + 1))) ∧
      ∀ g : α × α → ℝ, (L.map g).sum = ∑ i ∈ Finset.range L.length, g (w i, w (i + 1)) := by
  induction L generalizing s with
  | nil => exact ⟨fun _ => s, rfl, h, by simp, by simp⟩
  | cons e L ih =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨w, w0, wl, wr, wg⟩ := ih h3
    refine ⟨fun i => Nat.casesOn i s w, rfl, wl, ?_, ?_⟩
    · rintro (_ | i) hi
      · simp only [w0]; rw [← h1]; exact h2
      · exact wr i (by simpa using hi)
    · intro g
      rw [List.map_cons, List.sum_cons, wg, List.length_cons, Finset.sum_range_succ', add_comm]
      congr 1
      change g e = g (s, w 0)
      rw [w0, ← h1]

/-- Cut a walk at a step with source `m`; the first part does not leave `m`. -/
theorem IsWalk.cut {s t m : α} {L : List (α × α)} (h : IsWalk R s L t) (hm : m ∈ L.map Prod.fst) :
    ∃ L₁ L₂, L = L₁ ++ L₂ ∧ IsWalk R s L₁ m ∧ IsWalk R m L₂ t ∧ L₂ ≠ [] ∧
      m ∉ L₁.map Prod.fst := by
  classical
  induction L generalizing s with
  | nil => simp at hm
  | cons e L ih =>
    by_cases hs : s = m
    · subst hs; exact ⟨[], e :: L, rfl, rfl, h, by simp, by simp⟩
    · have : m ∈ L.map Prod.fst := by
        rcases List.mem_cons.1 hm with h' | h'
        · exact absurd (h'.trans h.1).symm hs
        · exact h'
      obtain ⟨L₁, L₂, rfl, a, b, c, d⟩ := ih h.2.2 this
      refine ⟨e :: L₁, L₂, rfl, ⟨h.1, h.2.1, a⟩, b, c, ?_⟩
      rw [List.map_cons, List.mem_cons, h.1]
      rintro (h' | h')
      · exact hs h'.symm
      · exact d h'

/-- A closed walk can start at any of its places. -/
theorem IsWalk.rotate {s m : α} {L : List (α × α)} (h : IsWalk R s L s) (hm : m ∈ L.map Prod.fst) :
    ∃ L', L'.Perm L ∧ IsWalk R m L' m := by
  obtain ⟨L₁, L₂, rfl, a, b, -, -⟩ := h.cut hm
  exact ⟨L₂ ++ L₁, List.perm_append_comm, isWalk_append.2 ⟨s, b, a⟩⟩

/-- In a closed walk the target of a step is the source of a step. -/
theorem IsWalk.target_mem {s : α} {L : List (α × α)} (h : IsWalk R s L s) {e : α × α} (he : e ∈ L) :
    e.2 ∈ L.map Prod.fst := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem he
  obtain ⟨u, h1, h2⟩ := isWalk_append.1 h
  obtain ⟨h3, h4, h5⟩ := h2
  match L₂, h5 with
  | f :: L₂, h5 => simp [h5.1]
  | [], h5 =>
    have h5 : e.2 = s := h5
    match L₁, h1 with
    | f :: L₁, h1 => simp [h5, h1.1]
    | [], h1 =>
      have h1 : s = u := h1
      simp [h5, h1, h3]

/-- A closed walk at `m` that leaves `m` twice is the sum of two shorter ones; the first leaves `m`
once. -/
theorem IsWalk.split [BEq α] [LawfulBEq α] {m : α} {L : List (α × α)} (h : IsWalk R m L m)
    (hc : 2 ≤ (L.map Prod.fst).count m) :
    ∃ L₁ L₂, L = L₁ ++ L₂ ∧ L₁ ≠ [] ∧ L₂ ≠ [] ∧ IsWalk R m L₁ m ∧ IsWalk R m L₂ m ∧
      (L₂.map Prod.fst).count m + 1 = (L.map Prod.fst).count m := by
  match L, h with
  | [], _ => simp at hc
  | e :: L, h =>
    have h1 : e.1 = m := h.1
    have hc' : (List.map Prod.fst (e :: L)).count m = (L.map Prod.fst).count m + 1 := by
      simp [h1]
    have : m ∈ L.map Prod.fst := List.count_pos_iff.1 (by omega)
    obtain ⟨L₁, L₂, rfl, a, b, c, d⟩ := h.2.2.cut this
    refine ⟨e :: L₁, L₂, rfl, by simp, c, ⟨h.1, h.2.1, a⟩, b, ?_⟩
    rw [hc', List.map_append, List.count_append, List.count_eq_zero_of_not_mem d, zero_add]

end Walks

/-! ### Literals -/

variable {V : Type*}

/-- A literal: `(v, true)` says "`v` is 1", `(v, false)` says "`v` is 0". -/
abbrev Lit (V : Type*) := V × Bool

/-- The opposite literal. -/
def opp (l : Lit V) : Lit V := (l.1, !l.2)

@[simp] theorem opp_opp (l : Lit V) : opp (opp l) = l := by simp [opp]
@[simp] theorem opp_fst (l : Lit V) : (opp l).1 = l.1 := rfl

/-- **Two literals per clause**: a set of literals that is closed under a contrapositive relation and
has no opposite members can be completed, unless some literal and its opposite imply each other. -/
theorem complete_or_contradiction {R : Lit V → Lit V → Prop}
    (hR : ∀ l m, R l m → R (opp m) (opp l)) (S₀ : Set (Lit V))
    (h₀ : ∀ l ∈ S₀, ∀ m, R l m → m ∈ S₀) (h₀' : ∀ l ∈ S₀, opp l ∉ S₀) :
    (∃ l, ReflTransGen R l (opp l) ∧ ReflTransGen R (opp l) l) ∨
    ∃ S, S₀ ⊆ S ∧ (∀ l ∈ S, ∀ m, R l m → m ∈ S) ∧ (∀ l ∈ S, opp l ∉ S) ∧ ∀ l, l ∈ S ∨ opp l ∈ S := by
  have hR' : ∀ l m, ReflTransGen R l m → ReflTransGen R (opp m) (opp l) := by
    intro l m h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .head (hR _ _ h) ih
  by_cases hex : ∃ l, ReflTransGen R l (opp l) ∧ ReflTransGen R (opp l) l
  · exact Or.inl hex
  right
  obtain ⟨S, hS₀, hS⟩ := zorn_subset_nonempty
    {S : Set (Lit V) | (∀ l ∈ S, ∀ m, R l m → m ∈ S) ∧ ∀ l ∈ S, opp l ∉ S} (by
      intro c hc hch hne
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · rintro l ⟨s, hs, hl⟩ m hm
        exact ⟨s, hs, (hc hs).1 l hl m hm⟩
      · rintro l ⟨s, hs, hl⟩ ⟨t, ht, hl'⟩
        rcases hch.total hs ht with h | h
        · exact (hc ht).2 l (h hl) hl'
        · exact (hc hs).2 l hl (h hl')) S₀ ⟨h₀, h₀'⟩
  refine ⟨S, hS₀, hS.prop.1, hS.prop.2, ?_⟩
  have hcl : ∀ l m, ReflTransGen R l m → l ∈ S → m ∈ S := by
    intro l m h hl
    induction h with
    | refl => exact hl
    | tail _ h ih => exact hS.prop.1 _ ih _ h
  have key : ∀ l, opp l ∉ S → ¬ReflTransGen R l (opp l) → l ∈ S := by
    intro l hl hn
    have : S ∪ {m | ReflTransGen R l m} ⊆ S := by
      refine hS.le_of_ge ⟨?_, ?_⟩ Set.subset_union_left
      · rintro a (ha | ha) m hm
        · exact Or.inl (hS.prop.1 a ha m hm)
        · exact Or.inr (ReflTransGen.tail ha hm)
      · have aux : ∀ a, ReflTransGen R l a → opp a ∉ S := by
          intro a ha h
          exact hl (hcl _ _ (hR' _ _ ha) h)
        rintro a (ha | ha) (h | h)
        · exact hS.prop.2 a ha h
        · exact aux _ h (by simpa using ha)
        · exact aux a ha h
        · exact hn (ReflTransGen.trans h (by simpa using hR' _ _ ha))
    exact this (Or.inr .refl)
  intro l
  by_contra! h
  have h1 : ReflTransGen R l (opp l) := by
    by_contra hn; exact h.1 (key l h.2 hn)
  have h2 : ReflTransGen R (opp l) l := by
    by_contra hn; exact h.2 (key (opp l) (by simpa using h.1) (by simpa using hn))
  exact hex ⟨l, h1, h2⟩

/-! ### Shortest contradictions -/

section Shortest
variable {R : Lit V → Lit V → Prop}

/-- A closed walk through a literal and its opposite. -/
def IsContra (R : Lit V → Lit V → Prop) (L : List (Lit V × Lit V)) : Prop :=
  ∃ s l, IsWalk R s L s ∧ l ∈ L.map Prod.fst ∧ opp l ∈ L.map Prod.fst

/-- No contradiction is shorter. -/
def IsShortest (R : Lit V → Lit V → Prop) (L : List (Lit V × Lit V)) : Prop :=
  IsContra R L ∧ ∀ L', IsContra R L' → L.length ≤ L'.length

theorem opp_ne (l : Lit V) : opp l ≠ l := by
  intro h; have := congrArg Prod.snd h; simp [opp] at this

theorem exists_shortest {l : Lit V} (h1 : ReflTransGen R l (opp l)) (h2 : ReflTransGen R (opp l) l) :
    ∃ L, IsShortest R L := by
  classical
  obtain ⟨P, hP⟩ := exists_walk h1
  obtain ⟨Q, hQ⟩ := exists_walk h2
  have start : ∀ {s t : Lit V} {L}, IsWalk R s L t → s ≠ t → s ∈ L.map Prod.fst := by
    intro s t L h hne
    match L, h with
    | [], h => exact absurd h hne
    | e :: L, h => simp [h.1]
  have hex : ∃ n L, IsContra R L ∧ L.length = n :=
    ⟨_, P ++ Q, ⟨l, l, isWalk_append.2 ⟨_, hP, hQ⟩,
      by rw [List.map_append]; exact List.mem_append_left _ (start hP (opp_ne l).symm),
      by rw [List.map_append]; exact List.mem_append_right _ (start hQ (opp_ne l))⟩, rfl⟩
  obtain ⟨L, hL, hn⟩ := Nat.find_spec hex
  exact ⟨L, hL, fun L' h' => hn ▸ Nat.find_min' hex ⟨L', h', rfl⟩⟩

theorem IsShortest.perm {L L' : List (Lit V × Lit V)} (h : IsShortest R L) (hp : L'.Perm L) {s}
    (hw : IsWalk R s L' s) : IsShortest R L' := by
  obtain ⟨⟨_, l, _, h1, h2⟩, h3⟩ := h
  exact ⟨⟨s, l, hw, (hp.map _).mem_iff.2 h1, (hp.map _).mem_iff.2 h2⟩, fun M hM => hp.length_eq ▸ h3 M hM⟩

open Classical in
/-- In a shortest contradiction no literal is left three times. -/
theorem IsShortest.count_le_two {L : List (Lit V × Lit V)} (h : IsShortest R L) (m : Lit V) :
    (L.map Prod.fst).count m ≤ 2 := by
  by_contra! hc
  obtain ⟨⟨s, -, hw, -, -⟩, -⟩ := id h
  obtain ⟨L', hp, hw'⟩ := hw.rotate (List.count_pos_iff.1 (by omega : 0 < (L.map Prod.fst).count m))
  have h' := h.perm hp hw'
  rw [← (hp.map Prod.fst).count_eq] at hc
  obtain ⟨A, M, rfl, hA, -, wA, wM, hcM⟩ := hw'.split (by omega)
  obtain ⟨B, C, rfl, hB, hC, wB, wC, -⟩ := wM.split (by omega)
  obtain ⟨⟨_, l, -, h1, h2⟩, h3⟩ := h'
  have lA := List.length_pos_iff.2 hA
  have lB := List.length_pos_iff.2 hB
  have lC := List.length_pos_iff.2 hC
  have nAB : ¬(l ∈ (A ++ B).map Prod.fst ∧ opp l ∈ (A ++ B).map Prod.fst) := fun ⟨a, b⟩ => by
    have := h3 _ ⟨m, l, isWalk_append.2 ⟨m, wA, wB⟩, a, b⟩
    simp only [List.length_append] at this; omega
  have nAC : ¬(l ∈ (A ++ C).map Prod.fst ∧ opp l ∈ (A ++ C).map Prod.fst) := fun ⟨a, b⟩ => by
    have := h3 _ ⟨m, l, isWalk_append.2 ⟨m, wA, wC⟩, a, b⟩
    simp only [List.length_append] at this; omega
  have nBC : ¬(l ∈ (B ++ C).map Prod.fst ∧ opp l ∈ (B ++ C).map Prod.fst) := fun ⟨a, b⟩ => by
    have := h3 _ ⟨m, l, isWalk_append.2 ⟨m, wB, wC⟩, a, b⟩
    simp only [List.length_append] at this; omega
  simp only [List.map_append, List.mem_append] at h1 h2 nAB nAC nBC
  tauto

open Classical in
/-- In a shortest contradiction a literal that is left twice has no opposite. -/
theorem IsShortest.opp_not_mem {L : List (Lit V × Lit V)} (h : IsShortest R L) {m : Lit V}
    (hc : 2 ≤ (L.map Prod.fst).count m) : opp m ∉ L.map Prod.fst := by
  intro ho
  obtain ⟨⟨s, -, hw, -, -⟩, -⟩ := id h
  obtain ⟨L', hp, hw'⟩ := hw.rotate (List.count_pos_iff.1 (by omega : 0 < (L.map Prod.fst).count m))
  have h' := h.perm hp hw'
  rw [← (hp.map Prod.fst).count_eq] at hc
  rw [← (hp.map Prod.fst).mem_iff] at ho
  obtain ⟨A, B, rfl, hA, hB, wA, wB, -⟩ := hw'.split hc
  have start : ∀ {L}, L ≠ [] → IsWalk R m L m → m ∈ L.map Prod.fst := by
    intro L hne h
    match L, h with
    | e :: L, h => simp [h.1]
  have lA := List.length_pos_iff.2 hA
  have lB := List.length_pos_iff.2 hB
  rw [List.map_append, List.mem_append] at ho
  rcases ho with ho | ho
  · have := h'.2 A ⟨m, m, wA, start hA wA, ho⟩
    simp only [List.length_append] at this; omega
  · have := h'.2 B ⟨m, m, wB, start hB wB, ho⟩
    simp only [List.length_append] at this; omega

theorem count_edge_le [DecidableEq V] (L : List (Lit V × Lit V)) (e : Lit V × Lit V) :
    L.count e ≤ (L.map Prod.fst).count e.1 := List.count_le_count_map

open Classical in
/-- **Multiplicity lemma.** In a shortest contradiction the two directed steps of one positive clause
`a or b` occur at most twice together. -/
theorem IsShortest.clause_le_two {L : List (Lit V × Lit V)} (h : IsShortest R L) (a b : V) :
    L.count ((a, false), (b, true)) + L.count ((b, false), (a, true)) ≤ 2 := by
  obtain ⟨⟨s, -, hw, -, -⟩, -⟩ := id h
  have key : ∀ a b : V, 2 ≤ L.count ((a, false), (b, true)) → L.count ((b, false), (a, true)) = 0 := by
    intro a b h2
    by_contra h0
    have := hw.target_mem (List.count_pos_iff.1 (Nat.pos_of_ne_zero h0))
    exact h.opp_not_mem (h2.trans (count_edge_le L _)) this
  have h1 := (count_edge_le L ((a, false), (b, true))).trans (h.count_le_two _)
  have h2 := (count_edge_le L ((b, false), (a, true))).trans (h.count_le_two _)
  have k1 := key a b
  have k2 := key b a
  omega

end Shortest

/-! ### Shortest paths -/

/-- A shortest walk between two different places leaves no place twice. -/
theorem exists_short_path {α : Type*} [BEq α] [LawfulBEq α] {R : α → α → Prop} {s t : α}
    (h : ReflTransGen R s t) :
    ∃ L, IsWalk R s L t ∧ ∀ m, (L.map Prod.fst).count m ≤ 1 := by
  classical
  have hex : ∃ n L, IsWalk R s L t ∧ L.length = n := by
    obtain ⟨L, hL⟩ := exists_walk h; exact ⟨_, L, hL, rfl⟩
  obtain ⟨L, hL, hn⟩ := Nat.find_spec hex
  refine ⟨L, hL, fun m => ?_⟩
  by_contra! hc
  obtain ⟨A, B, rfl, wA, wB, hB, hA⟩ := hL.cut (List.count_pos_iff.1 (by omega : 0 < (L.map Prod.fst).count m))
  rw [List.map_append, List.count_append, List.count_eq_zero_of_not_mem hA, zero_add] at hc
  match B, wB with
  | e :: B, wB =>
    have he : e.1 = m := wB.1
    have hm : m ∈ B.map Prod.fst := by
      refine List.count_pos_iff.1 ?_
      simp only [List.map_cons, he, List.count_cons_self] at hc; omega
    obtain ⟨C, D, rfl, wC, wD, hD, -⟩ := wB.2.2.cut hm
    have := Nat.find_min' hex ⟨A ++ D, isWalk_append.2 ⟨m, wA, wD⟩, rfl⟩
    simp only [List.length_append, List.length_cons] at this hn
    omega

end TwoChoices
