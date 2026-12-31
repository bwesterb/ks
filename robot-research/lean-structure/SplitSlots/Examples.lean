import SplitSlots.Check
import SplitSlots.Uses
import TwoAverages.Examples

/-!
# Controls

* `ring_needed`: five triangles in a ring, all five contexts binary: `Separate` holds and the slot problem has a solution, but there is no colouring.
  So the condition on odd rings is needed in `split_at`; and in `split_two_full` the condition `NoSquare` cannot be replaced by `Separate`.
* `separate_needed`: `split` is false without `Separate`.
* `same_everywhere`: a vertex must be discarded at all its occurrences or at none.
* `ck_prescribed`: for real rays: the 15 bases of Conway and Kochen that miss the ray (0,1,-1) force it to 0, but a choice of slots avoids all
  contacts.  Eight of the contexts are full.
* `met`: the hypotheses of `forces_iff_slots` can be met: twelve bases, exactly two of them full.
-/

open scoped InnerProductSpace
open TriangleRules Exchange.Examples TwoAverages.Examples

namespace SplitSlots.Examples

open Check

/-! ### Graphs -/

/-- The ring 0, …, 4 with third vertices 5, …, 9, all of them joined to 10. -/
def pentEdges : List (Fin 11 × Fin 11) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 5), (1, 6), (2, 6), (2, 7), (3, 7), (3, 8), (4, 8), (4, 9), (0, 9),
   (10, 5), (10, 6), (10, 7), (10, 8), (10, 9)]

def pentT : Fin 5 → Finset (Fin 11) := ![{0, 1, 5}, {1, 2, 6}, {2, 3, 7}, {3, 4, 8}, {4, 0, 9}]

set_option maxRecDepth 100000 in
/-- **The condition on odd rings is needed**, and `Separate` is not enough for "at most two full contexts": here there is no full one. -/
theorem ring_needed : let G := gr pentEdges
    (∀ i, G.IsNClique 3 (pentT i)) ∧ Separate G pentT ∧ (fulls G pentT 10).encard = 0 ∧ ¬NoOddRing (ctx G pentT 10) ∧
      (∃ f, SlotChoice G (miss pentT 10) (nbr G 10) f) ∧ ¬∃ S, ColouringAt G pentT 10 S := by
  intro G
  have h1 : ∀ i, G.IsNClique 3 (pentT i) := fun i => by
    have h : ∀ i, (∀ a ∈ pentT i, ∀ b ∈ pentT i, a ≠ b → G.Adj a b) ∧ (pentT i).card = 3 := by decide +kernel
    exact ⟨fun a ha b hb => (h i).1 a ha b hb, (h i).2⟩
  have h2 : Separate G pentT := by unfold Separate; decide +kernel
  have h4 : ∃ f, SlotChoice G (miss pentT 10) (nbr G 10) f := by
    have a : ∀ i : Fin 5, i.castLE (by norm_num) ∈ pentT i ∧ ¬G.Adj 10 (i.castLE (by norm_num)) := by decide +kernel
    have b : ∀ i j : Fin 5, Disjoint (pentT i) (pentT j) → ¬G.Adj (i.castLE (by norm_num)) (j.castLE (by norm_num)) := by decide +kernel
    exact ⟨fun i => i.1.castLE (by norm_num), fun i => a i.1, fun i j => b i.1 j.1⟩
  have h5 : ¬∃ S, ColouringAt G pentT 10 S :=
    no_colouring [[0, 1, 5], [1, 2, 6], [2, 3, 7], [3, 4, 8], [4, 0, 9]] (by decide +kernel) (by decide +kernel)
  refine ⟨h1, h2, ?_, fun h => h5 ((split_at (fun i => (h1 i).isClique) h2 h).2 h4), h4, h5⟩
  rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro t ⟨-, h, i, rfl⟩
  have k : ∀ i, ∃ a ∈ pentT i, G.Adj 10 a := by decide +kernel
  obtain ⟨a, ha, h'⟩ := k i
  exact h a ha h'

/-- Two contexts are never a ring with an odd number of contexts. -/
theorem noOddRing_two {V : Type} (E : Fin 2 → Set V) : NoOddRing E := by
  intro k k1 ho c r h
  have : NeZero k := ⟨by omega⟩
  have inj : Function.Injective c := fun i j e => h.contexts (congrArg E e)
  have := Fintype.card_le_of_injective c inj
  rw [ZMod.card, Fintype.card_fin] at this
  obtain ⟨m, rfl⟩ := ho; omega

/-- **`Separate` is needed in `split`.**  Two triangles {0,1,2}, {0,3,4} and the edge 1-3; 0, 2, 4 discarded. -/
theorem separate_needed : let G := gr (n := 5) [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (1, 3)]
    let T : Fin 2 → Finset (Fin 5) := ![{0, 1, 2}, {0, 3, 4}]
    (∀ i, G.IsClique (T i)) ∧ NoOddRing (elig T {0, 2, 4}) ∧ (∃ f, SlotChoice G T {0, 2, 4} f) ∧
      ¬∃ S, Free G S ∧ Disjoint S {0, 2, 4} ∧ ∀ i, ∃! a, a ∈ T i ∧ a ∈ S := by
  intro G T
  have cl : ∀ i, ∀ a ∈ T i, ∀ b ∈ T i, a ≠ b → G.Adj a b := by decide +kernel
  refine ⟨fun i a ha b hb => cl i a ha b hb, noOddRing_two _, ⟨![1, 3], ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [elig, T]
  · have h : ∀ i j, Disjoint (T i) (T j) → ¬G.Adj ((![1, 3] : Fin 2 → Fin 5) i) ((![1, 3] : Fin 2 → Fin 5) j) := by decide +kernel
    exact h
  · rintro ⟨S, S1, S2, S3⟩
    have D : ∀ a ∈ S, a ≠ 0 ∧ a ≠ 2 ∧ a ≠ 4 := fun a ha => by simpa using Set.disjoint_left.1 S2 ha
    obtain ⟨a, ⟨ha, aS⟩, -⟩ := S3 0
    obtain ⟨b, ⟨hb, bS⟩, -⟩ := S3 1
    have k : ∀ a ∈ T 0, ∀ b ∈ T 1, (a ≠ 0 ∧ a ≠ 2 ∧ a ≠ 4) → (b ≠ 0 ∧ b ≠ 2 ∧ b ≠ 4) → G.Adj a b := by decide +kernel
    exact S1 a aS b bS (k a ha b hb (D a aS) (D b bS))

/-- **Discarding must be the same for all occurrences of a vertex.**  Two triangles {0,1,2}, {0,3,4} without any other edge; the contexts {0} and
{3} (0 is discarded in the second one only).  The bases meet, so the picks 0 and 3 are allowed, but they are joined. -/
theorem same_everywhere : let G := gr (n := 5) [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)]
    let T : Fin 2 → Finset (Fin 5) := ![{0, 1, 2}, {0, 3, 4}]
    let C : Fin 2 → Set (Fin 5) := ![{0}, {3}]
    (∀ i, G.IsClique (T i)) ∧ Separate G T ∧ (∀ i, ∀ a ∈ C i, a ∈ T i) ∧ NoOddRing C ∧
      (∃ f : Fin 2 → Fin 5, (∀ i, f i ∈ C i) ∧ ∀ i j, Disjoint (T i) (T j) → ¬G.Adj (f i) (f j)) ∧
      ¬∃ S, Free G S ∧ ∀ i, ∃ a ∈ C i, a ∈ S := by
  intro G T C
  have cl : ∀ i, ∀ a ∈ T i, ∀ b ∈ T i, a ≠ b → G.Adj a b := by decide +kernel
  refine ⟨fun i a ha b hb => cl i a ha b hb, by unfold Separate; decide +kernel, ?_, noOddRing_two _, ⟨![0, 3], ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [C, T]
  · intro i; fin_cases i <;> simp [C]
  · have h : ∀ i j, Disjoint (T i) (T j) → ¬G.Adj ((![0, 3] : Fin 2 → Fin 5) i) ((![0, 3] : Fin 2 → Fin 5) j) := by decide +kernel
    exact h
  · rintro ⟨S, S1, S2⟩
    obtain ⟨a, ha, aS⟩ := S2 0
    obtain ⟨b, hb, bS⟩ := S2 1
    obtain rfl : a = 0 := ha
    obtain rfl : b = 3 := hb
    exact S1 _ aS _ bS (by decide +kernel)

/-! ### Real rays: Conway and Kochen -/

section
variable (l : List (Tri 31 × Fin 31))

/-- The pick in a base, from a list of bases with picks. -/
def rep (A : Finset (Fin 31)) : Fin 31 := ((l.find? fun q => decide (fs q.1 = A)).map (·.2)).getD 0

/-- What the kernel checks: the picks avoid all contacts when `v` is prescribed. -/
def good (v : Fin 31) : Bool :=
  (l.all fun q => decide (rep l (fs q.1) = q.2)) && (l.all fun q => (mem q.1).contains q.2 && !decide (dot (z v) (z q.2) = 0)) &&
    l.all fun q => l.all fun r => !con z q r

theorem avoids {v : Fin 31} (h : good l v = true) :
    AvoidsAll (ry z) v (Ts (l.map (·.1))) (slotContact (ry z)) (rep l) := by
  simp only [good, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have ex : ∀ t ∈ Ts (l.map (·.1)), ∃ q ∈ l, fs q.1 = t ∧ rep l t = q.2 := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := mem_Ts.1 ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
    exact ⟨q, hq, rfl, h1 q hq⟩
  constructor
  · intro t ht
    obtain ⟨q, hq, rfl, e⟩ := ex t ht
    rw [e]
    refine ⟨mem_fs.2 (by simpa using (h2 q hq).1), fun h0 => (h2 q hq).2 ?_⟩
    unfold ry at h0; rw [inner_vec] at h0; exact_mod_cast h0
  · intro s hs t ht hc
    obtain ⟨q, hq, rfl, e⟩ := ex s hs
    obtain ⟨r, hr, rfl, e'⟩ := ex t ht
    rw [e, e'] at hc
    have hq' : q.2 ∈ fs q.1 := mem_fs.2 (by simpa using (h2 q hq).1)
    have hr' : r.2 ∈ fs r.1 := mem_fs.2 (by simpa using (h2 r hr).1)
    have := (con_iff z).2 ⟨hc.1, fun e => Finset.disjoint_left.1 hc.1 hq' (e ▸ hr'), hc.2⟩
    rw [h3 q hq r hr] at this; exact absurd this (by simp)

end

/-- The bases that miss the ray 2 = (0,1,-1), with a pick in each. -/
def pick2 : List (Tri 31 × Fin 31) :=
  [((0, 3, 15), 0), ((0, 10, 20), 20), ((0, 24, 27), 24), ((1, 7, 15), 1), ((10, 18, 21), 18), ((3, 13, 30), 13), ((3, 14, 16), 3),
   ((3, 17, 29), 17), ((4, 19, 28), 19), ((10, 19, 22), 19), ((5, 6, 15), 6), ((8, 11, 20), 11), ((11, 14, 25), 14), ((9, 12, 20), 12),
   ((9, 16, 23), 23)]

set_option maxRecDepth 100000 in
/-- **The condition on odd rings is needed for real rays, with a ray prescribed.** -/
theorem ck_prescribed : Cutting.IsRays (ry z) ∧ (∀ t ∈ Ts (pick2.map (·.1)), Exchange.IsBase (ry z) t ∧ 2 ∉ t) ∧
    Cutting.Forces (ry z) (Ts (pick2.map (·.1)) : Set (Finset (Fin 31))) 2 ∧
    ∃ f, AvoidsAll (ry z) 2 (Ts (pick2.map (·.1))) (slotContact (ry z)) f := by
  refine ⟨⟨ck_isKS.ne_zero, ck_isKS.not_parallel⟩, fun t ht => ⟨bases_ok z (by decide +kernel) t ht, ?_⟩, ?_, _, avoids pick2 (by decide +kernel)⟩
  · obtain ⟨s, hs, rfl⟩ := mem_Ts.1 ht
    have : ((pick2.map (·.1)).all fun s => decide (2 ∉ mem s)) = true := by decide +kernel
    exact fun h => of_decide_eq_true (List.all_eq_true.1 this s hs) (mem_fs.1 h)
  · intro c hc h2
    obtain ⟨t, ht, a, b, d⟩ := fails_sound (c := c)
      (fun v hv u hu ne h => hc v hv u hu ne (by unfold ry; rw [inner_vec]; exact_mod_cast h)) (pick2.map (·.1)) [2] (by decide +kernel)
      (fun i hi => by rw [List.mem_singleton.1 hi]; exact h2)
    refine ⟨fs t, mem_Ts.2 ⟨t, ht, rfl⟩, fun v hv => ?_⟩
    simp only [fs, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption

/-- So more than two of these contexts are full. -/
theorem ck_full : 2 < (Ts (pick2.map (·.1)) \ ActivePairs.pairs (ry z) 2 (Ts (pick2.map (·.1)))).card := by
  obtain ⟨h1, h2, h3, h4⟩ := ck_prescribed
  by_contra h
  exact (forces_iff_slots h1 h2 (by omega)).1 h3 h4

/-- Twelve of the bases that miss the ray 0 = (0,0,1), with a pick in each; only {2,21,26} and {4,19,28} are full. -/
def pick0 : List (Tri 31 × Fin 31) :=
  [((1, 7, 15), 1), ((2, 4, 15), 2), ((2, 21, 26), 2), ((10, 18, 21), 18), ((3, 13, 30), 13), ((3, 14, 16), 14), ((3, 17, 29), 17),
   ((4, 19, 28), 19), ((10, 19, 22), 19), ((5, 6, 15), 5), ((8, 11, 20), 8), ((9, 12, 20), 12)]

set_option maxRecDepth 100000 in
/-- **The hypotheses of `forces_iff_slots` can be met**: twelve bases, at most two of them full; so the ray 0 can be 1 with these bases. -/
theorem met : (Ts (pick0.map (·.1)) \ ActivePairs.pairs (ry z) 0 (Ts (pick0.map (·.1)))).card ≤ 2 ∧
    ¬Cutting.Forces (ry z) (Ts (pick0.map (·.1)) : Set (Finset (Fin 31))) 0 := by
  have h2 : (Ts (pick0.map (·.1)) \ ActivePairs.pairs (ry z) 0 (Ts (pick0.map (·.1)))).card ≤ 2 := by
    refine (Finset.card_le_card (t := {fs (2, 21, 26), fs (4, 19, 28)}) fun t ht => ?_).trans Finset.card_le_two
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.1 ht
    obtain ⟨s, hs, rfl⟩ := mem_Ts.1 h
    have k : ((pick0.map (·.1)).all fun s => decide (s = (2, 21, 26) ∨ s = (4, 19, 28) ∨ ∃ a ∈ mem s, dot (z 0) (z a) = 0)) = true := by decide +kernel
    rcases of_decide_eq_true (List.all_eq_true.1 k s hs) with rfl | rfl | ⟨a, ha, h0⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · refine absurd ?_ hn
      unfold ActivePairs.pairs
      classical
      exact Finset.mem_filter.2 ⟨h, a, mem_fs.2 ha, by unfold ry; rw [inner_vec]; exact_mod_cast h0⟩
  refine ⟨h2, fun h => (forces_iff_slots (x := ry z) ⟨ck_isKS.ne_zero, ck_isKS.not_parallel⟩ (fun t ht => ⟨bases_ok z (by decide +kernel) t ht, ?_⟩) h2).1 h
    ⟨_, avoids pick0 (by decide +kernel)⟩⟩
  obtain ⟨s, hs, rfl⟩ := mem_Ts.1 ht
  have : ((pick0.map (·.1)).all fun s => decide (0 ∉ mem s)) = true := by decide +kernel
  exact fun h => of_decide_eq_true (List.all_eq_true.1 this s hs) (mem_fs.1 h)

end SplitSlots.Examples
