import ParityBlocks.Main

/-!
# Controls

* `family_ten`, `family_first`: the hypotheses `CompleteButPrism` and `Complete 10 2 2` speak about families that exist, so they say something; `not_complete`: with the empty list the second is false.
* `sharp25`: `noPair24` fails for 25 rays.  `sharp17`, `sharp18`: nongeometric boundaries exist on 17 and 18 rays.  `geometric_example`: some boundaries of size four are geometric.
* `generic`: for most parameters the rays 0 and 3 are not at a right angle, for one they are.
-/

open scoped InnerProductSpace
open TriangleRules Finset PathSigns ListedSigns
open SevenAndThree (RealRays)
open EvenBases (mult used mem_used)

namespace ParityBlocks.Examples

theorem frame_near {n : ℕ} {l : List (List (Fin n))} {v w : Fin n} : (frameGraph (fam l)).Adj v w ↔ near l v w = true := by
  rw [near, Bool.and_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨h, t, ht, a, b⟩; obtain ⟨s, hs, rfl⟩ := mem_fam.1 ht
    exact ⟨by simpa using h, s, hs, by rw [List.mem_toFinset] at a b; simpa using ⟨a, b⟩⟩
  · rintro ⟨h, s, hs, k⟩
    rw [Bool.and_eq_true] at k
    exact ⟨by simpa using h, _, mem_fam.2 ⟨s, hs, rfl⟩, by simpa using k.1, by simpa using k.2⟩

/-- A family from a list, everything by computation. -/
theorem family_list {n t b p : ℕ} (l : List (List (Fin n))) (B : Finset (Fin n)) (three : ∀ s ∈ l, s.toFinset.card = 3) (c : (fam l).card = t) (hB : ∀ v, v ∈ B ↔ Odd (mult (fam l) v)) (cb : B.card = b)
    (m : ∀ v, (v ∈ B → mult (fam l) v = 1 ∨ mult (fam l) v = 3) ∧ (v ∉ B → mult (fam l) v = 2)) (cp : (B.filter fun v => mult (fam l) v = 1).card = p)
    (sep : ∀ v ∈ B, ∀ w ∈ B, near l v w = false ∧ (v ≠ w → ∀ u, ¬(near l v u = true ∧ near l w u = true)))
    (sq : ∀ a b : Fin n, a ≠ b → ((List.finRange n).filter fun c => near l a c && near l b c).length ≤ 1) : Family t b p (fam l) := by
  have e : boundary (fam l) = B := by ext v; rw [mem_boundary, hB]
  refine ⟨fun s hs => by obtain ⟨r, hr, rfl⟩ := mem_fam.1 hs; exact three r hr, c, by rw [e, cb], fun v hv => (m v).1 (e ▸ hv), by rw [e, cp], fun v _ hv => (m v).2 (e ▸ hv), fun v hv w hw k => ?_, fun v hv w hw vw u k => ?_, fun a b c d ab cd k => cd ?_⟩
  · rw [e] at hv hw; have := (sep v hv w hw).1; rw [frame_near.1 k] at this; exact absurd this (by decide)
  · rw [e] at hv hw; exact (sep v hv w hw).2 vw u ⟨frame_near.1 k.1, frame_near.1 k.2⟩
  · have hc : c ∈ (List.finRange n).filter fun c => near l a c && near l b c := by simp [frame_near.1 k.1, frame_near.1 k.2.1]
    have hd : d ∈ (List.finRange n).filter fun c => near l a c && near l b c := by simp [frame_near.1 k.2.2.1, frame_near.1 k.2.2.2]
    have := sq a b ab
    generalize (List.finRange n).filter (fun c => near l a c && near l b c) = L at *
    match L, this with
    | [z], _ => rw [List.mem_singleton] at hc hd; rw [hc, hd]
    | [], _ => exact absurd hc List.not_mem_nil

set_option maxRecDepth 100000

/-- The prism is of the kind listed in `CompleteButPrism`. -/
theorem family_ten : Family 10 4 4 (fam ten) := family_list ten {0, 1, 2, 3} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The bases of the graph in `pair16`. -/
def first : List (List (Fin 16)) := [[0, 2, 3], [1, 12, 14], [2, 4, 5], [3, 6, 7], [4, 8, 9], [5, 10, 11], [6, 8, 15], [7, 10, 13], [9, 12, 13], [11, 14, 15]]
theorem family_first : Family 10 2 2 (fam first) := family_list first {0, 1} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The empty list is not complete.** -/
theorem not_complete : ¬Complete 10 2 2 16 20 [] := fun h => by
  obtain ⟨l, hl, -⟩ := h _ _ family_first; exact List.not_mem_nil hl

/-- **24 is sharp.** -/
theorem sharp25 : ∃ (x : Fin 25 → E) (T : Finset (Finset (Fin 25))), RealRays x ∧ Bases x T ∧ (used T).card ≤ 25 ∧ (boundary T).card = 2 :=
  ⟨rays25, fam sixteen, real25, fun t ht => (clique_iff table25 adj25 t).2 ht, (card_le_univ _).trans (by simp), by rw [boundary_sixteen]; decide⟩

/-- Both kinds of parameters occur. -/
theorem generic : (∃ a b, Curve a b ∧ P (b ^ 2) ≠ 0) ∧ ∃ a b, Curve a b ∧ P (b ^ 2) = 0 := by
  refine ⟨⟨√(5 / 11), 1 / 2, ⟨Real.sqrt_pos.2 (by norm_num), by norm_num, by norm_num, by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩, by norm_num [P]⟩, special⟩

/-- **17 and 18 are sharp.**  Nothing is assumed. -/
theorem sharp17 : ∃ x : Fin 17 → E, RealRays x ∧ Exceptional x univ 4 (fam ten) := by
  obtain ⟨a, b, c, -⟩ := special
  have h := (model_seeded c).toPlaced
  exact ⟨_, h.rays, ten_exceptional h⟩
theorem sharp18 : ∃ x : Fin 18 → E, RealRays x ∧ Exceptional x univ 3 (fam eleven) := by
  obtain ⟨x, h⟩ := eighteen.1
  exact ⟨x, h.rays, eleven_exceptional h⟩

/-- A geometric boundary of size four: the bases `0 4 5` and `4 6 16`. -/
theorem geometric_example {y : Fin 17 → E} (hy : Placed ten y) : Geometric y univ {0, 5, 6, 16} :=
  Or.inr ⟨{0, 4, 5}, {4, 6, 16}, (clique10 hy _).2 (mem_fam.2 ⟨[0, 4, 5], by decide, by decide⟩), (clique10 hy _).2 (mem_fam.2 ⟨[4, 6, 16], by decide, by decide⟩), subset_univ _, subset_univ _, by decide, by decide⟩

end ParityBlocks.Examples
