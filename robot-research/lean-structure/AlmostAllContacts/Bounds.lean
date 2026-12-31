import AlmostAllContacts.GraphNine
import SevenFrames.Main

/-!
# From excluded graphs of missing contacts to bounds on the number of contacts

`missing e` is the graph of the pairs of bases without contact.  `NoFamily n H` says that `missing` is never the list `H`.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open TwoMoreLines (DisjointBases contacts ContactBound)

namespace AlmostAllContacts

variable {n : ℕ}

lemma Contact.symm {e : Fin n → Fin 3 → E} {i j : Fin n} (h : Contact e i j) : Contact e j i := by
  obtain ⟨a, b, h⟩ := h; exact ⟨b, a, by rw [real_inner_comm]; exact h⟩

/-- The graph of the pairs without contact. -/
def missing (e : Fin n → Fin 3 → E) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ¬Contact e i j
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun c => h.2 c.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Part of a family. -/
theorem sub_family {e : Fin n → Fin 3 → E} (h : DisjointBases e) {k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f) :
    DisjointBases fun i => e (f i) :=
  ⟨fun _ => h.ne_zero _, fun _ => h.base _, fun _ _ hij => h.disjoint _ _ fun e => hij (hf e),
    fun _ _ _ hij hik hjk => h.noTriangle _ _ _ (fun e => hij (hf e)) (fun e => hik (hf e)) fun e => hjk (hf e)⟩

theorem not_has {e : Fin n → Fin 3 → E} (h : DisjointBases e) {k : ℕ} {H : List (ℕ × ℕ)} (hN : NoFamily k H) :
    ¬Has (missing e) k H := by
  rintro ⟨f, hf, h1⟩
  refine hN _ (sub_family h f hf) fun i j hij => ?_
  rw [← h1 i j hij]
  exact ⟨fun c => ⟨fun e => hij (hf e), c⟩, fun c => c.2⟩

/-- Contacts and missing contacts are different pairs. -/
theorem contacts_add_m (e : Fin n → Fin 3 → E) : contacts e + m (missing e) univ ≤ n.choose 2 := by
  classical
  set C := (univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ ∃ a b, ⟪e p.1 a, e p.2 b⟫_ℝ = 0 with hC
  have h0 : contacts e = C.card := by rw [hC]; unfold contacts; congr
  have h1 : (C.image fun p => s(p.1, p.2)).card = C.card := by
    refine card_image_of_injOn ?_
    intro p hp q hq h
    simp only [hC, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    rcases Sym2.eq_iff.1 h with h | h
    · exact Prod.ext h.1 h.2
    · have := hp.1; rw [h.1, h.2] at this; exact absurd this (lt_asymm hq.1)
  rw [h0, ← h1]
  unfold m
  rw [← card_union_of_disjoint]
  · have h2 := Sym2.card_image_offDiag (univ : Finset (Fin n))
    rw [card_univ, Fintype.card_fin] at h2
    rw [← h2]
    refine card_le_card fun z hz => ?_
    rcases mem_union.1 hz with hz | hz
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
      exact mem_image.2 ⟨p, by simp [(mem_filter.1 hp).2.1.ne], rfl⟩
    · obtain ⟨-, h3⟩ := mem_filter.1 hz
      induction z using Sym2.ind with
      | _ a b => exact mem_image.2 ⟨(a, b), by simp [(SimpleGraph.mem_edgeSet _ |>.1 h3).ne], rfl⟩
  · rw [disjoint_left]
    intro z hz h3
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    exact ((SimpleGraph.mem_edgeSet _).1 (mem_filter.1 h3).2).2 (mem_filter.1 hp).2.2

/-! ### The theorem on seven bases -/

theorem noFamily_seven : NoFamily 7 [] := by
  intro e h h1
  refine SevenFrames.sevenApart e (fun i => ⟨h.ne_zero i, h.base i⟩) ?_ ?_ ?_
  · intro i j hij a b ⟨r, hr⟩
    exact h.disjoint j i hij.symm b a r hr
  · intro i j hij
    by_contra hc
    exact absurd ((h1 i j hij).1 hc) (by simp [InList])
  · intro i j k hij hik hjk a b c hh
    have ne : ∀ i j, SevenFrames.Apart (e i) (e j) → i ≠ j := by
      rintro i j hA rfl
      exact hA 0 0 ⟨1, by rw [one_smul]⟩
    exact h.noTriangle i j k (ne _ _ hij) (ne _ _ hik) (ne _ _ hjk) a b c hh

/-! ### Eight bases -/

theorem eight_bound (h : NoFamily 8 twoOfEight) : ContactBound 8 25 := by
  intro e he
  have h1 := contacts_add_m e
  have h2 := eight_ge ⟨not_has he noFamily_seven, not_has he h⟩ (S := univ) (by simp)
  have h3 : Nat.choose 8 2 = 28 := by decide
  omega

theorem eight_theorem (h : NoFamily 8 twoOfEight) (ha : NoFamily 8 pathAndEdge) (hb : NoFamily 8 path4) (hc : NoFamily 8 triangle) :
    EightTheorem := by
  refine ⟨eight_bound h, fun e he h25 i j k hij hik hjk hn => ?_⟩
  by_contra hn'
  have h1 := contacts_add_m e
  have h3 : Nat.choose 8 2 = 28 := by decide
  exact eight_matching (S := univ) (b := i) ⟨⟨not_has he noFamily_seven, not_has he h⟩, not_has he ha, not_has he hb, not_has he hc⟩ (by simp)
    (by omega) hjk ⟨mem_univ _, mem_univ _, ⟨hij.symm, fun c => hn c.symm⟩⟩ ⟨mem_univ _, mem_univ _, ⟨hik.symm, fun c => hn' c.symm⟩⟩

/-! ### Averaging -/

/-- If every `k` of `k + 1` bases have at most `N` contacts, then `(k - 1)` times the number of contacts is at most `(k + 1) N`: every contact
survives when one of the `k - 1` bases that are not in it is left out. -/
theorem drop_sum {k N : ℕ} {e : Fin (k + 1) → Fin 3 → E} (he : DisjointBases e) (hN : ∀ v : Fin (k + 1), contacts (fun i => e (v.succAbove i)) ≤ N) :
    (k - 1) * contacts e ≤ (k + 1) * N := by
  classical
  set C := (univ : Finset (Fin (k + 1) × Fin (k + 1))).filter fun p => p.1 < p.2 ∧ ∃ a b, ⟪e p.1 a, e p.2 b⟫_ℝ = 0 with hC
  have h0 : contacts e = C.card := by rw [hC]; unfold contacts; congr
  have h1 : ∀ v : Fin (k + 1), (C.filter fun p => v ≠ p.1 ∧ v ≠ p.2).card ≤ N := by
    intro v
    refine le_trans ?_ (hN v)
    unfold contacts
    refine card_le_card_of_surjOn (fun p => (v.succAbove p.1, v.succAbove p.2)) ?_
    rintro ⟨a, b⟩ hp
    simp only [hC, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨hab, hc⟩, h2, h3⟩ := hp
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq h2.symm
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq h3.symm
    exact ⟨(a', b'), by simpa using ⟨(Fin.succAbove_lt_succAbove_iff).1 hab, hc⟩, rfl⟩
  have h2 : ∑ v : Fin (k + 1), (C.filter fun p => v ≠ p.1 ∧ v ≠ p.2).card = C.card * (k - 1) := by
    simp only [card_filter]
    rw [sum_comm, card_eq_sum_ones, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    have hne : p.1 ≠ p.2 := (mem_filter.1 hp).2.1.ne
    rw [← card_filter]
    have : (univ.filter fun v : Fin (k + 1) => v ≠ p.1 ∧ v ≠ p.2) = (univ.erase p.1).erase p.2 := by
      ext v; simp [and_comm]
    rw [this, card_erase_of_mem (by simp [hne.symm]), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  have h3 : ∑ v : Fin (k + 1), (C.filter fun p => v ≠ p.1 ∧ v ≠ p.2).card ≤ (k + 1) * N := by
    refine (sum_le_sum fun v _ => h1 v).trans ?_
    simp
  rw [h2, ← h0] at h3
  rwa [mul_comm]

/-- **From `k` to `k + 1` bases by averaging.** -/
theorem step {k N M : ℕ} (h : ContactBound k N) (hM : (k + 1) * N < (k - 1) * (M + 1)) : ContactBound (k + 1) M := by
  intro e he
  by_contra hlt
  rw [not_le] at hlt
  have h1 := drop_sum he fun v => h _ (sub_family he v.succAbove Fin.succAbove_right_injective)
  have h2 : (k - 1) * (M + 1) ≤ (k - 1) * contacts e := Nat.mul_le_mul_left _ hlt
  omega

/-! ### Nine and ten bases -/

/-- What needs no new search: 20, 26, 33 and 41 contacts for seven, eight, nine and ten bases. -/
theorem free_seven : ContactBound 7 20 := by
  intro e he
  have h1 := contacts_add_m e
  obtain ⟨u, v, -, -, huv⟩ := seven (not_has he noFamily_seven) (S := univ) (by simp)
  have h2 := (le_m (G := missing e) (S := univ) [(u, v)] (by simpa [Ed] using huv) (by simp)).1
  have h3 : Nat.choose 7 2 = 21 := by decide
  simp only [List.length_singleton] at h2
  omega

theorem free_eight : ContactBound 8 26 := step free_seven (by norm_num)
theorem free_nine : ContactBound 9 33 := step free_eight (by norm_num)
theorem free_ten : ContactBound 10 41 := step free_nine (by norm_num)

/-- **`ContactBound 9 32` from one excluded graph on eight bases.** -/
theorem nine_bound_32 (h : NoFamily 8 twoOfEight) : ContactBound 9 32 := step (eight_bound h) (by norm_num)

theorem nine_theorem (h : NoFamily 8 twoOfEight) (ha : NoFamily 8 pathAndEdge) (hb : NoFamily 8 path4) (hc : NoFamily 8 triangle) :
    NineTheorem := by
  refine ⟨nine_bound_32 h, fun e he h32 i j k hij hik hjk hn => ?_⟩
  by_contra hn'
  have h1 := contacts_add_m e
  have h3 : Nat.choose 9 2 = 36 := by decide
  exact (nine_four ⟨⟨not_has he noFamily_seven, not_has he h⟩, not_has he ha, not_has he hb, not_has he hc⟩ (by simp)).2 (by omega)
    j i k hjk ⟨hij.symm, fun c => hn c.symm⟩ ⟨hik.symm, fun c => hn' c.symm⟩

end AlmostAllContacts
