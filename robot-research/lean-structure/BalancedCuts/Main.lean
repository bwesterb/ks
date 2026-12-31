import BalancedCuts.Count

/-! # Right angles across a balanced cut: main theorems (math-model 084c, 084d)

`I : Inputs` or `I : CutInputs` are the computer results used (`Statement.lean`).  The four-mark theorem is in `Marks.lean`; the cases of one, two and three crossing bases are `one_base`, `two_bases`,
`three_bases` in the files `One.lean`, `Two.lean`, `Three.lean`. -/

open TriangleRules BowTies
open scoped Classical

namespace BalancedCuts

variable {V : Type} {x : V → E} {A B : Finset V}

/-! ### 084c -/

/-- **Any nine crossing right angles can be respected** (084c, the stronger form).  Two disjoint sides of at most 16 rays, at most 31 together; `R`: at most nine right angles from `A` to `B` that form no
triangle with right angles inside the sides.  Then some KS colourings of `A` and of `B` select no two rays of a pair in `R`.  Other crossing right angles and bases may exist; they are ignored. -/
theorem nine_pairs (I : Inputs) (hx : IsRays x) (hd : Disjoint A B) (cA : A.card ≤ 16) (cB : B.card ≤ 16) (cAB : A.card + B.card ≤ 31) (R : Finset (V × V)) (hR : ∀ e ∈ R, e.1 ∈ A ∧ e.2 ∈ B ∧ Orth x e.1 e.2)
    (h9 : R.card ≤ 9) (hl : ∀ e ∈ R, ∀ e' ∈ R, e.2 = e'.2 → ¬Orth x e.1 e'.1) (hr : ∀ e ∈ R, ∀ e' ∈ R, e.1 = e'.1 → ¬Orth x e.2 e'.2) :
    ∃ c d, IsColouring x A c ∧ IsColouring x B d ∧ ∀ e ∈ R, ¬(e.1 ∈ c ∧ e.2 ∈ d) :=
  nine_aux (zero20 I.searches) I.three I.nine hx _ A B R rfl hd cA cB cAB hR h9 hl hr

/-- **At least ten crossing right angles if no base crosses** (084c). -/
theorem ten_across (I : Inputs) (hx : IsRays x) (hd : Disjoint A B) (cA : A.card ≤ 16) (cB : B.card ≤ 16) (cAB : A.card + B.card ≤ 31) (hU : ∀ c, ¬IsColouring x (A ∪ B : Finset V) c)
    (h0 : crossingBases x A B = ∅) : 10 ≤ (crossings x A B).card := by
  by_contra h
  have mc : ∀ e ∈ crossings x A B, e.1 ∈ A ∧ e.2 ∈ B ∧ Orth x e.1 e.2 := fun e he => by
    simp only [crossings, Finset.mem_filter, Finset.mem_product] at he
    exact ⟨he.1.1, he.1.2, he.2⟩
  have no : ∀ {a b c}, Base x a b c → ¬Alone A B a b c := fun T s => Finset.notMem_empty _ (h0 ▸ triple_mem hx T s)
  obtain ⟨c, d, hc, hd', h1⟩ := nine_pairs I hx hd cA cB cAB (crossings x A B) mc (by omega) (fun e he e' he' k o => by
      obtain ⟨a1, a2, a3⟩ := mc e he
      obtain ⟨b1, b2, b3⟩ := mc e' he'
      exact no ⟨orth_symm a3, by rw [k]; exact orth_symm b3, o⟩ (Or.inr ⟨a2, a1, b1⟩)) (fun e he e' he' k o => by
      obtain ⟨a1, a2, a3⟩ := mc e he
      obtain ⟨b1, b2, b3⟩ := mc e' he'
      exact no ⟨a3, by rw [k]; exact b3, o⟩ (Or.inl ⟨a1, a2, b2⟩))
  have cr : ∀ {a b}, a ∈ c → b ∈ d → ¬Orth x a b := fun {a b} ha hb o => h1 (a, b) (by simp only [crossings, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hc.subset ha, hd'.subset hb⟩, o⟩) ⟨ha, hb⟩
  refine hU (c ∪ d) (mkCol ?_ ?_ fun a ha b hb e he T => ?_)
  · rintro v (h | h)
    exacts [Finset.mem_union_left _ (hc.subset h), Finset.mem_union_right _ (hd'.subset h)]
  · rintro a (ha | ha) b (hb | hb) o
    exacts [apart hx hc ha hb o, cr ha hb o, cr hb ha (orth_symm o), apart hx hd' ha hb o]
  · rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb <;> rcases Finset.mem_union.1 he with he | he
    · exact (meet hc ha hb he T).imp Or.inl fun k => k.imp Or.inl Or.inl
    · exact absurd (Or.inr ⟨he, ha, hb⟩) (no T.swap.rot)
    · exact absurd (Or.inr ⟨hb, ha, he⟩) (no T.rot)
    · exact absurd (Or.inl ⟨ha, hb, he⟩) (no T)
    · exact absurd (Or.inr ⟨ha, hb, he⟩) (no T)
    · exact absurd (Or.inl ⟨hb, ha, he⟩) (no T.rot)
    · exact absurd (Or.inl ⟨he, ha, hb⟩) (no T.swap.rot)
    · exact (meet hd' ha hb he T).imp Or.inr fun k => k.imp Or.inr Or.inr

/-! ### 084d -/

/-- The numbers of the table for a critical system. -/
theorem critical_table (I : CutInputs) (h : Setup x A B) : ((crossingBases x A B).card = 0 → 10 ≤ (crossings x A B).card) ∧ ((crossingBases x A B).card = 1 → 8 ≤ (crossings x A B).card) ∧
    ((crossingBases x A B).card = 2 → 7 ≤ (crossings x A B).card) ∧ ((crossingBases x A B).card = 3 → 7 ≤ (crossings x A B).card) := by
  have hc := crossings_card h.rays h.disj
  refine ⟨fun k => ten_across I.toInputs h.rays h.disj h.cA h.cB h.sum h.uncol (Finset.card_eq_zero.1 k), fun k => ?_, fun k => ?_, fun k => ?_⟩
  all_goals obtain ⟨p, y, z, F⟩ := exists_fan h.rays h.disj k
  · have := one_base I h F; omega
  · have := two_bases I h F; omega
  · obtain ⟨a, ha, b, hb, e⟩ := three_bases I h F
    have := Finset.card_pos.2 ⟨_, mem_extras.2 ⟨ha, hb, e⟩⟩
    omega

/-- **The table of 084d.**  Two disjoint sides of at most 16 rays, at most 31 together, without a common KS colouring; `k` bases cross.  The crossing right angles are the extras and two for each crossing
base; there are at least 10, 6, 3, 1 extras for `k = 0, 1, 2, 3`; and always **at least seven crossing right angles**. -/
theorem table (I : CutInputs) (hx : IsRays x) (hd : Disjoint A B) (cA : A.card ≤ 16) (cB : B.card ≤ 16) (cAB : A.card + B.card ≤ 31) (hU : ∀ c, ¬IsColouring x (A ∪ B : Finset V) c) :
    (crossings x A B).card = (extras x A B).card + 2 * (crossingBases x A B).card ∧ ((crossingBases x A B).card = 0 → 10 ≤ (extras x A B).card) ∧ ((crossingBases x A B).card = 1 → 6 ≤ (extras x A B).card) ∧
    ((crossingBases x A B).card = 2 → 3 ≤ (extras x A B).card) ∧ ((crossingBases x A B).card = 3 → 1 ≤ (extras x A B).card) ∧ 7 ≤ (crossings x A B).card := by
  have hc := crossings_card hx hd
  obtain ⟨A', hA, B', hB, h⟩ := exists_setup hx hd cA cB cAB hU
  have h1 := Finset.card_le_card (crossings_mono (x := x) hA hB)
  have h2 := Finset.card_le_card (crossingBases_mono (x := x) hA hB)
  have h3 := critical_table I h
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- A Kochen–Specker system has no KS colouring of all rays. -/
theorem ks_uncol [Fintype V] (h : IsKS x) (S : Finset V) (c : Set V) : ¬IsColouring x (S ∪ Sᶜ : Finset V) c := fun hc => by
  have hx : IsRays x := ⟨h.ne_zero, h.not_parallel⟩
  have m : ∀ v, v ∈ S ∪ Sᶜ := fun v => by rw [Finset.union_compl]; exact Finset.mem_univ v
  obtain ⟨u, v, w, -, -, -, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable c fun a ha b hb _ o => apart hx hc ha hb o
  exact (meet hc (m u) (m v) (m w) ⟨o1, o2, o3⟩).elim n1 fun k => k.elim n2 n3

/-- **Seven right angles across every balanced cut.**  A Kochen–Specker system `x` of at most 31 rays, cut into `S` and the rest with at most 16 rays in each part: at least seven right angles cross. -/
theorem seven_across [Fintype V] (I : CutInputs) (h : IsKS x) (h31 : Fintype.card V ≤ 31) (S : Finset V) (c1 : S.card ≤ 16) (c2 : Sᶜ.card ≤ 16) : 7 ≤ (crossings x S Sᶜ).card := by
  have := Finset.card_add_card_compl S
  exact (table I ⟨h.ne_zero, h.not_parallel⟩ disjoint_compl_right c1 c2 (by omega) (ks_uncol h S)).2.2.2.2.2

/-- **Ten if no base crosses.** -/
theorem ten_across_ks [Fintype V] (I : Inputs) (h : IsKS x) (h31 : Fintype.card V ≤ 31) (S : Finset V) (c1 : S.card ≤ 16) (c2 : Sᶜ.card ≤ 16) (h0 : crossingBases x S Sᶜ = ∅) :
    10 ≤ (crossings x S Sᶜ).card := by
  have := Finset.card_add_card_compl S
  exact ten_across I ⟨h.ne_zero, h.not_parallel⟩ disjoint_compl_right c1 c2 (by omega) (ks_uncol h S) h0

end BalancedCuts
