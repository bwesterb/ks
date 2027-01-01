import FiveShared.Three

/-!
# At least five common rays in every balanced separator (math-model 057zzbj)

READ THIS.  Everything by hand of sections 1, 2 and 3 of the text, and both consequences; `Inputs` (in `Statement.lean`) names what is used and not proved.

* `atMostFour`: two sides of at most eighteen rays, at most 31 together, with at most four common rays: some colourings agree on the common rays.  Right angles and bases are imposed within the sides only.
* `separator`: in a Kochen–Specker system of at most 31 rays two sides of at most eighteen rays without right angles between the exclusive parts have at least five common rays; with 31 rays both sides have eighteen and exactly five are common.
* `expansion`: a group of `n - 18` to fourteen rays of a Kochen–Specker system of `n ≤ 31` rays has at least five neighbours outside.
* `twoGroups`: two disjoint groups of at least `n - 18` rays without a right angle between them leave at least five rays outside both.
* `reduction`: sections 1 to 3: a pair of sides without agreement which agrees after taking away any one ray is, with four marks, in the list `FourListed` of the program; the search is the hypothesis that this list is empty.
-/

open TriangleRules BowTies BalancedCuts

namespace FiveShared

/-- **Sections 1 to 3.** -/
theorem reduction (I : Inputs) {V : Type} [DecidableEq V] {x : V → E} {A B : Finset V} (h : Least x A B) (f : Fits A B) (h4 : (A ∩ B).card = 4) : FourListed x A B := fourListed I h f h4

/-- Two sides that agree and cover a Kochen–Specker system have a right angle between the exclusive parts. -/
theorem not_agree {V : Type} [Fintype V] [DecidableEq V] {x : V → E} (h : IsKS x) {A B : Finset V} (hU : ∀ v, v ∈ A ∨ v ∈ B) (ho : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬Orth x a b) : ¬Agree x A B := by
  rintro ⟨c, d, hc, hd, e⟩
  have hx : IsRays x := ⟨h.ne_zero, h.not_parallel⟩
  have cross : ∀ a ∈ c, ∀ b ∈ d, ¬Orth x a b := fun a ha b hb o => by
    have aA := hc.subset ha
    have bB := hd.subset hb
    by_cases aB : a ∈ B
    · exact BalancedCuts.apart hx hd ((e a aA aB).1 ha) hb o
    by_cases bA : b ∈ A
    · exact BalancedCuts.apart hx hc ha ((e b bA bB).2 hb) o
    exact ho a aA aB b bB bA o
  obtain ⟨u, v, w, -, -, -, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable (c ∪ d) fun a ha b hb _ o => by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    exacts [BalancedCuts.apart hx hc ha hb o, cross a ha b hb o, cross b hb a ha (orth_symm o), BalancedCuts.apart hx hd ha hb o]
  have near : ∀ {a b : V}, Orth x a b → a ∉ B → b ∈ A := fun {a b} o n => by
    by_contra k
    exact ho a ((hU a).resolve_right n) n b ((hU b).resolve_left k) k o
  have inA : u ∈ A → v ∈ A → w ∈ A → False := fun a1 a2 a3 => (meet hc a1 a2 a3 ⟨o1, o2, o3⟩).elim (fun k => n1 (Or.inl k)) fun k => k.elim (fun k => n2 (Or.inl k)) fun k => n3 (Or.inl k)
  by_cases b1 : u ∈ B
  · by_cases b2 : v ∈ B
    · by_cases b3 : w ∈ B
      · exact (meet hd b1 b2 b3 ⟨o1, o2, o3⟩).elim (fun k => n1 (Or.inr k)) fun k => k.elim (fun k => n2 (Or.inr k)) fun k => n3 (Or.inr k)
      · exact inA (near (orth_symm o2) b3) (near (orth_symm o3) b3) ((hU w).resolve_right b3)
    · exact inA (near (orth_symm o1) b2) ((hU v).resolve_right b2) (near o3 b2)
  · exact inA ((hU u).resolve_right b1) (near o1 b1) (near o2 b1)

/-- **057zzbj, the separator.** -/
theorem separator (I : Inputs) : Separator := by
  intro V _ _ x A B h n hA hB hU ho
  have hx : IsRays x := ⟨h.ne_zero, h.not_parallel⟩
  have u : A ∪ B = Finset.univ := Finset.eq_univ_iff_forall.2 fun v => Finset.mem_union.2 (hU v)
  have cu : (A ∪ B).card = Fintype.card V := by rw [u, Finset.card_univ]
  have five : 5 ≤ (A ∩ B).card := by
    by_contra k
    exact not_agree h hU ho (atMostFour I x A B hx ⟨hA, hB, by omega⟩ (by omega))
  have := Finset.card_union_add_card_inter A B
  exact ⟨five, fun e => by omega⟩

/-- **Two groups apart.** -/
theorem twoGroups (I : Inputs) : TwoGroups := by
  intro V _ _ x X Y h n hd hX hY ho
  have cX := Finset.card_add_card_compl X
  have cY := Finset.card_add_card_compl Y
  have := (separator I x Yᶜ Xᶜ h n (by omega) (by omega) (fun v => ?_) fun a ha ha' b hb hb' => ?_).1
  · rwa [← Finset.compl_union, Finset.union_comm] at this
  · simp only [Finset.mem_compl]
    by_contra k
    push Not at k
    exact Finset.disjoint_left.1 hd k.2 k.1
  · simp only [Finset.mem_compl, not_not] at ha' hb'
    exact ho a ha' b hb'

/-- **Expansion.** -/
theorem expansion (I : Inputs) : Expansion := by
  classical
  intro V _ x X h n h1 h2
  by_contra k
  push Not at k
  have mN : ∀ v, v ∈ (Finset.univ.filter fun v => v ∉ X ∧ ∃ a ∈ X, Orth x a v) ↔ v ∉ X ∧ ∃ a ∈ X, Orth x a v := fun v => by simp
  generalize (Finset.univ.filter fun v => v ∉ X ∧ ∃ a ∈ X, Orth x a v) = N at k mN
  have cX := Finset.card_add_card_compl X
  have := Finset.card_union_le X N
  have := (separator I x (X ∪ N) Xᶜ h n (by omega) (by omega) (fun v => ?_) fun a ha ha' b hb hb' o => ?_).1
  · have le := Finset.card_le_card (fun v hv => by
      obtain ⟨a, b⟩ := Finset.mem_inter.1 hv
      exact (Finset.mem_union.1 a).resolve_left (Finset.mem_compl.1 b) : (X ∪ N) ∩ Xᶜ ⊆ N)
    omega
  · by_cases q : v ∈ X
    · exact Or.inl (Finset.mem_union_left _ q)
    · exact Or.inr (Finset.mem_compl.2 q)
  · have aX : a ∈ X := by simpa using ha'
    exact hb' (Finset.mem_union_right _ ((mN b).2 ⟨Finset.mem_compl.1 hb, a, aX, o⟩))

end FiveShared
