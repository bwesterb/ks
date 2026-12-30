import OneException.Count

/-!
# Odd cycles, and lists that need not be minimal (math-model 041b, statement and section 2)
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree
open scoped InnerProductSpace

namespace OneException
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {h : V}

/-- `G` has no triangle. -/
theorem Setup.no_triangle (S : Setup x T h) {A B C : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hC : C ∈ T)
    (h1 : (ordGraph h).Adj A B) (h2 : (ordGraph h).Adj B C) (h3 : (ordGraph h).Adj C A) : False := by
  obtain ⟨n1, u, hu, uA, uB⟩ := h1
  obtain ⟨n2, v, hv, vB, vC⟩ := h2
  obtain ⟨n3, w, hw, wC, wA⟩ := h3
  have key : ∀ z, z ≠ h → z ∈ A → z ∈ B → z ∈ C → False := fun z hz a b c => by
    rcases S.two hA hB hC hz a b c with e | e | e
    · exact n1 e
    · exact n3 e.symm
    · exact n2 e
  have vA : v ∉ A := fun e => key v hv e vB vC
  have := S.hit hA vA uA wA (S.adj hB vB uB fun e => vA (e ▸ uA)) (S.adj hC vC wC fun e => vA (e ▸ wA))
  exact key u hu uA uB (this ▸ wC)

theorem Setup.odd_cycle_of (S : Setup x T h) {U : Finset (Finset V)} (hU : U ⊆ T) (hno : ¬ExposedIndependent (ordGraph h) U) :
    ExposedOddCycle (ordGraph h) U := by
  unfold ExposedIndependent at hno
  push Not at hno
  obtain ⟨A, B, hA, hB, e⟩ := hno
  obtain ⟨C, p, hp, ho, hs⟩ := odd_cycle hA hB e
  refine ⟨C, p, hp, ho, ?_, hs⟩
  have h3 := hp.three_le_length
  by_contra hlt
  have h3' : p.length = 3 := by obtain ⟨k, hk⟩ := ho; omega
  have hT : ∀ D ∈ p.support, D ∈ T := fun D hD => hU (hs D hD).1
  match p, h3', hT with
  | .cons e1 (.cons e2 (.cons e3 .nil)), _, hT =>
    exact S.no_triangle (hT _ (by simp)) (hT _ (by simp)) (hT _ (by simp)) e1 e2 e3
  | .nil, h, _ => simp at h
  | .cons _ .nil, h, _ => simp at h
  | .cons _ (.cons _ .nil), h, _ => simp at h
  | .cons _ (.cons _ (.cons _ (.cons _ _))), h, _ => simp at h

/-- **An odd cycle of length at least five.** -/
theorem oddCycle : OddCycle := fun x T h S hn h1 => by
  by_contra! hno
  have i1 : ExposedIndependent (ordGraph h) T := by by_contra e; exact hno.1 (S.odd_cycle_of subset_rfl e)
  have i2 : ExposedIndependent (ordGraph h) (unmarked T h) := by by_contra e; exact hno.2 (S.odd_cycle_of unmarked_sub e)
  have := thirtyRays x T h S i1 i2 hn
  omega

/-- Every uncolourable list contains a minimal one. -/
theorem exists_minimal (hu : SevenCaps.Uncolourable x T) : ∃ T₀ ⊆ T, Minimal x T₀ := by
  obtain ⟨T₀, h1, h2⟩ := (T.powerset.filter fun F => SevenCaps.Uncolourable x F).exists_min_image Finset.card ⟨T, by simp [hu]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at h1 h2
  refine ⟨T₀, h1.1, h1.2, fun B hB h3 => ?_⟩
  have := h2 _ ⟨(Finset.erase_subset _ _).trans h1.1, h3⟩
  have := Finset.card_erase_lt_of_mem hB
  omega

theorem rays_mono {F F' : Finset (Finset V)} (hF : F ⊆ F') : Partial.raysOf F ⊆ Partial.raysOf F' := fun v hv => by
  obtain ⟨A, hA, h1⟩ := mem_rays.1 hv; exact mem_rays.2 ⟨A, hF hA, h1⟩

theorem marked_mono {F F' : Finset (Finset V)} (hF : F ⊆ F') : (marked F h).card ≤ (marked F' h).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ hF)

/-- A list with at most one extra ray contains a list as in `Setup`. -/
theorem exists_setup (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (hu : SevenCaps.Uncolourable x T)
    (h1 : ¬∃ v w, v ≠ w ∧ IsExtra x T v ∧ IsExtra x T w) : ∃ T₀ ⊆ T, ∃ h, Setup x T₀ h := by
  obtain ⟨A, hA, -⟩ := hu ∅ (fun a ha => absurd ha (by simp))
  obtain ⟨a, -⟩ := Finset.card_pos.1 (by rw [(hT A hA).2]; norm_num : 0 < A.card)
  obtain ⟨h, hh⟩ : ∃ h, ∀ v, IsExtra x T v → v = h := by
    by_cases e : ∃ v, IsExtra x T v
    · obtain ⟨h, hh⟩ := e
      exact ⟨h, fun v hv => by by_contra n; exact h1 ⟨v, h, n, hv, hh⟩⟩
    · exact ⟨a, fun v hv => absurd ⟨v, hv⟩ e⟩
  obtain ⟨T₀, h2, h3⟩ := exists_minimal hu
  refine ⟨T₀, h2, h, hx, fun t ht => hT t (h2 ht), fun A hA B hB n v hv vA vB C hC w hw e => ?_, h3⟩
  by_contra! hcon
  exact hv (hh v ⟨A, h2 hA, B, h2 hB, n, vA, vB, C, h2 hC, w, hw, e, hcon.1, hcon.2⟩)

theorem twoExtraOrCycle : TwoExtraOrCycle := fun x T hx hT hu hn h1 => by
  by_cases e : ∃ v w, v ≠ w ∧ IsExtra x T v ∧ IsExtra x T w
  · exact Or.inl e
  obtain ⟨T₀, h2, h, S⟩ := exists_setup hx hT hu e
  have h3 := Finset.card_le_card (rays_mono h2)
  exact Or.inr ⟨T₀, h2, h, S, oddCycle x T₀ h S (h3.trans hn) (h1.imp h3.trans fun h4 => (marked_mono h2).trans (h4 h))⟩

/-- In a bipartite graph the sides of the ends of a walk agree exactly for even length. -/
theorem parity {W : Type*} {H : SimpleGraph W} {U : Finset W} {f : W → Bool} (hf : ∀ a ∈ U, ∀ b ∈ U, H.Adj a b → f a ≠ f b) :
    ∀ {a b : W} (p : H.Walk a b), (∀ z ∈ p.support, z ∈ U) → (f a = f b ↔ Even p.length)
  | _, _, .nil, _ => by simp
  | a, b, .cons (v := c) e p, hs => by
    have ih := parity hf p fun z hz => hs z (by simp [hz])
    have := hf a (hs a (by simp)) c (hs c (by simp)) e
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
    cases h1 : f a <;> cases h2 : f b <;> cases h3 : f c <;> simp_all

theorem no_odd {f : Finset V → Bool} (hf : ∀ A ∈ T, ∀ B ∈ T, (baseGraph V).Adj A B → f A ≠ f B) {U : Finset (Finset V)}
    (hU : U ⊆ T) : ¬ExposedOddCycle (ordGraph h) U := fun ⟨_, p, _, ho, _, hs⟩ => by
  have := (parity (H := ordGraph h) (U := T) (f := f) (fun A hA B hB e => hf A hA B hB ⟨e.1, e.2.choose, e.2.choose_spec.2⟩) p
    fun z hz => hU (hs z hz).1).1 rfl
  exact Nat.not_even_iff_odd.2 ho this

theorem twoExtraBipartite : TwoExtraBipartite := fun x T hx hT hu hn h2 ⟨_, hf⟩ => by
  rcases twoExtraOrCycle x T hx hT hu hn (Or.inr h2) with e | ⟨T₀, h1, h, -, e | e⟩
  · exact e
  · exact absurd e (no_odd hf h1)
  · exact absurd e (no_odd hf (unmarked_sub.trans h1))

/-- **At most 29 rays, bipartite graph of bases, no bound on the number of bases through a ray.** -/
theorem twoExtra_29 (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (hu : SevenCaps.Uncolourable x T)
    (hn : (Partial.raysOf T).card ≤ 29) (hf : Bipartite T) : ∃ v w, v ≠ w ∧ IsExtra x T v ∧ IsExtra x T w := by
  obtain ⟨_, hf⟩ := hf
  rcases twoExtraOrCycle x T hx hT hu (by omega) (Or.inl hn) with e | ⟨T₀, h1, h, -, e | e⟩
  · exact e
  · exact absurd e (no_odd hf h1)
  · exact absurd e (no_odd hf (unmarked_sub.trans h1))

/-- An extra ray lies in two bases and has degree at least five. -/
theorem five_le_degree [Fintype V] (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) {v : V} (h1 : IsExtra x T v) :
    2 ≤ (marked T v).card ∧ 5 ≤ degree x v := by
  obtain ⟨A, hA, B, hB, hne, hvA, hvB, C, hC, w, hw, hvw, hwA, hwB⟩ := h1
  refine ⟨Finset.one_lt_card.2 ⟨A, mem_marked.2 ⟨hA, hvA⟩, B, mem_marked.2 ⟨hB, hvB⟩, hne⟩, ?_⟩
  have hwv : w ≠ v := fun e => hwA (e ▸ hvA)
  have hd : Disjoint (A.erase v) (B.erase v) := Finset.disjoint_left.2 fun u h1 h2 => by
    obtain ⟨h1, h1'⟩ := Finset.mem_erase.1 h1
    exact hne (Cutting.base_eq hx (hT B hB) (hT A hA) h1.symm hvB (Finset.mem_erase.1 h2).2 hvA h1')
  have e : (insert w (A.erase v ∪ B.erase v)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hwA, hwB]), Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hvA,
      Finset.card_erase_of_mem hvB, (hT A hA).2, (hT B hB).2]
  rw [← e]
  refine Finset.card_le_card fun u hu => ?_
  rw [Set.mem_toFinset]
  rcases Finset.mem_insert.1 hu with rfl | hu
  · exact ⟨hwv, hvw⟩
  rcases Finset.mem_union.1 hu with hu | hu <;> obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hu
  · exact ⟨h1, ((hT A hA).1 hvA h2 h1.symm).2⟩
  · exact ⟨h1, ((hT B hB).1 hvB h2 h1.symm).2⟩

end OneException
