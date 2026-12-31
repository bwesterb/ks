import AlternatingPaths.Statement

/-! Section 2: two independent sets that each miss one requirement.  Any graph, any requirements that
are cliques; no geometry, no finiteness. -/

open scoped symmDiff

namespace AlternatingPaths

variable {V : Type*} {G : SimpleGraph V} {A B : Set V}

/-- The two parts: an edge of the switch graph joins `A \ B` and `B \ A`. -/
theorem switch_adj (hA : Indep G A) (hB : Indep G B) {u v : V} (h : (switchGraph G A B).Adj u v) :
    (u ∈ A ∧ u ∉ B ∧ v ∈ B ∧ v ∉ A) ∨ (u ∈ B ∧ u ∉ A ∧ v ∈ A ∧ v ∉ B) := by
  obtain ⟨h, hu, hv⟩ := h
  rw [Set.mem_symmDiff] at hu hv
  have a := hA u; have b := hB u
  have a' : u ∈ A → v ∈ A → False := fun p q => a p v q h
  have b' : u ∈ B → v ∈ B → False := fun p q => b p v q h
  clear a b; tauto

/-- `A` with the bits of `A` and `B` exchanged on `C`. -/
def switched (A B C : Set V) : Set V := {v | (v ∈ C ∧ v ∈ B) ∨ (v ∉ C ∧ v ∈ A)}

/-- `C` is a union of components of the switch graph. -/
def Closed (G : SimpleGraph V) (A B C : Set V) : Prop :=
  C ⊆ A ∆ B ∧ ∀ u ∈ C, ∀ v, (switchGraph G A B).Adj u v → v ∈ C

theorem switched_indep (hA : Indep G A) (hB : Indep G B) {C : Set V} (hC : Closed G A B C) :
    Indep G (switched A B C) := by
  have key : ∀ u v, u ∈ C → u ∈ B → v ∉ C → v ∈ A → ¬G.Adj u v := by
    intro u v uC uB vC vA h
    by_cases vB : v ∈ B
    · exact hB u uB v vB h
    · exact vC (hC.2 u uC v ⟨h, hC.1 uC, Or.inl ⟨vA, vB⟩⟩)
  rintro u (⟨uC, uB⟩ | ⟨uC, uA⟩) v (⟨vC, vB⟩ | ⟨vC, vA⟩) h
  · exact hB u uB v vB h
  · exact key u v uC uB vC vA h
  · exact key v u vC vB uC uA h.symm
  · exact hA u uA v vA h

/-- A requirement hit by both columns stays hit. -/
theorem switched_hits {C : Set V} (hC : Closed G A B C) {t : Set V} (ht : G.IsClique t)
    (h1 : (t ∩ A).Nonempty) (h2 : (t ∩ B).Nonempty) : (t ∩ switched A B C).Nonempty := by
  obtain ⟨u, ut, uA⟩ := h1
  obtain ⟨v, vt, vB⟩ := h2
  by_cases uC : u ∈ C
  · by_cases vC : v ∈ C
    · exact ⟨v, vt, Or.inl ⟨vC, vB⟩⟩
    · by_cases uB : u ∈ B
      · exact ⟨u, ut, Or.inl ⟨uC, uB⟩⟩
      · by_cases vA : v ∈ A
        · exact ⟨v, vt, Or.inr ⟨vC, vA⟩⟩
        · have ne : u ≠ v := by rintro rfl; exact vA uA
          exact absurd (hC.2 u uC v ⟨ht ut vt ne, Or.inl ⟨uA, uB⟩, Or.inr ⟨vB, vA⟩⟩) vC
  · exact ⟨u, ut, Or.inr ⟨uC, uA⟩⟩

theorem component_closed {P : V → Prop} (hP : ∀ v, P v → v ∈ A ∆ B) :
    Closed G A B {v | ∃ u, P u ∧ (switchGraph G A B).Reachable u v} := by
  refine ⟨?_, fun u ⟨w, hw, h⟩ v e => ⟨w, hw, h.trans e.reachable⟩⟩
  rintro v ⟨u, hu, ⟨w⟩⟩
  induction w with
  | nil => exact hP _ hu
  | cons e w ih =>
    clear ih
    have : ∀ {a b : V} (w : (switchGraph G A B).Walk a b), a ∈ A ∆ B → b ∈ A ∆ B := by
      intro a b w
      induction w with
      | nil => exact id
      | cons e w ih => exact fun _ => ih e.2.2
    exact this w e.2.2

/-- **The chain argument, any number of omissions.**  `𝒯` is any family of cliques, no independent set
meets all of them; `A` and `B` are independent and together meet every member.  Then the switch graph
joins a ray of `B` in a member missed by `A` to a ray of `A` in a member missed by `B`. -/
theorem chain_general {𝒯 : Set (Set V)} (hT : ∀ t ∈ 𝒯, G.IsClique t)
    (unc : ∀ S, Indep G S → ∃ t ∈ 𝒯, t ∩ S = ∅) (hA : Indep G A) (hB : Indep G B)
    (hAB : ∀ t ∈ 𝒯, (t ∩ A).Nonempty ∨ (t ∩ B).Nonempty) :
    ∃ s ∈ 𝒯, ∃ t ∈ 𝒯, s ∩ A = ∅ ∧ t ∩ B = ∅ ∧ ∃ u ∈ s ∩ B, ∃ v ∈ t ∩ A,
      (switchGraph G A B).Reachable u v := by
  by_contra hno
  push Not at hno
  let P : V → Prop := fun u => ∃ s ∈ 𝒯, s ∩ A = ∅ ∧ u ∈ s ∩ B
  have hC := component_closed (G := G) (A := A) (B := B) (P := P) (by
    rintro v ⟨s, _, h, hv⟩
    exact Or.inr ⟨hv.2, fun hA => (h ▸ (⟨hv.1, hA⟩ : v ∈ s ∩ A) : v ∈ (∅ : Set V))⟩)
  obtain ⟨t, ht, he⟩ := unc _ (switched_indep hA hB hC)
  set C : Set V := {v | ∃ u, P u ∧ (switchGraph G A B).Reachable u v}
  rcases (t ∩ A).eq_empty_or_nonempty with h1 | h1
  · obtain ⟨u, hu⟩ := (hAB t ht).resolve_left (by simp [h1])
    have : u ∈ t ∩ switched A B C := ⟨hu.1, Or.inl ⟨⟨u, ⟨t, ht, h1, hu⟩, .refl _⟩, hu.2⟩⟩
    rw [he] at this; exact this
  rcases (t ∩ B).eq_empty_or_nonempty with h2 | h2
  · obtain ⟨v, hv⟩ := h1
    have : v ∈ t ∩ switched A B C :=
      ⟨hv.1, Or.inr ⟨fun ⟨u, ⟨s, hs, h, hu⟩, r⟩ => hno s hs t ht h h2 u hu v hv r, hv.2⟩⟩
    rw [he] at this; exact this
  · exact (switched_hits hC (hT t ht) h1 h2).ne_empty he

/-- **Section 2 of the text.**  `A` misses only `s`, `B` misses only `t`, and `s ≠ t`: any ray of `B` in
`s` and any ray of `A` in `t` lie in one component. -/
theorem chain {𝒯 : Set (Set V)} (hT : ∀ t ∈ 𝒯, G.IsClique t)
    (unc : ∀ S, Indep G S → ∃ t ∈ 𝒯, t ∩ S = ∅) (hA : Indep G A) (hB : Indep G B) {s t : Set V}
    (hs : s ∈ 𝒯) (ht : t ∈ 𝒯) (hst : s ≠ t)
    (hA' : ∀ r ∈ 𝒯, r ∩ A = ∅ ↔ r = s) (hB' : ∀ r ∈ 𝒯, r ∩ B = ∅ ↔ r = t)
    {u v : V} (hu : u ∈ s ∩ B) (hv : v ∈ t ∩ A) : (switchGraph G A B).Reachable u v := by
  obtain ⟨s', hs', t', ht', h1, h2, u', hu', v', hv', h⟩ := chain_general hT unc hA hB (by
    intro r hr
    by_contra hno
    push Not at hno
    exact hst (((hA' r hr).1 hno.1).symm.trans ((hB' r hr).1 hno.2)))
  obtain rfl := (hA' s' hs').1 h1
  obtain rfl := (hB' t' ht').1 h2
  have e1 : u = u' := by
    by_contra ne; exact hB u hu.2 u' hu'.2 (hT _ hs hu.1 hu'.1 ne)
  have e2 : v = v' := by
    by_contra ne; exact hA v hv.2 v' hv'.2 (hT _ ht hv.1 hv'.1 ne)
  rw [e1, e2]; exact h

/-- The remark at the end of section 2: a ray `z` of `A` alone that is 1 whenever only `s` is missed is
in the component of the end points. -/
theorem forced_in_component {𝒯 : Set (Set V)} (hT : ∀ t ∈ 𝒯, G.IsClique t)
    (unc : ∀ S, Indep G S → ∃ t ∈ 𝒯, t ∩ S = ∅) (hA : Indep G A) (hB : Indep G B) {s t : Set V}
    (hs : s ∈ 𝒯) (ht : t ∈ 𝒯) (hst : s ≠ t)
    (hA' : ∀ r ∈ 𝒯, r ∩ A = ∅ ↔ r = s) (hB' : ∀ r ∈ 𝒯, r ∩ B = ∅ ↔ r = t)
    {u v : V} (hu : u ∈ s ∩ B) (hv : v ∈ t ∩ A) {z : V} (hz : z ∈ A) (hz' : z ∉ B)
    (forced : ∀ S, Indep G S → (∀ r ∈ 𝒯, r ∩ S = ∅ ↔ r = s) → z ∈ S) :
    (switchGraph G A B).Reachable z u ∧ (switchGraph G A B).Reachable z v := by
  have uv := chain hT unc hA hB hs ht hst hA' hB' hu hv
  by_contra hno
  have hzu : ¬(switchGraph G A B).Reachable z u := fun h => hno ⟨h, h.trans uv⟩
  have hzv : ¬(switchGraph G A B).Reachable z v := fun h => hzu (h.trans uv.symm)
  have hC := component_closed (G := G) (A := A) (B := B) (P := fun w => w = z)
    (by rintro w rfl; exact Or.inl ⟨hz, hz'⟩)
  have mem : ∀ w, w ∈ {v | ∃ u, u = z ∧ (switchGraph G A B).Reachable u v} ↔
      (switchGraph G A B).Reachable z w := fun w => by simp
  have hi := switched_indep hA hB hC
  have hzS := forced _ hi (by
    have imp : ∀ r ∈ 𝒯, r ≠ s → (r ∩ switched A B
        {v | ∃ u, u = z ∧ (switchGraph G A B).Reachable u v}).Nonempty := by
      intro r hr hrs
      have h1 : (r ∩ A).Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hrs ((hA' r hr).1 h)
      rcases (r ∩ B).eq_empty_or_nonempty with h2 | h2
      · obtain rfl := (hB' r hr).1 h2
        exact ⟨v, hv.1, Or.inr ⟨fun h => hzv ((mem v).1 h), hv.2⟩⟩
      · exact switched_hits hC (hT r hr) h1 h2
    intro r hr
    constructor
    · intro h; by_contra hrs; exact (imp r hr hrs).ne_empty h
    · rintro rfl
      obtain ⟨r', hr', h⟩ := unc _ hi
      by_cases e : r' = r
      · rwa [e] at h
      · exact absurd h (imp r' hr' e).ne_empty)
  rcases hzS with ⟨_, h⟩ | ⟨h, _⟩
  · exact hz' h
  · exact h ((mem z).2 (.refl _))

/-- A walk changes sides at every step, so a walk between the two parts has odd length. -/
theorem walk_odd (hA : Indep G A) (hB : Indep G B) {u v : V} (w : (switchGraph G A B).Walk u v) :
    (u ∈ A ∆ B → v ∈ A ∆ B) ∧ (u ∈ A ∆ B → (Even w.length ↔ (u ∈ A ↔ v ∈ A))) := by
  induction w with
  | nil => simp
  | cons e w ih =>
    have h := switch_adj hA hB e
    refine ⟨fun _ => ih.1 e.2.2, fun _ => ?_⟩
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih.2 e.2.2]
    tauto

/-- A shortest walk has no chord: joined vertices on it are neighbours on it. -/
theorem no_chord {H : SimpleGraph V} {u v : V} (w : H.Walk u v) (hw : w.length = H.dist u v)
    {m n : ℕ} (hm : m < n) (hn : n ≤ w.length) (h : H.Adj (w.getVert m) (w.getVert n)) : n = m + 1 := by
  have e := SimpleGraph.dist_le ((w.take m).append (SimpleGraph.Walk.cons h (w.drop n)))
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.take_length,
    SimpleGraph.Walk.drop_length] at e
  omega

end AlternatingPaths
