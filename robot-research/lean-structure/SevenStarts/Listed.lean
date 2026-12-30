import SevenStarts.Closure

/-!
# What a ray-critical list gives: the hypotheses of the graph lemma

Every vertex in a required base, at least three neighbours, connected.  Right angles that are not listed may
be added afterwards (`Rich.mono`, `uncol_mono`); criticality of the larger graph is not claimed.
-/

namespace SevenStarts

open Classical TriangleRules

section
variable {V : Type} {H G : SimpleGraph V} {T : Finset (Finset V)}

/-- Every vertex lies in a required base. -/
lemma RayCritical.covered (h : RayCritical H T) (q : V) : ∃ t ∈ T, q ∈ t := by
  obtain ⟨c, -, hc, ht⟩ := h.needed q
  obtain ⟨t, htT, hnot⟩ := h.uncol c hc
  by_contra hq
  push Not at hq
  obtain ⟨v, hv, hvc⟩ := ht t htT (hq t htT)
  exact hnot v hv hvc

lemma RayCritical.in_triangle (h : RayCritical H T) (q : V) :
    ∃ a b, H.Adj q a ∧ H.Adj q b ∧ H.Adj a b := by
  obtain ⟨t, ht, hq⟩ := h.covered q
  obtain ⟨a, b, h1, h2, h3, -⟩ := tri_mem (h.tri t ht) hq
  exact ⟨a, b, h1, h2, h3⟩

/-- Every vertex has a neighbour outside any two given vertices. -/
lemma RayCritical.three (h : RayCritical H T) (q a b : V) : ∃ w, H.Adj q w ∧ w ≠ a ∧ w ≠ b := by
  by_contra hy
  have hy' : ∀ y, H.Adj q y → y = a ∨ y = b := by
    intro y qy
    by_contra hn
    exact hy ⟨y, qy, fun e => hn (Or.inl e), fun e => hn (Or.inr e)⟩
  obtain ⟨c, hqc, hc, ht⟩ := h.needed q
  -- a base through `q` is `{q, a, b}`
  have hab : ∀ t ∈ T, q ∈ t → a ∈ t ∧ b ∈ t := by
    intro t htT hqt
    obtain ⟨a', b', h1, h2, h3, rfl⟩ := tri_mem (h.tri t htT) hqt
    rcases hy' a' h1 with e1 | e1 <;> rcases hy' b' h2 with e2 | e2
    · exact absurd (e1.trans e2.symm) h3.ne
    · simp [← e1, ← e2]
    · simp [← e1, ← e2]
    · exact absurd (e1.trans e2.symm) h3.ne
  by_cases hc1 : a ∈ c ∨ b ∈ c
  · obtain ⟨t, htT, hnot⟩ := h.uncol c hc
    by_cases hqt : q ∈ t
    · rcases hc1 with e | e
      · exact hnot a (hab t htT hqt).1 e
      · exact hnot b (hab t htT hqt).2 e
    · obtain ⟨v, hv, hvc⟩ := ht t htT hqt
      exact hnot v hv hvc
  · have hnb : ∀ w ∈ c, ¬H.Adj q w := by
      intro w hw qw
      rcases hy' w qw with rfl | rfl
      · exact hc1 (Or.inl hw)
      · exact hc1 (Or.inr hw)
    obtain ⟨t, htT, hnot⟩ := h.uncol (insert q c) (by
      intro v hv w hw
      rcases hv with rfl | hv <;> rcases hw with rfl | hw
      · exact H.loopless.irrefl _
      · exact hnb w hw
      · exact fun e => hnb v hv e.symm
      · exact hc v hv w hw)
    have hqt : q ∉ t := fun e => hnot q e (Set.mem_insert _ _)
    obtain ⟨v, hv, hvc⟩ := ht t htT hqt
    exact hnot v hv (Set.mem_insert_of_mem _ hvc)

/-- Connected: colourings of different components fit together. -/
lemma RayCritical.connected [Nonempty V] (h : RayCritical H T) : H.Connected := by
  refine ⟨fun a b => ?_⟩
  by_contra hab
  obtain ⟨ca, -, hca, hta⟩ := h.needed a
  obtain ⟨cb, -, hcb, htb⟩ := h.needed b
  obtain ⟨t, htT, hnot⟩ := h.uncol {v | (H.Reachable a v ∧ v ∈ cb) ∨ (¬H.Reachable a v ∧ v ∈ ca)} (by
    rintro v (⟨hv, hv'⟩ | ⟨hv, hv'⟩) w (⟨hw, hw'⟩ | ⟨hw, hw'⟩) hvw
    · exact hcb v hv' w hw' hvw
    · exact hw (hv.trans hvw.reachable)
    · exact hv (hw.trans hvw.symm.reachable)
    · exact hca v hv' w hw' hvw)
  have same : ∀ v ∈ t, ∀ w ∈ t, H.Reachable a v → H.Reachable a w := by
    intro v hv w hw hav
    by_cases e : v = w
    · exact e ▸ hav
    · exact hav.trans ((h.tri t htT).isClique hv hw e).reachable
  obtain ⟨z, hz⟩ : t.Nonempty := Finset.card_pos.1 (by rw [(h.tri t htT).card_eq]; norm_num)
  by_cases hr : H.Reachable a z
  · obtain ⟨v, hv, hvc⟩ := htb t htT fun hb => hab (same z hz b hb hr)
    exact hnot v hv (Or.inl ⟨same z hz v hv hr, hvc⟩)
  · obtain ⟨v, hv, hvc⟩ := hta t htT fun ha => hr (same a ha z hz (SimpleGraph.Reachable.refl a))
    exact hnot v hv (Or.inr ⟨fun hv' => hr (same v hv z hz hv'), hvc⟩)

/-- **A ray-critical list satisfies the hypotheses of the graph lemma.** -/
theorem RayCritical.rich [Nonempty V] (h : RayCritical H T) : Rich H :=
  ⟨h.connected, h.in_triangle, h.three⟩

/-- Right angles may be added. -/
lemma Rich.mono (h : Rich H) (hHG : H ≤ G) : Rich G where
  connected := h.connected.mono hHG
  in_triangle v := by
    obtain ⟨a, b, h1, h2, h3⟩ := h.in_triangle v
    exact ⟨a, b, hHG h1, hHG h2, hHG h3⟩
  three v a b := by
    obtain ⟨w, h1, h2⟩ := h.three v a b
    exact ⟨w, hHG h1, h2⟩

end

section
variable {V : Type} [Fintype V] {H G : SimpleGraph V} {T : Finset (Finset V)}

/-- With all right angles and all bases there is still no colouring. -/
lemma uncol_mono (h : RayCritical H T) (hHG : H ≤ G) : GraphUncolourable G (G.cliqueFinset 3) := by
  intro c hc
  obtain ⟨t, ht, hn⟩ := h.uncol c fun v hv w hw e => hc v hv w hw (hHG e)
  exact ⟨t, SimpleGraph.mem_cliqueFinset_iff.2 ((h.tri t ht).mono hHG), hn⟩

/-- `Critical` (all triangles required) is a case of `RayCritical`. -/
theorem listed_of_critical (h : Critical G) : RayCritical G (G.cliqueFinset 3) where
  tri _ ht := SimpleGraph.mem_cliqueFinset_iff.1 ht
  uncol := h.uncol
  needed := h.needed

end

end SevenStarts
