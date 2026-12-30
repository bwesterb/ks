import FrameForest.Counts

/-!
# The exact colouring test on the interior rays (math-model 033)

Any graph without a ring of four; nothing about criticality is used.
-/

open Classical TriangleRules

namespace FrameForest

variable {V : Type} [Fintype V] (G : SimpleGraph V) (b : Fin 3 → V)

/-- A colouring: the rays with value 1; no two at a right angle, one in every base. -/
structure IsColouring (c : Set V) : Prop where
  indep : ∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w
  hits : ∀ t ∈ bases G, ∃ v ∈ t, v ∈ c

omit [Fintype V] in
/-- A ray in the coordinate plane `i`, not an axis. -/
def Plane (i : Fin 3) (h : V) : Prop := G.Adj (b i) h ∧ ∀ l, h ≠ b l

omit [Fintype V] in
/-- `h` is forced to 0 by `S`: it is at a right angle to a member of `S`. -/
def Zero (S : Set V) (h : V) : Prop := ∃ v ∈ S, G.Adj v h

omit [Fintype V] in
/-- `h` is forced to 1 by `S`: some side edge over `h` misses `S`. -/
def One (S : Set V) (h : V) : Prop :=
  ∃ v w, Inner G b v ∧ Inner G b w ∧ G.Adj v w ∧ G.Adj v h ∧ G.Adj w h ∧ v ∉ S ∧ w ∉ S

/-- **The test** for a set `S` of interior rays, with the axis `b j` equal to 1. -/
structure Passes (j : Fin 3) (S : Set V) : Prop where
  /-- 1. no right angle in `S`, and `S` meets every base of three interior rays -/
  indep : ∀ v ∈ S, ∀ w ∈ S, ¬G.Adj v w
  triples : ∀ t ∈ bases G, (∀ v ∈ t, Inner G b v) → ∃ v ∈ t, v ∈ S
  /-- 2. no ray in a coordinate plane is forced both ways -/
  marks : ∀ i h, Plane G b i h → ¬(Zero G S h ∧ One G b S h)
  /-- 3. in the plane `j` nothing is forced to 1; in the others no two rays at a right angle are both
  forced to 1 or both forced to 0 -/
  plane : ∀ h, Plane G b j h → ¬One G b S h
  mates : ∀ i ≠ j, ∀ h h', Plane G b i h → Plane G b i h' → G.Adj h h' →
    ¬(One G b S h ∧ One G b S h') ∧ ¬(Zero G S h ∧ Zero G S h')

variable {G b}

/-- **The test is exact**: `S` is the set of interior rays with value 1 of a colouring in which the axis
`b j` is 1, if and only if `S` passes. -/
theorem test_exact (hb : IsFrame G b) (hS : NoSquare G) (j : Fin 3) (S : Set V)
    (hSi : ∀ v ∈ S, Inner G b v) :
    (∃ c, IsColouring G c ∧ b j ∈ c ∧ ∀ v, Inner G b v → (v ∈ c ↔ v ∈ S)) ↔ Passes G b j S := by
  constructor
  · rintro ⟨c, hc, hj, hcS⟩
    have z : ∀ h, Zero G S h → h ∉ c := by
      rintro h ⟨v, hv, hvh⟩ hh
      exact hc.indep v ((hcS v (hSi v hv)).2 hv) h hh hvh
    have o : ∀ h, One G b S h → h ∈ c := by
      rintro h ⟨v, w, hv, hw, vw, vh, wh, nv, nw⟩
      obtain ⟨u, hu, huc⟩ := hc.hits _ (tri_mem_bases vw vh wh)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact absurd ((hcS _ hv).1 huc) nv
      · exact absurd ((hcS _ hw).1 huc) nw
      · exact huc
    refine ⟨fun v hv w hw => hc.indep v ((hcS v (hSi v hv)).2 hv) w ((hcS w (hSi w hw)).2 hw), ?_, ?_, ?_, ?_⟩
    · intro t ht hi
      obtain ⟨v, hv, hvc⟩ := hc.hits t ht
      exact ⟨v, hv, (hcS v (hi v hv)).1 hvc⟩
    · exact fun i h _ hh => z h hh.1 (o h hh.2)
    · exact fun h hp h1 => hc.indep _ hj h (o h h1) hp.1
    · intro i hij h h' hp hp' hh
      refine ⟨fun q => hc.indep h (o h q.1) h' (o h' q.2) hh, fun q => ?_⟩
      obtain ⟨u, hu, huc⟩ := hc.hits _ (tri_mem_bases hp.1 hp'.1 hh)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hc.indep _ huc _ hj (hb i j hij)
      · exact z _ q.1 huc
      · exact z _ q.2 huc
  · intro hp
    let f := Fintype.equivFin V
    -- the rays chosen in the planes other than `j`
    let ch : V → Prop := fun h => One G b S h ∨ ∃ h', G.Adj h h' ∧ (∃ i, Plane G b i h') ∧
      (Zero G S h' ∨ ¬One G b S h' ∧ ¬Zero G S h ∧ f h < f h')
    let P : Set V := {h | (∃ i, i ≠ j ∧ Plane G b i h) ∧ ch h}
    have sp : ∀ {i i' h h'}, Plane G b i h → Plane G b i' h' → G.Adj h h' → i = i' := fun p p' a =>
      same_plane hb hS p.2 p'.2 p.1 p'.1 a
    have up : ∀ {i i' h}, Plane G b i h → G.Adj (b i') h → i = i' := by
      intro i i' h p a
      by_contra hne
      obtain ⟨l, hl, -⟩ := hb.axis hS hne p.1 a
      exact p.2 l hl
    -- the mate is unique
    have um : ∀ {i h h' h''}, Plane G b i h → (∃ i, Plane G b i h') → (∃ i, Plane G b i h'') →
        G.Adj h h' → G.Adj h h'' → h' = h'' := by
      rintro i h h' h'' p ⟨i', p'⟩ ⟨i'', p''⟩ a a'
      obtain rfl := sp p p' a
      obtain rfl := sp p p'' a'
      by_contra hne
      exact hS h (b i) h' h'' (p.2 i) hne a a' p'.1 p''.1
    have nin : ∀ {i h}, Plane G b i h → ¬Inner G b h := fun p q => (q _).2 p.1
    have nz : ∀ {h}, h ∈ P → ¬Zero G S h := by
      rintro h ⟨⟨i, hi, p⟩, h1 | ⟨h', a, ⟨i', p'⟩, h2 | h2⟩⟩ hz
      · exact hp.marks i h p ⟨hz, h1⟩
      · obtain rfl := sp p p' a
        exact (hp.mates i hi h h' p p' a).2 ⟨hz, h2⟩
      · exact h2.2.1 hz
    have nb : ∀ {h h'}, h ∈ P → h' ∈ P → ¬G.Adj h h' := by
      rintro h h' q q' a
      have z := nz q; have z' := nz q'
      obtain ⟨⟨i, hi, p⟩, c⟩ := q
      obtain ⟨⟨i', hi', p'⟩, c'⟩ := q'
      obtain rfl := sp p p' a
      have m := hp.mates i hi h h' p p' a
      have e1 : One G b S h ∨ ¬One G b S h' ∧ f h < f h' := by
        rcases c with d | ⟨g, a2, pg, d⟩
        · exact Or.inl d
        · obtain rfl := um p pg ⟨i, p'⟩ a2 a
          rcases d with d | d
          · exact absurd d z'
          · exact Or.inr ⟨d.1, d.2.2⟩
      have e2 : One G b S h' ∨ ¬One G b S h ∧ f h' < f h := by
        rcases c' with d | ⟨g, a2, pg, d⟩
        · exact Or.inl d
        · obtain rfl := um p' pg ⟨i, p⟩ a2 a.symm
          rcases d with d | d
          · exact absurd d z
          · exact Or.inr ⟨d.1, d.2.2⟩
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
      · exact m.1 ⟨e1, e2⟩
      · exact e2.1 e1
      · exact e1.1 e2
      · exact absurd e1.2 (not_lt.2 e2.2.le)
    have jS : ∀ v ∈ S, ¬G.Adj (b j) v := fun v hv => (hSi v hv j).2
    have jP : ∀ h ∈ P, ¬G.Adj (b j) h := fun h hh a => by
      obtain ⟨⟨i, hi, p⟩, -⟩ := hh
      exact hi (up p a)
    have SP : ∀ v ∈ S, ∀ h ∈ P, ¬G.Adj v h := fun v hv h hh a => nz hh ⟨v, hv, a⟩
    refine ⟨{b j} ∪ (S ∪ P), ⟨?_, ?_⟩, Or.inl rfl, ?_⟩
    · rintro v (rfl | hv | hv) w (rfl | hw | hw)
      · exact G.loopless.irrefl _
      · exact jS w hw
      · exact jP w hw
      · exact fun a => jS v hv a.symm
      · exact hp.indep v hv w hw
      · exact SP v hv w hw
      · exact fun a => jP v hv a.symm
      · exact fun a => SP w hw v hv a.symm
      · exact nb hv hw
    · intro t ht
      by_cases hjt : b j ∈ t
      · exact ⟨b j, hjt, Or.inl rfl⟩
      by_cases hax : ∃ i, b i ∈ t
      · obtain ⟨i, hi⟩ := hax
        have hij : i ≠ j := fun e => hjt (e ▸ hi)
        obtain ⟨h, h', a1, a2, a3, rfl⟩ := tri_mem (mem_bases.1 ht) hi
        have na : ∀ u ∈ ({b i, h, h'} : Finset V), u ≠ b i → ∀ l, u ≠ b l := by
          rintro u hu hui l rfl
          have := base_eq hS ht hb.base (u := b i) (v := b l) (fun e => hui e.symm) (by simp) hu
            (by simp) (by simp)
          exact hjt (by rw [this]; simp)
        have p : Plane G b i h := ⟨a1, na h (by simp) a1.ne'⟩
        have p' : Plane G b i h' := ⟨a2, na h' (by simp) a2.ne'⟩
        have m := hp.mates i hij h h' p p' a3
        by_cases c : ch h
        · exact ⟨h, by simp, Or.inr (Or.inr ⟨⟨i, hij, p⟩, c⟩)⟩
        · refine ⟨h', by simp, Or.inr (Or.inr ⟨⟨i, hij, p'⟩, ?_⟩)⟩
          simp only [ch, not_or, not_exists, not_and] at c
          obtain ⟨c1, c2⟩ := c
          obtain ⟨c2, c3⟩ := c2 h' a3 ⟨i, p'⟩
          by_cases o' : One G b S h'
          · exact Or.inl o'
          refine Or.inr ⟨h, a3.symm, ⟨i, p⟩, ?_⟩
          by_cases z : Zero G S h
          · exact Or.inl z
          · exact Or.inr ⟨c1, c2, lt_of_le_of_ne (not_lt.1 (c3 o' z)) (f.injective.ne a3.ne')⟩
      · have hr : t ∈ residual G b := Finset.mem_filter.2 ⟨ht, fun i hi => hax ⟨i, hi⟩⟩
        by_cases hall : ∀ v ∈ t, Inner G b v
        · obtain ⟨v, hv, h⟩ := hp.triples t ht hall
          exact ⟨v, hv, Or.inr (Or.inl h)⟩
        · push Not at hall
          obtain ⟨h, hh, hni⟩ := hall
          obtain ⟨⟨i, hi⟩, hin⟩ := residual_shape hb hS hr h hh hni
          have p : Plane G b i h := ⟨hi, fun l e => hax ⟨l, e ▸ hh⟩⟩
          obtain ⟨v, w, a1, a2, a3, rfl⟩ := tri_mem (mem_bases.1 ht) hh
          by_cases hv : v ∈ S
          · exact ⟨v, by simp, Or.inr (Or.inl hv)⟩
          by_cases hw : w ∈ S
          · exact ⟨w, by simp, Or.inr (Or.inl hw)⟩
          have o : One G b S h := ⟨v, w, hin v (by simp) a1.ne', hin w (by simp) a2.ne', a3, a1.symm,
            a2.symm, hv, hw⟩
          exact ⟨h, by simp, Or.inr (Or.inr ⟨⟨i, fun e => hp.plane h (e ▸ p) o, p⟩, Or.inl o⟩)⟩
    · intro v hv
      constructor
      · rintro (rfl | h | ⟨⟨i, -, p⟩, -⟩)
        · exact absurd rfl (hv j).1
        · exact h
        · exact absurd hv (nin p)
      · exact fun h => Or.inr (Or.inl h)

/-- No colouring at all if and only if no set of interior rays passes, for any of the three axes. -/
theorem uncolourable_iff (hb : IsFrame G b) (hS : NoSquare G) :
    (¬∃ c, IsColouring G c) ↔ ∀ j, ∀ S : Set V, (∀ v ∈ S, Inner G b v) → ¬Passes G b j S := by
  constructor
  · intro h j S hSi hp
    obtain ⟨c, hc, -⟩ := (test_exact hb hS j S hSi).2 hp
    exact h ⟨c, hc⟩
  · rintro h ⟨c, hc⟩
    obtain ⟨v, hv, hvc⟩ := hc.hits _ hb.base
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    exact h j {v | v ∈ c ∧ Inner G b v} (fun v hv => hv.2) ((test_exact hb hS j _ fun v hv => hv.2).1
      ⟨c, hc, hvc, fun v hi => ⟨fun h => ⟨h, hi⟩, fun h => h.1⟩⟩)

end FrameForest
