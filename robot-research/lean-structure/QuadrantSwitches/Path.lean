import QuadrantSwitches.Groups

/-! Section 4: the directed path between the bases missed by two colours. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies Relation

namespace QuadrantSwitches

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {p a b : E}

/-- **Section 4 for any proper assignment `k` and any two different colours `i`, `j`.**  (The text has the quadrants and
`j = i + 1`.) -/
theorem path (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) {k : V → ZMod 4} (hk : Fits x p k)
    (hP : Proper x p k) {i j : ZMod 4} (n : i ≠ j) :
    ∃ u w, (∃ t ∈ untouched x T p, u ∈ t ∧ k u = i ∧ ∀ z ∈ t, k z ≠ j) ∧
      (∃ t ∈ untouched x T p, w ∈ t ∧ k w = j ∧ ∀ z ∈ t, k z ≠ i) ∧ ReflTransGen (PathStep x T p k i j) u w := by
  let R : Set V := {w | Active x p w ∧ ∃ u, (∃ t ∈ untouched x T p, u ∈ t ∧ k u = i ∧ ∀ z ∈ t, k z ≠ j) ∧
    ReflTransGen (PathStep x T p k i j) u w}
  have step : ∀ u w, u ∈ R → Active x p w → PathStep x T p k i j u w → w ∈ R :=
    fun u w ⟨_, s, h1, h2⟩ hw h => ⟨hw, s, h1, h2.tail h⟩
  have hR : Groups x p R := ⟨fun u h => h.1, fun u w s hu => step u w hu s.2.1 (Or.inl s)⟩
  have hW := hull_whole hx hp hR
  let k' : V → ZMod 4 := fun u => k u + if u ∈ hull x p R then 0 else i - j
  have fit : Fits x p k' := by
    constructor
    · intro h u hh hu o
      simp only [k', hW h u hh hu o]
      rcases hk.hor h u hh hu o with e | e <;> rw [e]
      · left; ring
      · right; ring
    · intro h u w hh hu hw o o1 o2
      simp only [k', ← hW h u hh (Or.inr hu) o1, ← hW h w hh (Or.inr hw) o2]
      exact fun e => hk.act h u w hh hu hw o o1 o2 (add_right_cancel e)
  have in' : ∀ {u}, u ∈ R → k' u = k u := fun {u} h => by
    have : u ∈ hull x p R := Or.inl h
    simp only [k', this, ite_true, add_zero]
  have out : ∀ {u}, Active x p u → u ∉ R → (k' u = i ↔ k u = j) := fun {u} hu h => by
    have : u ∉ hull x p R := fun q => h ((hull_active hu).1 q)
    simp only [k', this, ite_false]
    constructor
    · intro e; linear_combination e
    · intro e; rw [e]; ring
  have free : Free x p k' i := by
    intro u w hu hw o e e'
    by_cases cu : u ∈ R <;> by_cases cw : w ∈ R
    · rw [in' cu] at e; rw [in' cw] at e'; exact hP u w hu hw o (e.trans e'.symm)
    · rw [in' cu] at e; rw [out hw cw] at e'
      exact cw (step u w cu hw (Or.inr ⟨hu, hw, o, Or.inl ⟨e, e'⟩⟩))
    · rw [out hu cu] at e; rw [in' cw] at e'
      exact cu (step w u cw hu (Or.inr ⟨hw, hu, osymm o, Or.inl ⟨e', e⟩⟩))
    · rw [out hu cu] at e; rw [out hw cw] at e'; exact hP u w hu hw o (e.trans e'.symm)
  obtain ⟨t, ht, hm⟩ := missed hx hT hp hB fit free
  have ac := fun {u} (hu : u ∈ t) => active_of_untouched hx hT ht hu
  have bs := hT t (mem_untouched.1 ht).1
  -- three different colours among four: `i` or `j` occurs
  have some : ∃ u ∈ t, k u = i ∨ k u = j := by
    by_contra! c
    have hc : (t.image k).card = 3 := by
      rw [Finset.card_image_of_injOn, bs.2]
      intro u hu w hw e
      by_contra q
      exact hP u w (ac hu) (ac hw) (base_orth bs hu hw q) e
    have : t.image k ⊆ (Finset.univ.erase i).erase j := fun q hq => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
      exact Finset.mem_erase.2 ⟨(c u hu).2, Finset.mem_erase.2 ⟨(c u hu).1, Finset.mem_univ _⟩⟩
    have := Finset.card_le_card this
    rw [hc, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨n.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)] at this
    exact absurd this (by decide)
  have iout : ∀ u ∈ t, k u = i → u ∉ R := fun u hu e h => hm u hu ((in' h).trans e)
  have jin : ∀ u ∈ t, k u = j → u ∈ R := fun u hu e => by
    by_contra h; exact hm u hu ((out (ac hu) h).2 e)
  by_cases ci : ∃ u ∈ t, k u = i
  · exfalso
    obtain ⟨u, hu, e⟩ := ci
    by_cases cj : ∃ w ∈ t, k w = j
    · obtain ⟨w, hw, e'⟩ := cj
      have q : u ≠ w := by rintro rfl; exact n (e.symm.trans e')
      exact iout u hu e (step w u (jin w hw e') (ac hu)
        (Or.inr ⟨ac hw, ac hu, base_orth bs hw hu q.symm, Or.inr ⟨e', e, t, ht, hw, hu⟩⟩))
    · push Not at cj
      exact iout u hu e ⟨ac hu, u, ⟨t, ht, hu, e, cj⟩, .refl⟩
  · obtain ⟨w, hw, e⟩ := some
    push Not at ci
    have e := e.resolve_left (ci w hw)
    obtain ⟨-, u, h1, h2⟩ := jin w hw e
    exact ⟨u, w, h1, ⟨t, ht, hw, e, ci⟩, h2⟩

/-- The quadrants are such an assignment. -/
theorem quadrant_fits (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) :
    Fits x p (fun u => quadrant p a b (x u)) ∧ Proper x p (fun u => quadrant p a b (x u)) :=
  ⟨⟨fun _ _ hh hu o => (geo_right hx hp X hh hu o).1, fun _ _ _ _ hu hw o _ _ => (geo_obtuse hp X hu hw o).1⟩,
    fun _ _ hu hw o => (geo_obtuse hp X hu hw o).1⟩

end QuadrantSwitches
