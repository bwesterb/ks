import TwoOmitted.Route
import TwoOmitted.Geometry

/-!
# Two rays left out of a proper three-labelling: the theorems (math-model 049zzp)

No hypothesis from another text.  `Family G B` holds for all lists of bases of different rays in space (`family_of_rays`).
-/

set_option linter.unusedSectionVars false

namespace TwoOmitted.Main

open Classical
open TriangleRules (GraphUncolourable)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : Finset (Finset V)} {c : V → Fin 3} {x y p h : V}

/-! ### Section 1 -/

/-- The number of failures, with multiplicity, is `r(x) + r(y)`. -/
theorem failures (hF : Family G B) (hc : Proper G c x y) (hxy : x ≠ y) :
    ∑ t ∈ B, (Finset.univ.filter fun i => Fails c x y t i).card = mult B x + mult B y := by
  unfold mult
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have one : ∀ a b : Fin 3, a ≠ b → (Finset.univ.filter fun i => i ≠ a ∧ i ≠ b).card = 1 := by decide
  have two : ∀ a : Fin 3, (Finset.univ.filter fun i => i ≠ a).card = 2 := by decide
  by_cases hx : x ∈ t <;> by_cases hy : y ∈ t <;> simp only [hx, hy, ite_true, ite_false]
  · obtain ⟨w, -, -, -, f⟩ := two_holes (c := c) hF hxy ht hx hy
    simp only [f]; convert two (c w)
  · obtain ⟨v, w, -, -, -, -, -, -, d, f⟩ := one_hole hF hc ht hx hy
    simp only [f]; convert one _ _ d
  · obtain ⟨v, w, -, -, -, -, -, -, d, f⟩ := one_hole hF hc.symm ht hy hx
    simp only [fails_comm (x := x), f]; convert one _ _ d
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun i _ => no_fail hF hc ht hx hy i

/-- **The complete test**: some class extends iff some label has no failure or a hole sees fewer than three labels. -/
theorem criterion (hF : Family G B) (hc : Proper G c x y) (hxy : x ≠ y) (rx : mult B x ≤ 2) (ry : mult B y ≤ 2) :
    Extends G B c x y ↔ (∃ i, ∀ t ∈ B, ¬Fails c x y t i) ∨ (seen G c x y x).card < 3 ∨ (seen G c x y y).card < 3 :=
  TwoOmitted.criterion hF hc hxy rx ry

/-- **The six rows are all**: if every label fails, up to exchanging the holes and renaming the labels. -/
theorem six_rows (hF : Family G B) (hc : Proper G c x y) (hxy : x ≠ y) (rx : mult B x ≤ 2) (ry : mult B y ≤ 2)
    (hs : ∀ i, ∃ t ∈ B, Fails c x y t i) : ∃ R ∈ rows, ∃ π, Fits B c x y R π ∨ Fits B c y x R π :=
  TwoOmitted.six_rows hF hc hxy rx ry hs

/-! ### Section 2 -/

/-- In an uncolourable family the six rows, with the last column of the table. -/
theorem table (hF : Family G B) (hU : GraphUncolourable G B) (hc : Proper G c x y) (hxy : x ≠ y) (rx : mult B x ≤ 2) (ry : mult B y ≤ 2) :
    ∃ R ∈ rows, ∃ π, (Fits B c x y R π ∧ R.mx ≤ mm G B x y x ∧ R.my ≤ mm G B x y y) ∨
      (Fits B c y x R π ∧ R.mx ≤ mm G B x y y ∧ R.my ≤ mm G B x y x) :=
  TwoOmitted.table hF hU hc hxy rx ry

/-- A label failing only at bases through `x` has a supported neighbour of `x`; any `r`. -/
theorem support (hU : GraphUncolourable G B) (hc : Proper G c x y) {i : Fin 3} (hi : ∀ t ∈ B, Fails c x y t i → x ∈ t) :
    ∃ w ∈ supported G B x y x, c w = i := TwoOmitted.support hU hc hi

/-- Holes that are not joined: `m(x) + m(y) ≥ 3`, in every row and for any `r`. -/
theorem sum_three (hF : Family G B) (hU : GraphUncolourable G B) (hc : Proper G c x y) (hn : ¬G.Adj x y) : 3 ≤ mm G B x y x + mm G B x y y :=
  TwoOmitted.sum_three hF hU hc hn

/-- The count before labelling is at least `m(x)`, and one more if the other hole is counted. -/
theorem early_ge : mm G B x y x + (if y ∈ early G B x then 1 else 0) ≤ (early G B x).card := TwoOmitted.early_ge

/-- One of the holes is ordinary with count at least two. -/
theorem pair_count (hF : Family G B) (hU : GraphUncolourable G B) (hc : Proper G c x y) (hxy : x ≠ y) (rx : mult B x ≤ 2) (ry : mult B y ≤ 2) :
    (mult B x = 2 ∧ 2 ≤ (early G B x).card) ∨ (mult B y = 2 ∧ 2 ≤ (early G B y).card) := TwoOmitted.pair_count hF hU hc hxy rx ry

/-- Two ordinary holes in a common basis: counts at least three. -/
theorem both_three (hF : Family G B) (hU : GraphUncolourable G B) (hc : Proper G c x y) (hxy : x ≠ y) (rx : mult B x = 2) (ry : mult B y = 2)
    (hco : Common B x y) : 3 ≤ (early G B x).card ∧ 3 ≤ (early G B y).card := TwoOmitted.both_three hF hU hc hxy rx ry hco

/-! ### Section 3 -/

/-- The inequality, general case. -/
theorem exchange (hF : Family G B) (hU : GraphUncolourable G B) (rp : mult B p = 1) (hh : h ∈ CC G B p) :
    need B p h ≤ extra G B p h + (mates B h ∩ (CC G B p ∪ big B)).card := TwoOmitted.exchange hF hU rp hh

/-- The inequality, flat case. -/
theorem exchange_flat (hF : Family G B) (hU : GraphUncolourable G B) (flat : ∀ v, mult B v ≤ 2) (rp : mult B p = 1) (hh : h ∈ CC G B p) :
    2 + (if Common B p h then 1 else 0) ≤ extra G B p h + (mates B h ∩ CC G B p).card := by
  have := TwoOmitted.exchange hF hU rp hh
  have e : big B = ∅ := Finset.filter_eq_empty_iff.2 fun v _ => by have := flat v; omega
  rwa [e, Finset.union_empty] at this

/-- No common basis, no extra neighbour: an eligible mate in each basis of `h`. -/
theorem each_wing (hF : Family G B) (hU : GraphUncolourable G B) (rp : mult B p = 1) (hh : h ∈ CC G B p) (nc : ¬Common B p h)
    (h0 : extra G B p h = 0) : ∀ t ∈ B, h ∈ t → ∃ u ∈ t, u ≠ h ∧ u ∈ CC G B p ∪ big B := fun _ ht hht => TwoOmitted.each_wing hF hU rp hh nc h0 ht hht

/-- **Discarding never loses a member of `C_p`**, in any order. -/
theorem discard_keeps (hF : Family G B) (hU : GraphUncolourable G B) (rp : mult B p = 1) {S : Finset V} (hS : Reached G B p S) : CC G B p ⊆ S :=
  reached_keeps hF hU rp hS

/-! ### Section 4 -/

/-- **An odd cycle of length at least five, or a path between two positive holes**, through `h`. -/
theorem route (hF : Family G B) (hU : GraphUncolourable G B) (flat : ∀ v, mult B v ≤ 2) (rp : mult B p = 1) (hh : h ∈ CC G B p)
    (h0 : extra G B p h = 0) : ∃ e, EdgeOf B h e ∧ ((∃ es, OddCycleRoute B es ∧ e ∈ es) ∨ ∃ es inner, PathRoute G B p es inner ∧ e ∈ inner) := by
  obtain ⟨e, _, h1, -, ⟨es, a, b, -⟩ | ⟨es, inner, a, b, -⟩⟩ := route_exists hF hU rp flat hh h0
  exacts [⟨e, h1, Or.inl ⟨es, a, b⟩⟩, ⟨e, h1, Or.inr ⟨es, inner, a, b⟩⟩]

/-- **A common basis: two routes with different next edges.**  The other basis of `h` is `{h, g, g'}` with `g`, `g'` ordinary, and there is a route
through `h` using the edge of `g` and one using that of `g'`. -/
theorem two_routes (hF : Family G B) (hU : GraphUncolourable G B) (flat : ∀ v, mult B v ≤ 2) (rp : mult B p = 1) (hh : h ∈ CC G B p)
    (h0 : extra G B p h = 0) (hco : Common B p h) : ∃ t ∈ B, p ∉ t ∧ ∃ g g', t = {h, g, g'} ∧ h ≠ g ∧ h ≠ g' ∧ g ≠ g' ∧ mult B g = 2 ∧ mult B g' = 2 ∧
      RouteWith G B p h g ∧ RouteWith G B p h g' := by
  have rh := (Finset.mem_filter.1 hh).2.1
  obtain ⟨t1, t2, n, b1, b2, h1, h2, all⟩ := mult_two rh
  obtain ⟨t0, b0, p0, e0⟩ := mult_one rp
  obtain ⟨t, ht, hht, pt⟩ : ∃ t ∈ B, h ∈ t ∧ p ∉ t := by
    by_cases k : p ∈ t1
    · exact ⟨t2, b2, h2, fun k' => n ((e0 _ b1 k).trans (e0 _ b2 k').symm)⟩
    · exact ⟨t1, b1, h1, k⟩
  obtain ⟨g, g', d1, d2, d3, e⟩ := hF.others ht hht
  have r1 := route_common hF hU rp flat hh h0 hco ht hht pt (g := g) (by rw [e]; simp) d1.symm
  have r2 := route_common hF hU rp flat hh h0 hco ht hht pt (g := g') (by rw [e]; simp) d2.symm
  have two : ∀ {g}, RouteWith G B p h g → mult B g = 2 := by
    rintro g ⟨_, eg, -, k, r⟩
    have m : eg ∈ (basisGraph B).edgeSet := by
      rcases r with ⟨es, ⟨t, w, -, -, -, rfl⟩, -, b⟩ | ⟨es, inner, ⟨s, t, w, u, v, eu, ev, -, -, -, -, -, -, -, -, rfl, -⟩, -, b⟩
      · exact w.edges_subset_edgeSet b
      · exact w.edges_subset_edgeSet b
    induction eg with
    | h a b =>
      have m := (SimpleGraph.mem_edgeSet _).1 m
      have : B.filter (fun t => g ∈ t) = {a, b} := by ext t; rw [mem_filter_mult, ← k, Sym2.mem_iff]; simp
      unfold mult; rw [this, Finset.card_pair m.ne]
  exact ⟨t, ht, pt, g, g', e, d1, d2, d3, two r1, two r2, r1, r2⟩

end TwoOmitted.Main
