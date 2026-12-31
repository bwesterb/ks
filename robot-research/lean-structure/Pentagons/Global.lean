import Pentagons.Triangle

/-! # The sum over all triangles: section 2 -/

open Classical Finset OddHoles

namespace Pentagons
variable {V : Type} {G : SimpleGraph V} [Fintype V]

/-! ### Double counting -/

lemma sum_tri (f : V → ℤ) : ∑ B ∈ triangles G, ∑ x ∈ B, f x = ∑ x, (rr G x : ℤ) * f x := by
  have h : ∀ B ∈ triangles G, ∑ x ∈ B, f x = ∑ x, if x ∈ B then f x else 0 := fun B _ => by
    rw [← sum_filter]; congr 1; ext; simp
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, rr, nsmul_eq_mul]

/-- `∑ r = 3T`. -/
lemma sum_rr : ∑ x, (rr G x : ℤ) = 3 * (triangles G).card := by
  have h := sum_tri (G := G) fun _ => 1
  simp only [mul_one] at h
  rw [← h, sum_congr rfl fun B hB => by rw [sum_const, tri_card hB]]
  simp [mul_comm]

lemma sum_deg : ∑ x, (G.degree x : ℤ) = 2 * G.edgeFinset.card := by exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- The number of edges of `P` that lie in triangles (each such edge lies in one triangle only). -/
noncomputable def inTri (G : SimpleGraph V) (P : Finset V) : ℕ := {B ∈ triangles G | 2 ≤ (P ∩ B).card}.card

/-- **`P₅` counts for every pentagon its edges in triangles.** -/
theorem total_eq : total G = ∑ P ∈ pentagons G, inTri G P := by
  unfold total through inTri
  simp only [card_filter]
  exact sum_comm

lemma mem_pent {P : Finset V} : P ∈ pentagons G ↔ IsPentagon G P := by simp [pentagons]

/-- The triangle on an edge, as a set of at most one member. -/
noncomputable def on (G : SimpleGraph V) (x y : V) : Finset (Finset V) := {B ∈ triangles G | x ∈ B ∧ y ∈ B}

lemma on_le (h4 : NoFourCycle G) {x y : V} (h : x ≠ y) : (on G x y).card ≤ 1 := by
  rw [card_le_one]; intro s hs t ht
  simp only [on, mem_filter] at hs ht
  exact tri_unique h4 hs.1 ht.1 h hs.2.1 hs.2.2 ht.2.1 ht.2.2

/-- A triangle that meets a pentagon in two vertices contains one of its edges. -/
lemma inTri_sub (h4 : NoFourCycle G) {a b c d e : V} (h : Cyc G a b c d e) {B : Finset V} (hB : B ∈ triangles G)
    (h2 : 2 ≤ (({a, b, c, d, e} : Finset V) ∩ B).card) : B ∈ on G a b ∨ B ∈ on G b c ∨ B ∈ on G c d ∨ B ∈ on G d e ∨ B ∈ on G e a := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < _ by exact h2)
  rw [mem_inter] at hx hy
  have k := tri_adj hB hx.2 hy.2 hxy
  have c1 := h.chord h4
  have c2 := h.rot.chord h4
  have c3 := h.rot.rot.chord h4
  have c4 := h.rot.rot.rot.chord h4
  have c5 := h.rot.rot.rot.rot.chord h4
  obtain ⟨hx, xB⟩ := hx
  obtain ⟨hy, yB⟩ := hy
  simp only [mem_insert, mem_singleton] at hx hy
  simp only [on, mem_filter, hB, true_and]
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact absurd k ‹_›
    | exact absurd k.symm ‹_›
    | simp only [xB, yB, true_and, and_self, true_or, or_true]

lemma inTri_eq (h4 : NoFourCycle G) {a b c d e : V} (h : Cyc G a b c d e) :
    inTri G {a, b, c, d, e} ≤ (on G a b).card + (on G b c).card + (on G c d).card + (on G d e).card + (on G e a).card := by
  have hs : ({B ∈ triangles G | 2 ≤ (({a, b, c, d, e} : Finset V) ∩ B).card} : Finset (Finset V)) ⊆
      on G a b ∪ on G b c ∪ on G c d ∪ on G d e ∪ on G e a := fun B hB => by
    rw [mem_filter] at hB
    have := inTri_sub h4 h hB.1 hB.2
    simp only [mem_union]; tauto
  refine (card_le_card hs).trans ?_
  have h1 := card_union_le (on G a b ∪ on G b c ∪ on G c d ∪ on G d e) (on G e a)
  have h2 := card_union_le (on G a b ∪ on G b c ∪ on G c d) (on G d e)
  have h3 := card_union_le (on G a b ∪ on G b c) (on G c d)
  have h5 := card_union_le (on G a b) (on G b c)
  omega

/-- **`P₅ ≤ 5 C₅`.** -/
theorem total_le (h4 : NoFourCycle G) : total G ≤ 5 * (pentagons G).card := by
  rw [total_eq, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun P hP => ?_
  obtain ⟨a, b, c, d, e, h, rfl⟩ := pent_iff.1 (mem_pent.1 hP)
  refine (inTri_eq h4 h).trans ?_
  have h1 := on_le h4 h.ab.ne
  have h2 := on_le h4 h.bc.ne
  have h3 := on_le h4 h.cd.ne
  have h5 := on_le h4 h.de.ne
  have h6 := on_le h4 h.ea.ne
  omega

/-! ### The expansion (3) -/

/-- `h = d - 4`. -/
noncomputable def hh (G : SimpleGraph V) (x : V) : ℤ := (G.degree x : ℤ) - 4
/-- `a = r - 1`. -/
noncomputable def aa (G : SimpleGraph V) (x : V) : ℤ := (rr G x : ℤ) - 1
/-- `A = ∑ a(y)` over the neighbours. -/
noncomputable def AA (G : SimpleGraph V) (x : V) : ℤ := ∑ y ∈ G.neighborFinset x, aa G y
/-- The bracket of (3). -/
noncomputable def bracket (G : SimpleGraph V) (x : V) : ℤ := hh G x * (hh G x - 1 + 2 * aa G x + AA G x) - 2 * aa G x * (aa G x - 1)

lemma sum_swap (f g : V → ℤ) : ∑ x, f x * ∑ y ∈ G.neighborFinset x, g y = ∑ y, g y * ∑ x ∈ G.neighborFinset y, f x := by
  simp only [SimpleGraph.neighborFinset_eq_filter, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj x y
  · rw [ite_eq_left h, ite_eq_left h.symm]; ring
  · rw [ite_eq_right h, ite_eq_right fun k => h k.symm]; ring

/-- **(3) as an identity**: the terms dropped in the text are `#{k = 0} + #{k = 3}`, summed over the triangles. -/
theorem total_identity (h4 : NoFourCycle G) : (total G : ℤ) = 14 * G.edgeFinset.card + (15 - Fintype.card V) * (triangles G).card -
    24 * Fintype.card V + ∑ x, bracket G x + ∑ B ∈ triangles G, (({z ∈ far G B | kk G B z = 0}.card : ℤ) + {z ∈ far G B | kk G B z = 3}.card) := by
  have h1 : (total G : ℤ) = ∑ B ∈ triangles G, (9 - (Fintype.card V : ℤ) + ∑ x ∈ B, ((ss G x : ℤ) - G.degree x) +
      (({z ∈ far G B | kk G B z = 0}.card : ℤ) + {z ∈ far G B | kk G B z = 3}.card)) := by
    rw [total]; push_cast
    exact sum_congr rfl fun B hB => by rw [through_formula h4 hB]; ring
  rw [h1, sum_add_distrib, sum_add_distrib, sum_const, sum_tri, nsmul_eq_mul]
  congr 1
  have hs : ∀ x, (ss G x : ℤ) = ∑ y ∈ G.neighborFinset x, hh G y + 3 * G.degree x - 2 * rr G x := by
    intro x
    have h2 := ss_eq h4 x
    have h3 : ((∑ y ∈ G.neighborFinset x, (G.degree y - 1) : ℕ) : ℤ) = ∑ y ∈ G.neighborFinset x, (hh G y + 3) := by
      push_cast
      refine sum_congr rfl fun y hy => ?_
      have : 0 < G.degree y := (G.degree_pos_iff_exists_adj y).2 ⟨x, by simpa using ((G.mem_neighborFinset x y).1 hy).symm⟩
      rw [hh, Nat.cast_sub this]; push_cast; ring
    rw [sum_add_distrib, sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul] at h3
    zify at h2
    push_cast at h3
    linarith
  have h5 : ∑ x, (rr G x : ℤ) * ∑ y ∈ G.neighborFinset x, hh G y = ∑ x, hh G x * (G.degree x + AA G x) := by
    rw [sum_swap]
    refine sum_congr rfl fun x _ => ?_
    have : ∑ y ∈ G.neighborFinset x, (rr G y : ℤ) = ∑ y ∈ G.neighborFinset x, (aa G y + 1) := sum_congr rfl fun y _ => by rw [aa]; ring
    rw [this, sum_add_distrib, sum_const, SimpleGraph.card_neighborFinset_eq_degree, AA]; simp only [nsmul_eq_mul, mul_one]; ring
  have h6 : ∑ x, (rr G x : ℤ) * ((ss G x : ℤ) - G.degree x) =
      ∑ x, (rr G x : ℤ) * ∑ y ∈ G.neighborFinset x, hh G y + ∑ x, (2 * (rr G x : ℤ) * G.degree x - 2 * (rr G x : ℤ) ^ 2) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by rw [hs]; ring
  have h7 : ∑ x, (hh G x * (G.degree x + AA G x) + (2 * (rr G x : ℤ) * G.degree x - 2 * (rr G x : ℤ) ^ 2)) =
      ∑ x, (bracket G x + (7 * (G.degree x : ℤ) + 2 * rr G x - 24)) := by
    refine sum_congr rfl fun x _ => ?_
    simp only [bracket, hh, aa]; ring
  rw [h6, h5, ← sum_add_distrib, h7]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_rr, sum_deg, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **Inequality (3).** -/
theorem total_ge (h4 : NoFourCycle G) : 14 * (G.edgeFinset.card : ℤ) + (15 - Fintype.card V) * (triangles G).card -
    24 * Fintype.card V + ∑ x, bracket G x ≤ total G := by
  rw [total_identity h4]
  have : 0 ≤ ∑ B ∈ triangles G, (({z ∈ far G B | kk G B z = 0}.card : ℤ) + {z ∈ far G B | kk G B z = 3}.card) :=
    sum_nonneg fun B _ => by positivity
  linarith

end Pentagons
