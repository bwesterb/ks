import TwoOmitted.Basic

/-!
# Sections 1 and 2: the six rows and the supporting bases
-/

set_option linter.unusedSectionVars false

namespace TwoOmitted

/-- The lists of at most two labels. -/
def short : List (List (Fin 3)) := [] :: ((List.finRange 3).map fun a => [a]) ++ (List.finRange 3).flatMap fun a => (List.finRange 3).map fun b => [a, b]

lemma mem_short (l : List (Fin 3)) (h : l.length ≤ 2) : l ∈ short := by
  match l, h with
  | [], _ => decide
  | [a], _ => revert a; decide
  | [a, b], _ => revert a b; decide
  | _ :: _ :: _ :: _, h => simp at h

def fitsL (C X Y : List (Fin 3)) (R : Row) (π : Equiv.Perm (Fin 3)) : Prop :=
  C.Perm (R.common.map π) ∧ X.Perm (R.wingsX.map π) ∧ Y.Perm (R.wingsY.map π)

instance (C X Y : List (Fin 3)) (R : Row) (π : Equiv.Perm (Fin 3)) : Decidable (fitsL C X Y R π) := by unfold fitsL; infer_instance

def rowB (C X Y : List (Fin 3)) : Bool := rows.any fun R => decide (∃ π, fitsL C X Y R π ∨ fitsL C Y X R π)
def allB (C X Y : List (Fin 3)) : Bool := (List.finRange 3).all fun i => X.contains i || Y.contains i || C.any fun a => i != a

theorem rows_checkB : (short.all fun C => short.all fun X => short.all fun Y =>
    !(decide (C.length ≤ 1 ∧ X.length + C.length ≤ 2 ∧ Y.length + C.length ≤ 2) && allB C X Y) || rowB C X Y) = true := by decide +kernel

theorem rows_check (C X Y : List (Fin 3)) (h1 : C.length ≤ 1) (h2 : X.length + C.length ≤ 2) (h3 : Y.length + C.length ≤ 2)
    (h : ∀ i, i ∈ X ∨ i ∈ Y ∨ ∃ a ∈ C, i ≠ a) : ∃ R ∈ rows, ∃ π, fitsL C X Y R π ∨ fitsL C Y X R π := by
  have k := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 rows_checkB C (mem_short C (by omega))) X (mem_short X (by omega))) Y (mem_short Y (by omega))
  have a : allB C X Y = true := by
    unfold allB; rw [List.all_eq_true]; intro i _
    rcases h i with h | h | ⟨a, ha, h⟩
    · simp [h]
    · simp [h]
    · simp only [Bool.or_eq_true, List.any_eq_true]; exact Or.inr ⟨a, ha, by simpa using h⟩
  rw [a, decide_eq_true ⟨h1, h2, h3⟩] at k
  have k : rowB C X Y = true := by simpa using k
  obtain ⟨R, hR, k⟩ := List.any_eq_true.1 k
  exact ⟨R, hR, of_decide_eq_true k⟩

theorem rows_bounds : ∀ R ∈ rows, R.mx = (Finset.univ.filter fun i => i ∉ R.wingsY).card ∧ R.my = (Finset.univ.filter fun i => i ∉ R.wingsX).card := by decide

theorem rows_kinds : ∀ R ∈ rows, (R.common = [] ∧ R.wingsY.length = 2 ∧ 2 ≤ R.my) ∨ (R.common = [] ∧ R.wingsX.length = 2 ∧ R.wingsY.length = 2 ∧ R.mx = 1 ∧ R.my = 1) ∨
    (R.common.length = 1 ∧ R.wingsY.length = 1 ∧ (R.wingsX.length = 0 ∨ R.wingsX.length = 1) ∧ 2 ≤ R.mx ∧ 2 ≤ R.my) := by decide

open Classical
open TriangleRules (GraphUncolourable)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : Finset (Finset V)} {c : V → Fin 3} {x y : V}

lemma card_bind_one {α β : Type} (s : Multiset α) (f : α → Multiset β) (h : ∀ a ∈ s, (f a).card = 1) : (s.bind f).card = s.card := by
  have : s.map (Multiset.card ∘ f) = s.map fun _ => 1 := Multiset.map_congr rfl h
  rw [Multiset.card_bind, this]; simp

lemma third_comm : third B c x y = third B c y x := by
  unfold third; simp only [fails_comm, and_comm]

lemma card_wings (hF : Family G B) (h : Proper G c x y) : (wings B c x y).card = (B.filter fun t => x ∈ t ∧ y ∉ t).card := by
  unfold wings
  rw [card_bind_one]; · rfl
  intro t ht
  obtain ⟨tB, hx, hy⟩ := Finset.mem_filter.1 (Finset.mem_def.2 ht)
  obtain ⟨v, w, -, -, -, -, -, -, h1, h2⟩ := one_hole hF h tB hx hy
  change (Finset.univ.filter fun i => Fails c x y t i).card = 1
  rw [Finset.filter_congr fun i _ => h2 i]
  generalize c v = a at h1; generalize c w = b at h1; clear h2; revert a b
  decide

lemma third_eq (hF : Family G B) (hxy : x ≠ y) {t : Finset V} (ht : t ∈ B) (hx : x ∈ t) (hy : y ∈ t) :
    ∃ w, x ≠ w ∧ y ≠ w ∧ t = {x, y, w} ∧ third B c x y = {c w} := by
  obtain ⟨w, h1, h2, e, h3⟩ := two_holes (c := c) hF hxy ht hx hy
  refine ⟨w, h1, h2, e, ?_⟩
  have : (B.filter fun t => x ∈ t ∧ y ∈ t) = {t} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨a, b, d⟩ => hF.unique a ht hxy b d hx hy, fun e => e ▸ ⟨ht, hx, hy⟩⟩
  unfold third; rw [this, Finset.singleton_val, Multiset.singleton_bind]
  rw [Finset.filter_congr fun i _ => (not_congr (h3 i)).trans not_not]
  have : (Finset.univ.filter fun i => i = c w) = {c w} := by ext i; simp
  rw [this]; rfl

lemma third_zero (h : ¬Common B x y) : third B c x y = 0 := by
  have : (B.filter fun t => x ∈ t ∧ y ∈ t) = ∅ := by
    ext s; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; exact fun a => h ⟨s, a⟩
  unfold third; rw [this]; rfl

lemma card_third (hF : Family G B) (hxy : x ≠ y) : (third B c x y).card = (B.filter fun t => x ∈ t ∧ y ∈ t).card ∧ (third B c x y).card ≤ 1 := by
  by_cases h : Common B x y
  · obtain ⟨t, ht, hx, hy⟩ := h
    obtain ⟨w, -, -, -, e⟩ := third_eq (c := c) hF hxy ht hx hy
    have : (B.filter fun t => x ∈ t ∧ y ∈ t) = {t} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨a, b, d⟩ => hF.unique a ht hxy b d hx hy, fun e => e ▸ ⟨ht, hx, hy⟩⟩
    rw [e, this]; simp
  · have : (B.filter fun t => x ∈ t ∧ y ∈ t) = ∅ := by
      ext s; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; exact fun a => h ⟨s, a⟩
    rw [third_zero h, this]; simp

lemma mult_eq (hF : Family G B) (h : Proper G c x y) (hxy : x ≠ y) : mult B x = (wings B c x y).card + (third B c x y).card := by
  rw [card_wings hF h, (card_third hF hxy).1, ← Finset.card_union_of_disjoint]
  · unfold mult; congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  · rw [Finset.disjoint_filter]; tauto

lemma mem_wings {i : Fin 3} : i ∈ wings B c x y ↔ ∃ t ∈ B, x ∈ t ∧ y ∉ t ∧ Fails c x y t i := by
  unfold wings; simp only [Multiset.mem_bind, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

lemma fails_cases (hF : Family G B) (h : Proper G c x y) (hxy : x ≠ y) {i : Fin 3} {t : Finset V} (ht : t ∈ B) (f : Fails c x y t i) :
    (i ∈ wings B c x y ∧ y ∉ t) ∨ (i ∈ wings B c y x ∧ x ∉ t) ∨ ((∃ a ∈ third B c x y, i ≠ a) ∧ x ∈ t ∧ y ∈ t) := by
  by_cases hx : x ∈ t <;> by_cases hy : y ∈ t
  · right; right
    obtain ⟨w, h1, h2, e, h3⟩ := third_eq (c := c) hF hxy ht hx hy
    exact ⟨⟨c w, by rw [h3]; simp, fun k => f w (by rw [e]; simp) ⟨h1.symm, h2.symm, k.symm⟩⟩, hx, hy⟩
  · exact Or.inl ⟨mem_wings.2 ⟨t, ht, hx, hy, f⟩, hy⟩
  · exact Or.inr (Or.inl ⟨mem_wings.2 ⟨t, ht, hy, hx, fails_comm.1 f⟩, hx⟩)
  · exact absurd f (no_fail hF h ht hx hy i)

/-- **Section 1: the full list of the six rows**, up to exchanging the holes and renaming the labels. -/
theorem six_rows (hF : Family G B) (h : Proper G c x y) (hxy : x ≠ y) (rx : mult B x ≤ 2) (ry : mult B y ≤ 2)
    (hs : ∀ i, ∃ t ∈ B, Fails c x y t i) : ∃ R ∈ rows, ∃ π, Fits B c x y R π ∨ Fits B c y x R π := by
  have e1 := mult_eq hF h hxy
  have e2 := mult_eq hF h.symm hxy.symm
  have c1 := (card_third (c := c) hF hxy).2
  have all : ∀ i, i ∈ wings B c x y ∨ i ∈ wings B c y x ∨ ∃ a ∈ third B c x y, i ≠ a := fun i => by
    obtain ⟨t, ht, f⟩ := hs i
    rcases fails_cases hF h hxy ht f with k | k | k
    exacts [Or.inl k.1, Or.inr (Or.inl k.1), Or.inr (Or.inr k.1)]
  unfold Fits
  rw [third_comm (x := y)] at *
  generalize wings B c x y = X at *
  generalize wings B c y x = Y at *
  generalize third B c x y = C at *
  induction X using Quotient.inductionOn; rename_i X
  induction Y using Quotient.inductionOn; rename_i Y
  induction C using Quotient.inductionOn; rename_i C
  simp only [Multiset.quot_mk_to_coe, Multiset.coe_card, Multiset.mem_coe, Multiset.coe_eq_coe] at *
  exact rows_check C X Y c1 (by omega) (by omega) all

/-! ### Section 2 -/

lemma supported_comm (u : V) : supported G B x y u = supported G B y x u := by
  unfold supported; congr 1; ext w; tauto
lemma mm_comm (u : V) : mm G B x y u = mm G B y x u := by unfold mm; rw [supported_comm]

/-- **Section 2**: a label that fails only at bases through `x` has a supported neighbour of `x`.  No bound on `r`. -/
theorem support (hU : GraphUncolourable G B) (h : Proper G c x y) {i : Fin 3} (hi : ∀ t ∈ B, Fails c x y t i → x ∈ t) :
    ∃ w ∈ supported G B x y x, c w = i := by
  by_contra n; push Not at n
  obtain ⟨t, ht, f⟩ := hU ({v | v ∈ cls c x y i ∧ ¬G.Adj x v} ∪ {x}) (by
    rintro u (hu | rfl) v (hv | rfl)
    · exact h.indep hu.1 hv.1
    · exact fun a => hu.2 a.symm
    · exact hv.2
    · exact G.irrefl)
  have hx : x ∉ t := fun k => f x k (Or.inr rfl)
  have : ¬Fails c x y t i := fun k => hx (hi t ht k)
  unfold Fails at this; push Not at this
  obtain ⟨w, wt, k⟩ := this
  have a : G.Adj x w := by by_contra a; exact f w wt (Or.inl ⟨k, a⟩)
  exact n w (by simp only [supported, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨k.1, k.2.1, a, t, ht, wt, hx⟩) k.2.2

/-- **Section 2, both holes selected**: if the holes are not joined, every label has a neighbour of one of them in a basis avoiding both. -/
theorem support_both (hF : Family G B) (hU : GraphUncolourable G B) (h : Proper G c x y) (hn : ¬G.Adj x y) (i : Fin 3) :
    ∃ w ∈ cls c x y i, (G.Adj x w ∨ G.Adj y w) ∧ ∃ t ∈ B, w ∈ t ∧ x ∉ t ∧ y ∉ t := by
  obtain ⟨t, ht, f⟩ := hU ({v | v ∈ cls c x y i ∧ ¬G.Adj x v ∧ ¬G.Adj y v} ∪ {x, y}) (by
    rintro u (hu | rfl | rfl) v (hv | rfl | rfl)
    · exact h.indep hu.1 hv.1
    · exact fun a => hu.2.1 a.symm
    · exact fun a => hu.2.2 a.symm
    · exact hv.2.1
    · exact G.irrefl
    · exact hn
    · exact hv.2.2
    · exact fun a => hn a.symm
    · exact G.irrefl)
  have hx : x ∉ t := fun k => f x k (Or.inr (Or.inl rfl))
  have hy : y ∉ t := fun k => f y k (Or.inr (Or.inr rfl))
  have := no_fail hF h ht hx hy i
  unfold Fails at this; push Not at this
  obtain ⟨w, wt, k⟩ := this
  refine ⟨w, k, ?_, t, ht, wt, hx, hy⟩
  by_contra a; push Not at a
  exact f w wt (Or.inl ⟨k, a⟩)

/-- Holes that are not joined: `m(x) + m(y) ≥ 3`.  No bound on `r`. -/
theorem sum_three (hF : Family G B) (hU : GraphUncolourable G B) (h : Proper G c x y) (hn : ¬G.Adj x y) : 3 ≤ mm G B x y x + mm G B x y y := by
  have : (Finset.univ : Finset (Fin 3)) ⊆ (supported G B x y x ∪ supported G B x y y).image c := fun i _ => by
    obtain ⟨w, k, a, t, ht, wt, hx, hy⟩ := support_both hF hU h hn i
    refine Finset.mem_image.2 ⟨w, ?_, k.2.2⟩
    simp only [supported, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases a with a | a
    · exact Or.inl ⟨k.1, k.2.1, a, t, ht, wt, hx⟩
    · exact Or.inr ⟨k.1, k.2.1, a, t, ht, wt, hy⟩
  have a := (Finset.card_le_card this).trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at a
  exact a.trans (Finset.card_union_le _ _)

/-- `m(x)` is at least the number of labels that do not fail at the wings of `y`. -/
lemma mm_ge (hF : Family G B) (hU : GraphUncolourable G B) (h : Proper G c x y) (hxy : x ≠ y) :
    (Finset.univ.filter fun i => i ∉ wings B c y x).card ≤ mm G B x y x := by
  have : (Finset.univ.filter fun i => i ∉ wings B c y x) ⊆ (supported G B x y x).image c := fun i hi => by
    have hi := (Finset.mem_filter.1 hi).2
    obtain ⟨w, hw, e⟩ := support (i := i) hU h fun t ht f => by
      rcases fails_cases hF h hxy ht f with k | k | k
      · by_contra hx; exact no_fail hF h ht hx k.2 i f
      · exact absurd k.1 hi
      · exact k.2.1
    exact Finset.mem_image.2 ⟨w, hw, e⟩
  exact (Finset.card_le_card this).trans Finset.card_image_le

lemma card_perm (l : List (Fin 3)) (π : Equiv.Perm (Fin 3)) :
    (Finset.univ.filter fun i => i ∉ ((l.map π : List (Fin 3)) : Multiset (Fin 3))).card = (Finset.univ.filter fun i => i ∉ l).card := by
  refine Finset.card_bij (fun i _ => π.symm i) (fun i hi => ?_) (fun i _ j _ e => π.symm.injective e) fun i hi => ⟨π i, ?_, by simp⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_coe, List.mem_map, not_exists, not_and] at hi ⊢
    exact fun k => hi _ k (by simp)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_coe, List.mem_map, not_exists, not_and] at hi ⊢
    exact fun j hj e => hi (π.injective e ▸ hj)

/-- The last column. -/
lemma bounds (hF : Family G B) (hU : GraphUncolourable G B) (h : Proper G c x y) (hxy : x ≠ y) {R : Row} (hR : R ∈ rows) {π : Equiv.Perm (Fin 3)}
    (f : Fits B c x y R π) : R.mx ≤ mm G B x y x ∧ R.my ≤ mm G B x y y := by
  obtain ⟨-, f1, f2⟩ := f
  have a := mm_ge hF hU h hxy
  have b := mm_ge hF hU h.symm hxy.symm
  have k := rows_bounds R hR
  rw [f2, card_perm] at a
  rw [f1, card_perm, mm_comm] at b
  refine ⟨(le_of_eq ?_).trans a, (le_of_eq ?_).trans b⟩
  · exact k.1.trans (by congr)
  · exact k.2.trans (by congr)

/-- **The table of section 1**, with its last column: in an uncolourable family. -/
theorem table (hF : Family G B) (hU : GraphUncolourable G B) (h : Proper G c x y) (hxy : x ≠ y) (rx : mult B x ≤ 2) (ry : mult B y ≤ 2) :
    ∃ R ∈ rows, ∃ π, (Fits B c x y R π ∧ R.mx ≤ mm G B x y x ∧ R.my ≤ mm G B x y y) ∨
      (Fits B c y x R π ∧ R.mx ≤ mm G B x y y ∧ R.my ≤ mm G B x y x) := by
  obtain ⟨R, hR, π, f | f⟩ := six_rows hF h hxy rx ry (all_fail hU h)
  · exact ⟨R, hR, π, Or.inl ⟨f, bounds hF hU h hxy hR f⟩⟩
  · have := bounds hF hU h.symm hxy.symm hR f
    rw [mm_comm, mm_comm (x := y)] at this
    exact ⟨R, hR, π, Or.inr ⟨f, this⟩⟩

/-- **The bound before labelling**, with one more if the other hole is an extra neighbour or a mate of multiplicity at least two. -/
theorem early_ge : mm G B x y x + (if y ∈ early G B x then 1 else 0) ≤ (early G B x).card := by
  have sub : supported G B x y x ⊆ (early G B x).erase y := fun w hw => by
    simp only [supported, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨h1, h2, a, t, ht, wt, xt⟩ := hw
    refine Finset.mem_erase.2 ⟨h2, ?_⟩
    simp only [early, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨a, or_iff_not_imp_left.2 fun k => ?_⟩
    rw [not_not] at k
    obtain ⟨s, hs, xs, ws⟩ := k
    refine Finset.one_lt_card.2 ⟨t, Finset.mem_filter.2 ⟨ht, wt⟩, s, Finset.mem_filter.2 ⟨hs, ws⟩, ?_⟩
    rintro rfl; exact xt xs
  have k := Finset.card_le_card sub
  split_ifs with e
  · rw [Finset.card_erase_of_mem e] at k
    have := Finset.card_pos.2 ⟨y, e⟩
    unfold mm; omega
  · exact k.trans (Finset.card_le_card (Finset.erase_subset _ _))

lemma early_ge' : mm G B x y y + (if x ∈ early G B y then 1 else 0) ≤ (early G B y).card := by rw [mm_comm]; exact early_ge

lemma fits_mult (hF : Family G B) (h : Proper G c x y) (hxy : x ≠ y) {R : Row} {π : Equiv.Perm (Fin 3)} (f : Fits B c x y R π) :
    mult B x = R.wingsX.length + R.common.length ∧ mult B y = R.wingsY.length + R.common.length ∧ (R.common = [] → ¬Common B x y) := by
  have a := mult_eq hF h hxy
  have b := mult_eq hF h.symm hxy.symm
  rw [third_comm (x := y)] at b
  rw [f.1, f.2.1] at a; rw [f.1, f.2.2] at b
  refine ⟨by simpa using a, by simpa using b, fun e ⟨t, ht, hx, hy⟩ => ?_⟩
  obtain ⟨w, -, -, -, k⟩ := third_eq (c := c) hF hxy ht hx hy
  have := f.1; rw [k, e] at this; exact absurd this (Multiset.singleton_ne_zero _)

/-- **One of the two holes is ordinary and has at least two extra neighbours or mates of multiplicity at least two.** -/
theorem pair_count (hF : Family G B) (hU : GraphUncolourable G B) (h : Proper G c x y) (hxy : x ≠ y) (rx : mult B x ≤ 2) (ry : mult B y ≤ 2) :
    (mult B x = 2 ∧ 2 ≤ (early G B x).card) ∨ (mult B y = 2 ∧ 2 ≤ (early G B y).card) := by
  have key : ∀ {x y : V}, Proper G c x y → x ≠ y → ∀ R ∈ rows, ∀ π, Fits B c x y R π →
      (mult B x = 2 ∧ 2 ≤ (early G B x).card) ∨ (mult B y = 2 ∧ 2 ≤ (early G B y).card) := by
    intro x y h hxy R hR π f
    obtain ⟨m1, m2, m3⟩ := fits_mult hF h hxy f
    obtain ⟨b1, b2⟩ := bounds hF hU h hxy hR f
    have e1 := early_ge (G := G) (B := B) (x := x) (y := y)
    have e2 := early_ge' (G := G) (B := B) (x := x) (y := y)
    rcases rows_kinds R hR with ⟨k0, k1, k2⟩ | ⟨k0, k1, k2, k3, k4⟩ | ⟨k0, k1, k2, k3, k4⟩
    · right; rw [k0] at m2; exact ⟨by simpa [k1] using m2, by omega⟩
    · have n := m3 k0
      rw [k0] at m1 m2
      by_cases a : G.Adj x y
      · left; rw [ite_eq_left (by simp only [early, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨a, Or.inl n⟩)] at e1
        exact ⟨by simpa [k1] using m1, by omega⟩
      · have := sum_three hF hU h a
        have : 2 ≤ mm G B x y x ∨ 2 ≤ mm G B x y y := by omega
        rcases this with t | t
        · exact Or.inl ⟨by simpa [k1] using m1, by omega⟩
        · exact Or.inr ⟨by simpa [k2] using m2, by omega⟩
    · right; exact ⟨by omega, by omega⟩
  obtain ⟨R, hR, π, f | f⟩ := six_rows hF h hxy rx ry (all_fail hU h)
  · exact key h hxy R hR π f
  · exact (key h.symm hxy.symm R hR π f).symm

/-- **Two ordinary holes in a common basis**: at least three such neighbours each. -/
theorem both_three (hF : Family G B) (hU : GraphUncolourable G B) (h : Proper G c x y) (hxy : x ≠ y) (rx : mult B x = 2) (ry : mult B y = 2)
    (hc : Common B x y) : 3 ≤ (early G B x).card ∧ 3 ≤ (early G B y).card := by
  have ax : G.Adj x y := by obtain ⟨t, ht, a, b⟩ := hc; exact hF.adj ht a b hxy
  have key : ∀ {x y : V}, Proper G c x y → x ≠ y → mult B x = 2 → mult B y = 2 → Common B x y → G.Adj x y → ∀ R ∈ rows, ∀ π, Fits B c x y R π →
      3 ≤ (early G B x).card ∧ 3 ≤ (early G B y).card := by
    intro x y h hxy rx ry hc ax R hR π f
    obtain ⟨m1, m2, m3⟩ := fits_mult hF h hxy f
    obtain ⟨b1, b2⟩ := bounds hF hU h hxy hR f
    have e1 := early_ge (G := G) (B := B) (x := x) (y := y)
    have e2 := early_ge' (G := G) (B := B) (x := x) (y := y)
    rw [ite_eq_left (by simp only [early, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨ax, Or.inr ry.ge⟩)] at e1
    rw [ite_eq_left (by simp only [early, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨ax.symm, Or.inr rx.ge⟩)] at e2
    rcases rows_kinds R hR with ⟨k0, -⟩ | ⟨k0, -⟩ | ⟨k0, k1, k2, k3, k4⟩
    · exact absurd hc (m3 k0)
    · exact absurd hc (m3 k0)
    · omega
  obtain ⟨R, hR, π, f | f⟩ := six_rows hF h hxy rx.le ry.le (all_fail hU h)
  · exact key h hxy rx ry hc ax R hR π f
  · exact (key h.symm hxy.symm ry rx (hc.imp fun t k => ⟨k.1, k.2.2, k.2.1⟩) ax.symm R hR π f).symm

end TwoOmitted
