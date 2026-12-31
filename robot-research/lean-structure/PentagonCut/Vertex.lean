import PentagonCut.Cut

/-!
# A vertex in all but nine bases (055, section 2)
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace PentagonCut

variable {V : Type} [Fintype V] {x : V → E} {c : Fin 5 → V} {A B : Set V}

/-- What the rows at `c i` look like if `c i` misses only nine bases (the side `A` has the singleton row). -/
structure SplitAt (x : V → E) (c : Fin 5 → V) (A B : Set V) (i : Fin 5) : Prop where
  single : Single x c (side x c A) i
  no_right : ¬Pair x c (side x c A) i
  no_left : ¬Pair x c (side x c A) (i + 3)
  other_right : Pair x c (side x c B) i
  other_left : Pair x c (side x c B) (i + 3)
  /-- the opposite edge is in no base -/
  edge : ¬EdgeIn c (bases x) (i + 2)
  /-- both opposite vertices lie in bases of the other side -/
  covered_right : 1 ≤ mult (side x c B) (c (i + 2))
  covered_left : 1 ≤ mult (side x c B) (c (i + 3))

theorem edge_side (hx : IsRays x) (hc : IsPentagon x c) (h : IsCut x c A B) {i : Fin 5} (he : EdgeIn c (bases x) i) :
    EdgeIn c (side x c A) i ∨ EdgeIn c (side x c B) i := by
  obtain ⟨t, ht, h1, h2⟩ := he
  rcases h.side_or hx hc (mem_bases.1 ht) with h' | h'
  · exact Or.inl ⟨t, h'.1, h1, h2⟩
  · exact Or.inr ⟨t, h'.1, h1, h2⟩

/-- The argument of 055, section 2, in numbers: `A` has at most one row at `i`. -/
theorem SideRules.split {t : Fin 5 → ℝ} {a b : ℕ} {r s : Fin 5 → ℕ} {e f S P S' P' : Fin 5 → Prop} (hA : SideRules t a r e S P)
    (hB : SideRules t b s f S' P') (dS : ∀ i, S i → S' i → False) (dP : ∀ i, P i → P' i → False) (pos : ∀ i, t i + t (i + 3) < 1) (i : Fin 5)
    (ha : r i < a) (hb : s i < b) (h9 : a - r i + (b - s i) = 9)
    (hone : ¬S i ∧ ¬P (i + 3) ∨ ¬S i ∧ ¬P i ∨ ¬P i ∧ ¬P (i + 3)) :
    S i ∧ ¬P i ∧ ¬P (i + 3) ∧ P' i ∧ P' (i + 3) ∧ ¬e (i + 2) ∧ ¬f (i + 2) ∧ 1 ≤ s (i + 2) ∧ 1 ≤ s (i + 3) := by
  have rA := hA.some_row i (by omega)
  have big := cap_add (i := a - r i) (j := b - s i) (by omega) (by omega) (by omega)
  have mA : ∀ q, cap (a - r i - q) ≤ cap (a - r i) := fun q => cap_mono (by omega)
  have mB : ∀ q, cap (b - s i - q) ≤ cap (b - s i) := fun q => cap_mono (by omega)
  have cA : a - r (i + 3) - r i = a - r i - r (i + 3) := by omega
  have cB : b - s (i + 3) - s i = b - s i - s (i + 3) := by omega
  rcases hone with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp : P i := by tauto
    linarith [hA.only_right i h1 h2, hB.no_pair i (dP i hp), mB (s (i + 2))]
  · have hp : P (i + 3) := by tauto
    have := hB.no_pair (i + 3) (dP _ hp)
    rw [i32, cB] at this
    linarith [hA.only_left i h1 h2, mB (s (i + 3))]
  have hs : S i := by tauto
  have ns : ¬S' i := dS i hs
  have pr : P' i := by
    by_contra hp
    have := hA.no_pair (i + 3) h2
    rw [i32, cA] at this
    linarith [hB.only_left i ns hp, mA (r (i + 3))]
  have pl : P' (i + 3) := by
    by_contra hp
    linarith [hB.only_right i ns hp, hA.no_pair i h1, mA (r (i + 2))]
  refine ⟨hs, h1, h2, pr, pl, fun he => ?_, fun he => ?_, Nat.one_le_iff_ne_zero.2 fun h0 => ns (hB.drop_right i pr h0),
    Nat.one_le_iff_ne_zero.2 fun h0 => ns (by have := hB.drop_left (i + 3) pl h0; rwa [i32] at this)⟩
  · linarith [hA.only_single' i h1 h2 he, hB.no_single i ns]
  · have b1 := hA.only_single i h1 h2
    have b2 := hB.no_single' i ns he
    have k2' : 2 ≤ b - s i := by
      by_contra hcon
      have : cap (b - s i - 1) = 0 := by rw [show b - s i - 1 = 0 by omega]; rfl
      linarith [pos i]
    linarith [cap_add (i := a - r i + 1) (j := b - s i - 1) (by omega) (by omega) (by omega)]

theorem three_rows {a b d a' b' d' : Prop} (h1 : a → a' → False) (h2 : b → b' → False) (h3 : d → d' → False) :
    (¬a ∧ ¬d ∨ ¬a ∧ ¬b ∨ ¬b ∧ ¬d) ∨ (¬a' ∧ ¬d' ∨ ¬a' ∧ ¬b' ∨ ¬b' ∧ ¬d') := by tauto

/-- **055, section 2.**  A vertex `c i` of the pentagon that is in all but nine of the bases: a cut puts the singleton row on one side and both
pair rows on the other. -/
theorem split_at (h6 : SixBases) (hK : RayCritical x) (hc : IsPentagon x c) (h : IsCut x c A B) (i : Fin 5)
    (hi : mult (bases x) (c i) + 9 = (bases x).card) : SplitAt x c A B i ∨ SplitAt x c B A i := by
  have hx := hK.rays
  have hA := sideRules h6 hx hc (F := side x c A) side_base
  have hB := sideRules h6 hx hc (F := side x c B) side_base
  have k1 := h.avoids hK hc i
  have k2 := h.symm.avoids hK hc i
  have e1 := h.count_bases hx hc
  have e2 := h.count_mult hx hc (c i)
  have dS : ∀ i, Single x c (side x c A) i → Single x c (side x c B) i → False := fun i => disjoint_rows hK h hc
  have dP : ∀ i, Pair x c (side x c A) i → Pair x c (side x c B) i → False := fun i => disjoint_rows hK h hc
  have hsA := hA.split hB dS dP (lap_sum_lt hx hc) i k1 k2 (by omega)
  have hsB := hB.split hA (fun i h1 h2 => dS i h2 h1) (fun i h1 h2 => dP i h2 h1) (lap_sum_lt hx hc) i k2 k1 (by omega)
  have hor := three_rows (dS i) (dP i) (dP (i + 3))
  rcases hor with h' | h'
  · obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := hsA h'
    exact Or.inl ⟨u1, u2, u3, u4, u5, fun he => (edge_side hx hc h he).elim u6 u7, u8, u9⟩
  · obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := hsB h'
    exact Or.inr ⟨u1, u2, u3, u4, u5, fun he => (edge_side hx hc h he).elim u7 u6, u8, u9⟩

/-- **Theorem (055, first further result).**  Any number of bases: if a vertex of a pentagon is in all but nine bases and the opposite edge of
the pentagon is in a base, then deleting the pentagon leaves a connected graph. -/
theorem all_but_nine (h6 : SixBases) (hK : RayCritical x) (hc : IsPentagon x c) (i : Fin 5)
    (hi : mult (bases x) (c i) + 9 = (bases x).card) (he : EdgeIn c (bases x) (i + 2)) : (rest x c).Connected := by
  by_contra hcon
  obtain ⟨A, B, h⟩ := exists_cut hK hc hcon
  rcases split_at h6 hK hc h i hi with h | h
  · exact h.edge he
  · exact h.edge he

end PentagonCut
