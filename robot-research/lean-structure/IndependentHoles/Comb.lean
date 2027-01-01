import Mathlib

/-!
# Independent holes for at most three conflicts (062f section 2, 062g section 2)

`G`: the graph of the right angles, `lab`: a labelling.  A conflict is an edge with equal labels.
-/

open Finset
namespace IndependentHoles

variable {V : Type*} {G : SimpleGraph V} {lab : V → Fin 3}

/-- A conflict. -/
def Cf (G : SimpleGraph V) (lab : V → Fin 3) (v w : V) : Prop := G.Adj v w ∧ lab v = lab w

theorem Cf.symm {v w : V} (h : Cf G lab v w) : Cf G lab w v := ⟨h.1.symm, h.2.symm⟩

/-- What is used of rays in dimension three: two rays have at most one common perpendicular, and the three rays of a base do not all
have the same label. -/
structure Nice (G : SimpleGraph V) (lab : V → Fin 3) : Prop where
  uniq : ∀ a b c d, a ≠ b → G.Adj c a → G.Adj c b → G.Adj d a → G.Adj d b → c = d
  tri : ∀ a b c, Cf G lab a b → Cf G lab b c → ¬G.Adj a c

/-- **A bridge**: conflicts `fg`, `xy`, `hj`, with `x` at right angles to `f`, `g` and `y` at right angles to `h`, `j`. -/
structure Bridge (G : SimpleGraph V) (lab : V → Fin 3) (x y f g h j : V) : Prop where
  xy : Cf G lab x y
  fg : Cf G lab f g
  hj : Cf G lab h j
  xf : G.Adj x f
  xg : G.Adj x g
  yh : G.Adj y h
  yj : G.Adj y j

/-- One end of each of three edges, pairwise not at a right angle (they may coincide). -/
def Pick (G : SimpleGraph V) (a b : Fin 3 → V) : Prop :=
  ∃ c : Fin 3 → V, (∀ i, c i = a i ∨ c i = b i) ∧ ∀ i k, ¬G.Adj (c i) (c k)

theorem pick_of {a b : Fin 3 → V} (c0 c1 c2 : V) (h0 : c0 = a 0 ∨ c0 = b 0) (h1 : c1 = a 1 ∨ c1 = b 1) (h2 : c2 = a 2 ∨ c2 = b 2)
    (h01 : ¬G.Adj c0 c1) (h02 : ¬G.Adj c0 c2) (h12 : ¬G.Adj c1 c2) : Pick G a b := by
  refine ⟨![c0, c1, c2], fun i => ?_, fun i k => ?_⟩
  · fin_cases i <;> assumption
  · fin_cases i <;> fin_cases k <;> simp <;> first | assumption | exact fun h => h01 h.symm | exact fun h => h02 h.symm | exact fun h => h12 h.symm

/-- Two conflicts with a common end `x`. -/
theorem star (N : Nice G lab) {x a b u v : V} (ha : Cf G lab x a) (hb : Cf G lab x b) (hu : Cf G lab u v) :
    (∃ w, (w = u ∨ w = v) ∧ ¬G.Adj x w) ∨ (¬G.Adj a b ∧ ¬G.Adj a u ∧ ¬G.Adj b u) := by
  by_cases h1 : G.Adj x u
  swap
  · exact Or.inl ⟨u, Or.inl rfl, h1⟩
  by_cases h2 : G.Adj x v
  swap
  · exact Or.inl ⟨v, Or.inr rfl, h2⟩
  have key : ∀ c, Cf G lab x c → ¬G.Adj c u := fun c hc k => by
    have : c = v := N.uniq x u c v h1.ne hc.1.symm k h2.symm hu.1.symm
    subst this
    exact N.tri x c u hc hu.symm h1
  exact Or.inr ⟨N.tri a x b ha.symm hb, key a ha, key b hb⟩

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2000 in
set_option maxRecDepth 4000 in
/-- The eight choices for three disjoint edges: `p s t`, `q s t`, `r s t`: end `s` of one edge is adjacent to end `t` of another. -/
theorem eight : ∀ p00 p01 p10 p11 q00 q01 q10 q11 r00 r01 r10 r11 : Bool,
    !(p00 && p11) → !(p01 && p10) → !(q00 && q11) → !(q01 && q10) → !(r00 && r11) → !(r01 && r10) →
    !(p00 && p01 && r00 && r10) → !(p00 && p01 && r01 && r11) → !(p10 && p11 && r00 && r10) → !(p10 && p11 && r01 && r11) →
    !(p00 && p10 && q00 && q10) → !(q00 && q01 && r00 && r01) → !(q00 && q01 && r10 && r11) → !(q10 && q11 && r00 && r01) →
    !(q10 && q11 && r10 && r11) → !(p00 && p10 && q01 && q11) → !(p01 && p11 && q00 && q10) → !(p01 && p11 && q01 && q11) →
    ((!p00 && !q00 && !r00) || (!p00 && !q01 && !r01) || (!p01 && !q00 && !r10) || (!p01 && !q01 && !r11) ||
     (!p10 && !q10 && !r00) || (!p10 && !q11 && !r01) || (!p11 && !q10 && !r10) || (!p11 && !q11 && !r11)) ||
    ((p00 && p01 && q10 && q11) || (p10 && p11 && q00 && q01) || (p00 && p10 && r10 && r11) || (p01 && p11 && r00 && r01) ||
     (q00 && q10 && r01 && r11) || (q01 && q11 && r00 && r10)) := by
  decide +kernel

/-- **062f section 2, in the form of 062g**: three conflicts (repetitions allowed) have ends that are pairwise not at a right angle, or they
form a bridge. -/
theorem pick_or_bridge (N : Nice G lab) {a b : Fin 3 → V} (h : ∀ i, Cf G lab (a i) (b i)) :
    Pick G a b ∨ ∃ x y f g h j, Bridge G lab x y f g h j := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have irr : ∀ v, ¬G.Adj v v := fun v => G.irrefl
  by_cases e01 : a 0 = a 1 ∨ a 0 = b 1 ∨ b 0 = a 1 ∨ b 0 = b 1
  · left
    have : ∃ x p q, Cf G lab x p ∧ Cf G lab x q ∧ (x = a 0 ∨ x = b 0) ∧ (p = a 0 ∨ p = b 0) ∧ (x = a 1 ∨ x = b 1) ∧ (q = a 1 ∨ q = b 1) := by
      rcases e01 with e | e | e | e
      · exact ⟨a 0, b 0, b 1, h0, e ▸ h1, Or.inl rfl, Or.inr rfl, Or.inl e, Or.inr rfl⟩
      · exact ⟨a 0, b 0, a 1, h0, e ▸ h1.symm, Or.inl rfl, Or.inr rfl, Or.inr e, Or.inl rfl⟩
      · exact ⟨b 0, a 0, b 1, h0.symm, e ▸ h1, Or.inr rfl, Or.inl rfl, Or.inl e, Or.inr rfl⟩
      · exact ⟨b 0, a 0, a 1, h0.symm, e ▸ h1.symm, Or.inr rfl, Or.inl rfl, Or.inr e, Or.inl rfl⟩
    obtain ⟨x, p, q, k1, k2, x0, p0, x1, q1⟩ := this
    rcases star N k1 k2 h2 with ⟨w, hw, k⟩ | ⟨m1, m2, m3⟩
    · exact pick_of x x w x0 x1 hw (irr x) k k
    · exact pick_of p q (a 2) p0 q1 (Or.inl rfl) m1 m2 m3
  by_cases e02 : a 0 = a 2 ∨ a 0 = b 2 ∨ b 0 = a 2 ∨ b 0 = b 2
  · left
    have : ∃ x p q, Cf G lab x p ∧ Cf G lab x q ∧ (x = a 0 ∨ x = b 0) ∧ (p = a 0 ∨ p = b 0) ∧ (x = a 2 ∨ x = b 2) ∧ (q = a 2 ∨ q = b 2) := by
      rcases e02 with e | e | e | e
      · exact ⟨a 0, b 0, b 2, h0, e ▸ h2, Or.inl rfl, Or.inr rfl, Or.inl e, Or.inr rfl⟩
      · exact ⟨a 0, b 0, a 2, h0, e ▸ h2.symm, Or.inl rfl, Or.inr rfl, Or.inr e, Or.inl rfl⟩
      · exact ⟨b 0, a 0, b 2, h0.symm, e ▸ h2, Or.inr rfl, Or.inl rfl, Or.inl e, Or.inr rfl⟩
      · exact ⟨b 0, a 0, a 2, h0.symm, e ▸ h2.symm, Or.inr rfl, Or.inl rfl, Or.inr e, Or.inl rfl⟩
    obtain ⟨x, p, q, k1, k2, x0, p0, x1, q1⟩ := this
    rcases star N k1 k2 h1 with ⟨w, hw, k⟩ | ⟨m1, m2, m3⟩
    · exact pick_of x w x x0 hw x1 k (irr x) fun t => k t.symm
    · exact pick_of p (a 1) q p0 (Or.inl rfl) q1 m2 m1 fun t => m3 t.symm
  by_cases e12 : a 1 = a 2 ∨ a 1 = b 2 ∨ b 1 = a 2 ∨ b 1 = b 2
  · left
    have : ∃ x p q, Cf G lab x p ∧ Cf G lab x q ∧ (x = a 1 ∨ x = b 1) ∧ (p = a 1 ∨ p = b 1) ∧ (x = a 2 ∨ x = b 2) ∧ (q = a 2 ∨ q = b 2) := by
      rcases e12 with e | e | e | e
      · exact ⟨a 1, b 1, b 2, h1, e ▸ h2, Or.inl rfl, Or.inr rfl, Or.inl e, Or.inr rfl⟩
      · exact ⟨a 1, b 1, a 2, h1, e ▸ h2.symm, Or.inl rfl, Or.inr rfl, Or.inr e, Or.inl rfl⟩
      · exact ⟨b 1, a 1, b 2, h1.symm, e ▸ h2, Or.inr rfl, Or.inl rfl, Or.inl e, Or.inr rfl⟩
      · exact ⟨b 1, a 1, a 2, h1.symm, e ▸ h2.symm, Or.inr rfl, Or.inl rfl, Or.inr e, Or.inl rfl⟩
    obtain ⟨x, p, q, k1, k2, x0, p0, x1, q1⟩ := this
    rcases star N k1 k2 h0 with ⟨w, hw, k⟩ | ⟨m1, m2, m3⟩
    · exact pick_of w x x hw x0 x1 (fun t => k t.symm) (fun t => k t.symm) (irr x)
    · exact pick_of (a 0) p q (Or.inl rfl) p0 q1 (fun t => m2 t.symm) (fun t => m3 t.symm) m1
  push Not at e01 e02 e12
  obtain ⟨n1, n2, n3, n4⟩ := e01
  obtain ⟨n5, n6, n7, n8⟩ := e02
  obtain ⟨n9, n10, n11, n12⟩ := e12
  -- no square on two conflicts
  have sq : ∀ s s' t t', Cf G lab s s' → Cf G lab t t' → s ≠ t' → s' ≠ t → G.Adj s t → G.Adj s' t' → False := fun s s' t t' k1 k2 ne ne' k3 k4 =>
    ne' (N.uniq s t' s' t ne k1.1.symm k4 k3.symm k2.1)
  -- two rays are not both at right angles to the two ends of a conflict
  have fu : ∀ s t c d, Cf G lab s t → c ≠ d → G.Adj c s → G.Adj c t → G.Adj d s → G.Adj d t → False := fun s t c d k ne k1 k2 k3 k4 =>
    ne (N.uniq s t c d k.1.ne k1 k2 k3 k4)
  classical
  have E := eight (decide (G.Adj (a 0) (a 1))) (decide (G.Adj (a 0) (b 1))) (decide (G.Adj (b 0) (a 1))) (decide (G.Adj (b 0) (b 1)))
    (decide (G.Adj (a 0) (a 2))) (decide (G.Adj (a 0) (b 2))) (decide (G.Adj (b 0) (a 2))) (decide (G.Adj (b 0) (b 2)))
    (decide (G.Adj (a 1) (a 2))) (decide (G.Adj (a 1) (b 2))) (decide (G.Adj (b 1) (a 2))) (decide (G.Adj (b 1) (b 2)))
  have E := E ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at E
    rcases E with E | E
    · left
      rcases E with ((((((E | E) | E) | E) | E) | E) | E) | E <;> obtain ⟨⟨k1, k2⟩, k3⟩ := E
      · exact pick_of _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) k1 k2 k3
      · exact pick_of _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) k1 k2 k3
      · exact pick_of _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) k1 k2 k3
      · exact pick_of _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) k1 k2 k3
      · exact pick_of _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) k1 k2 k3
      · exact pick_of _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) k1 k2 k3
      · exact pick_of _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) k1 k2 k3
      · exact pick_of _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) k1 k2 k3
    · right
      rcases E with ((((E | E) | E) | E) | E) | E <;> obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := E
      · exact ⟨a 0, b 0, a 1, b 1, a 2, b 2, h0, h1, h2, k1, k2, k3, k4⟩
      · exact ⟨b 0, a 0, a 1, b 1, a 2, b 2, h0.symm, h1, h2, k1, k2, k3, k4⟩
      · exact ⟨a 1, b 1, a 0, b 0, a 2, b 2, h1, h0, h2, k1.symm, k2.symm, k3, k4⟩
      · exact ⟨b 1, a 1, a 0, b 0, a 2, b 2, h1.symm, h0, h2, k1.symm, k2.symm, k3, k4⟩
      · exact ⟨a 2, b 2, a 0, b 0, a 1, b 1, h2, h0, h1, k1.symm, k2.symm, k3.symm, k4.symm⟩
      · exact ⟨b 2, a 2, a 0, b 0, a 1, b 1, h2.symm, h0, h1, k1.symm, k2.symm, k3.symm, k4.symm⟩
  all_goals
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_contra k
    push Not at k
  · exact sq _ _ _ _ h0 h1 n2 n3 k.1 k.2
  · exact sq _ _ _ _ h0 h1.symm n1 n4 k.1 k.2
  · exact sq _ _ _ _ h0 h2 n6 n7 k.1 k.2
  · exact sq _ _ _ _ h0 h2.symm n5 n8 k.1 k.2
  · exact sq _ _ _ _ h1 h2 n10 n11 k.1 k.2
  · exact sq _ _ _ _ h1 h2.symm n9 n12 k.1 k.2
  · exact fu _ _ (a 0) (a 2) h1 n5 k.1.1.1 k.1.1.2 k.1.2.symm k.2.symm
  · exact fu _ _ (a 0) (b 2) h1 n6 k.1.1.1 k.1.1.2 k.1.2.symm k.2.symm
  · exact fu _ _ (b 0) (a 2) h1 n7 k.1.1.1 k.1.1.2 k.1.2.symm k.2.symm
  · exact fu _ _ (b 0) (b 2) h1 n8 k.1.1.1 k.1.1.2 k.1.2.symm k.2.symm
  · exact fu _ _ (a 1) (a 2) h0 n9 k.1.1.1.symm k.1.1.2.symm k.1.2.symm k.2.symm
  · exact fu _ _ (a 0) (a 1) h2 n1 k.1.1.1 k.1.1.2 k.1.2 k.2
  · exact fu _ _ (a 0) (b 1) h2 n2 k.1.1.1 k.1.1.2 k.1.2 k.2
  · exact fu _ _ (b 0) (a 1) h2 n3 k.1.1.1 k.1.1.2 k.1.2 k.2
  · exact fu _ _ (b 0) (b 1) h2 n4 k.1.1.1 k.1.1.2 k.1.2 k.2
  · exact fu _ _ (a 1) (b 2) h0 n10 k.1.1.1.symm k.1.1.2.symm k.1.2.symm k.2.symm
  · exact fu _ _ (b 1) (a 2) h0 n11 k.1.1.1.symm k.1.1.2.symm k.1.2.symm k.2.symm
  · exact fu _ _ (b 1) (b 2) h0 n12 k.1.1.1.symm k.1.1.2.symm k.1.2.symm k.2.symm

end IndependentHoles
