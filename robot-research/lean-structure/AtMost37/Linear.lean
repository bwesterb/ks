import AtMost37.Statement

/-!
# The linear inequalities of the local count

Written by `num/gen_linear.py`.  `C m q`, `W m q`, `L m q`: the number of centres, wings and rays in loose bases with
`m` extra neighbours, `q` of them centres.  `CC`, `WW`, `WL`, `LL`: the numbers of extra pairs of each kind; `X`: the
number of extra pairs of a low wing (`k ≤ 3`) and a ray in a loose base.
-/

namespace AtMost37

/-- The necessary conditions for 38 or more extra pairs (all linear). -/
structure Counts (C W L : ℕ → ℕ → ℤ) (CC WW WL LL X : ℤ) : Prop where
  pC : ∀ m q, 0 ≤ C m q
  pW : ∀ m q, 0 ≤ W m q
  pL : ∀ m q, 0 ≤ L m q
  nC : C 0 0 + C 1 0 + C 1 1 + C 2 0 + C 2 1 + C 2 2 + C 3 0 + C 3 1 + C 3 2 + C 3 3 + C 4 0 + C 4 1 + C 4 2
    + C 5 0 + C 5 1 + C 6 0 = 4
  nW : W 0 0 + W 1 0 + W 1 1 + W 2 0 + W 2 1 + W 2 2 + W 3 0 + W 3 1 + W 3 2 + W 4 0 + W 4 1 + W 5 0 = 16
  nL : L 0 0 + L 1 0 + L 1 1 + L 2 0 + L 2 1 + L 2 2 + L 3 0 + L 3 1 + L 3 2 + L 3 3 + L 4 0 + L 4 1 + L 4 2
    + L 5 0 + L 5 1 + L 6 0 = 9
  hCC : C 1 1 + C 2 1 + 2 * C 2 2 + C 3 1 + 2 * C 3 2 + 3 * C 3 3 + C 4 1 + 2 * C 4 2 + C 5 1 = 2 * CC
  hCP : C 1 0 + 2 * C 2 0 + C 2 1 + 3 * C 3 0 + 2 * C 3 1 + C 3 2 + 4 * C 4 0 + 3 * C 4 1 + 2 * C 4 2 + 5 *
    C 5 0 + 4 * C 5 1 + 6 * C 6 0 = W 1 1 + W 2 1 + 2 * W 2 2 + W 3 1 + 2 * W 3 2 + W 4 1 + L 1 1 + L 2 1 +
    2 * L 2 2 + L 3 1 + 2 * L 3 2 + 3 * L 3 3 + L 4 1 + 2 * L 4 2 + L 5 1
  hW : W 1 0 + 2 * W 2 0 + W 2 1 + 3 * W 3 0 + 2 * W 3 1 + W 3 2 + 4 * W 4 0 + 3 * W 4 1 + 5 * W 5 0 = 2 *
    WW + WL
  hL : L 1 0 + 2 * L 2 0 + L 2 1 + 3 * L 3 0 + 2 * L 3 1 + L 3 2 + 4 * L 4 0 + 3 * L 4 1 + 2 * L 4 2 + 5 * L
    5 0 + 4 * L 5 1 + 6 * L 6 0 = 2 * LL + WL
  hE : 38 ≤ CC + (W 1 1 + W 2 1 + 2 * W 2 2 + W 3 1 + 2 * W 3 2 + W 4 1 + L 1 1 + L 2 1 + 2 * L 2 2 + L 3 1
    + 2 * L 3 2 + 3 * L 3 3 + L 4 1 + 2 * L 4 2 + L 5 1) + WW + WL + LL
  hU : C 1 1 + C 2 1 + 4 * C 2 2 + C 3 1 + 4 * C 3 2 + 9 * C 3 3 + C 4 1 + 4 * C 4 2 + C 5 1 + 2 * W 1 1 + 2
    * W 2 1 + 6 * W 2 2 + 2 * W 3 1 + 6 * W 3 2 + 2 * W 4 1 + 2 * L 2 2 + 2 * L 3 2 + 6 * L 3 3 + 2 * L 4 2
    ≤ 12
  hLL : LL ≤ 3
  hWL : WL + 2 * (L 1 1 + L 2 1 + 2 * L 2 2 + L 3 1 + 2 * L 3 2 + 3 * L 3 3 + L 4 1 + 2 * L 4 2 + L 5 1) ≤
    24
  hWW : WW + 3 * CC + (W 1 1 + W 2 1 + 2 * W 2 2 + W 3 1 + 2 * W 3 2 + W 4 1) ≤ 18
  hlow : WW + X ≤ W 1 0 + 2 * W 2 0
  hneed : 2 * L 4 0 + L 4 1 + 3 * L 5 0 + 2 * L 5 1 + 4 * L 6 0 ≤ X
  pp4 : W 2 1 + 3 * W 3 0 + 2 * W 3 1 + W 3 2 + 4 * W 4 0 + 3 * W 4 1 + 5 * W 5 0 + 2 * L 3 1 + L 3 2 + 4 *
    L 4 0 + 3 * L 4 1 + 2 * L 4 2 + 5 * L 5 0 + 4 * L 5 1 + 6 * L 6 0 ≤ W 1 0 + 2 * W 2 0 + L 1 0 + 2 * L 2
    0 + L 2 1 + 3 * L 3 0
  pp5 : 2 * W 3 1 + W 3 2 + 4 * W 4 0 + 3 * W 4 1 + 5 * W 5 0 + L 3 2 + 3 * L 4 1 + 2 * L 4 2 + 5 * L 5 0 +
    4 * L 5 1 + 6 * L 6 0 ≤ W 1 0 + L 1 0 + 2 * L 2 0
  pp6 : W 3 2 + 3 * W 4 1 + 5 * W 5 0 + 2 * L 4 2 + 4 * L 5 1 + 6 * L 6 0 ≤ L 1 0
  pc1 : W 1 1 + W 2 1 + 2 * W 2 2 + W 3 1 + 2 * W 3 2 + W 4 1 + L 1 1 + L 2 1 + 2 * L 2 2 + L 3 1 + 2 * L 3
    2 + 3 * L 3 3 + L 4 1 + 2 * L 4 2 + L 5 1 ≤ C 1 0 + 2 * C 2 0 + C 2 1 + 3 * C 3 0 + 2 * C 3 1 + C 3 2 +
    4 * C 4 0 + 3 * C 4 1 + 2 * C 4 2 + 5 * C 5 0 + 4 * C 5 1 + 6 * C 6 0
  pc2 : W 1 1 + W 2 1 + 2 * W 2 2 + W 3 1 + 2 * W 3 2 + W 4 1 + L 1 1 + L 2 1 + 2 * L 2 2 + L 3 1 + 2 * L 3
    2 + 3 * L 3 3 + L 4 1 + 2 * L 4 2 + L 5 1 ≤ C 1 0 + 2 * C 2 0 + C 2 1 + 3 * C 3 0 + 2 * C 3 1 + C 3 2 +
    4 * C 4 0 + 3 * C 4 1 + 5 * C 5 0
  pc3 : W 1 1 + W 2 1 + 2 * W 2 2 + W 3 1 + 2 * W 3 2 + W 4 1 + L 2 1 + 2 * L 2 2 + L 3 1 + 2 * L 3 2 + 3 *
    L 3 3 + L 4 1 + 2 * L 4 2 + L 5 1 ≤ C 1 0 + 2 * C 2 0 + C 2 1 + 3 * C 3 0 + 2 * C 3 1 + 4 * C 4 0
  pc4 : W 2 1 + 2 * W 2 2 + W 3 1 + 2 * W 3 2 + W 4 1 + 2 * L 2 2 + L 3 1 + 2 * L 3 2 + 3 * L 3 3 + L 4 1 +
    2 * L 4 2 + L 5 1 ≤ C 1 0 + 2 * C 2 0 + C 2 1 + 3 * C 3 0
  pc5 : 2 * W 2 2 + W 3 1 + 2 * W 3 2 + W 4 1 + 2 * L 3 2 + 3 * L 3 3 + L 4 1 + 2 * L 4 2 + L 5 1 ≤ C 1 0 +
    2 * C 2 0
  pc6 : 2 * W 3 2 + W 4 1 + 3 * L 3 3 + 2 * L 4 2 + L 5 1 ≤ C 1 0
  cc4 : 2 * C 2 2 + C 3 1 + 2 * C 3 2 + 3 * C 3 3 + C 4 1 + 2 * C 4 2 + C 5 1 ≤ C 1 1 + C 2 1
  cc5 : 2 * C 3 2 + 3 * C 3 3 + C 4 1 + 2 * C 4 2 + C 5 1 ≤ C 1 1
  cc6 : 3 * C 3 3 + 2 * C 4 2 + C 5 1 ≤ 0

variable {C W L : ℕ → ℕ → ℤ} {CC WW WL LL X : ℤ}

theorem three {u : ℤ} (h1 : 1 ≤ u) (h2 : u < 4) : u = 1 ∨ u = 2 ∨ u = 3 := by omega
theorem four {u : ℤ} (h1 : 0 < u) (h2 : u < 5) : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
theorem two {u : ℤ} (h1 : 2 < u) (h2 : u < 5) : u = 3 ∨ u = 4 := by omega
theorem zero {u : ℤ} (h1 : u < 1) (h2 : 0 ≤ u) : u = 0 := by omega
theorem only {u n : ℤ} (h1 : n - 1 < u) (h2 : u < n + 1) : u = n := by omega

set_option maxHeartbeats 2000000 in
/-- **A centre at a right angle to two others**: impossible. -/
theorem with_two (h : Counts C W L CC WW WL LL X) (h1 : 1 ≤ C 2 2) (h2 : W 2 2 = 0)
    (h3 : 2 ≤ X + 2 * (W 0 0 + W 1 0 + W 1 1)) : False := by
  obtain ⟨pC, pW, pL, nC, nW, nL, hCC, hCP, hW, hL, hE, hU, hLL, hWL, hWW, hlow, hneed, pp4, pp5, pp6, pc1,
    pc2, pc3, pc4, pc5, pc6, cc4, cc5, cc6⟩ := h
  have c00 := pC 0 0
  have c10 := pC 1 0
  have c11 := pC 1 1
  have c20 := pC 2 0
  have c21 := pC 2 1
  have c22 := pC 2 2
  have c30 := pC 3 0
  have c31 := pC 3 1
  have c32 := pC 3 2
  have c33 := pC 3 3
  have c40 := pC 4 0
  have c41 := pC 4 1
  have c42 := pC 4 2
  have c50 := pC 5 0
  have c51 := pC 5 1
  have c60 := pC 6 0
  have w00 := pW 0 0
  have w10 := pW 1 0
  have w11 := pW 1 1
  have w20 := pW 2 0
  have w21 := pW 2 1
  have w22 := pW 2 2
  have w30 := pW 3 0
  have w31 := pW 3 1
  have w32 := pW 3 2
  have w40 := pW 4 0
  have w41 := pW 4 1
  have w50 := pW 5 0
  have l00 := pL 0 0
  have l10 := pL 1 0
  have l11 := pL 1 1
  have l20 := pL 2 0
  have l21 := pL 2 1
  have l22 := pL 2 2
  have l30 := pL 3 0
  have l31 := pL 3 1
  have l32 := pL 3 2
  have l33 := pL 3 3
  have l40 := pL 4 0
  have l41 := pL 4 1
  have l42 := pL 4 2
  have l50 := pL 5 0
  have l51 := pL 5 1
  have l60 := pL 6 0
  have a1 : C 2 2 < 4 := by linarith
  have a2 : 0 < CC := by linarith
  have a3 : CC < 5 := by linarith
  rcases three h1 a1 with b | b | b <;> rcases four a2 a3 with d | d | d | d <;> linarith

set_option maxHeartbeats 2000000 in
/-- **No centre at a right angle to two others**: only two rows remain. -/
theorem without_two (h : Counts C W L CC WW WL LL X) (h1 : C 2 2 = 0) :
    (C 2 1 = 4 ∧ W 2 0 = 4 ∧ L 3 0 = 8 ∧ LL = 2 ∧ CC = 2 ∧ CC + (W 2 1) + (L 3 1) + WW + WL + LL = 38) ∧
    ((W 2 1 = 3 ∧ W 3 0 = 9 ∧ L 3 1 = 1 ∧ WW = 8 ∧ WL = 22) ∨
      (W 2 1 = 4 ∧ W 3 0 = 8 ∧ L 4 0 = 1 ∧ WW = 6 ∧ WL = 24)) := by
  obtain ⟨pC, pW, pL, nC, nW, nL, hCC, hCP, hW, hL, hE, hU, hLL, hWL, hWW, hlow, hneed, pp4, pp5, pp6, pc1,
    pc2, pc3, pc4, pc5, pc6, cc4, cc5, cc6⟩ := h
  have c00 := pC 0 0
  have c10 := pC 1 0
  have c11 := pC 1 1
  have c20 := pC 2 0
  have c21 := pC 2 1
  have c22 := pC 2 2
  have c30 := pC 3 0
  have c31 := pC 3 1
  have c32 := pC 3 2
  have c33 := pC 3 3
  have c40 := pC 4 0
  have c41 := pC 4 1
  have c42 := pC 4 2
  have c50 := pC 5 0
  have c51 := pC 5 1
  have c60 := pC 6 0
  have w00 := pW 0 0
  have w10 := pW 1 0
  have w11 := pW 1 1
  have w20 := pW 2 0
  have w21 := pW 2 1
  have w22 := pW 2 2
  have w30 := pW 3 0
  have w31 := pW 3 1
  have w32 := pW 3 2
  have w40 := pW 4 0
  have w41 := pW 4 1
  have w50 := pW 5 0
  have l00 := pL 0 0
  have l10 := pL 1 0
  have l11 := pL 1 1
  have l20 := pL 2 0
  have l21 := pL 2 1
  have l22 := pL 2 2
  have l30 := pL 3 0
  have l31 := pL 3 1
  have l32 := pL 3 2
  have l33 := pL 3 3
  have l40 := pL 4 0
  have l41 := pL 4 1
  have l42 := pL 4 2
  have l50 := pL 5 0
  have l51 := pL 5 1
  have l60 := pL 6 0
  have a1 : 1 < CC := by linarith
  have a2 : CC < 3 := by linarith
  have d0 : CC = 2 := only a1 a2
  have d1 : C 2 1 = 4 := only (by linarith) (by linarith)
  have d2 : W 2 0 = 4 := only (by linarith) (by linarith)
  have d3 : L 3 0 = 8 := only (by linarith) (by linarith)
  have d4 : LL = 2 := only (by linarith) (by linarith)
  have d5 : W 2 1 = 3 ∨ W 2 1 = 4 := two (by linarith) (by linarith)
  have e0 : W 2 2 = 0 := zero (by linarith) w22
  have e1 : W 1 1 = 0 := zero (by linarith) w11
  have e2 : W 3 1 = 0 := zero (by linarith) w31
  have e3 : W 0 0 = 0 := zero (by linarith) w00
  have e4 : W 1 0 = 0 := zero (by linarith) w10
  have e5 : W 4 0 = 0 := zero (by linarith) w40
  have e6 : L 2 1 = 0 := zero (by linarith) l21
  have e7 : L 2 2 = 0 := zero (by linarith) l22
  have e8 : L 3 2 = 0 := zero (by linarith) l32
  have e9 : L 4 1 = 0 := zero (by linarith) l41
  have e10 : L 1 1 = 0 := zero (by linarith) l11
  have e11 : L 0 0 = 0 := zero (by linarith) l00
  have e12 : L 1 0 = 0 := zero (by linarith) l10
  have e13 : L 2 0 = 0 := zero (by linarith) l20
  have e14 : L 5 0 = 0 := zero (by linarith) l50
  have f1 : CC + (W 2 1) + (L 3 1) + WW + WL + LL = 38 := by linarith
  refine ⟨⟨d1, d2, d3, d4, d0, f1⟩, ?_⟩
  rcases d5 with d5 | d5
  · have g : L 3 1 = 1 := only (by linarith) (by linarith)
    exact Or.inl ⟨d5, by linarith, g, by linarith, by linarith⟩
  · have g : L 4 0 = 1 := only (by linarith) (by linarith)
    exact Or.inr ⟨d5, by linarith, g, by linarith, by linarith⟩

end AtMost37
