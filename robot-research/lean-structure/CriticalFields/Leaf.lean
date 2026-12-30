import CriticalFields.Six

/-! # The piece on 25 rays (049c, section 2; experiments/forced-rays/always-1-on-25.txt) -/

open scoped Matrix
open TriangleRules

namespace CriticalFields

/-- The 25 rays in whole numbers, in the order of the file; the pole is number 16. -/
def leaf : Fin 25 → Fin 3 → ℤ :=
  ![![0, 0, 1], ![0, 1, -2], ![0, 1, -1], ![0, 1, 0], ![0, 1, 1], ![0, 1, 2], ![0, 2, -1], ![0, 2, 1],
    ![1, -2, -1], ![1, -2, 1], ![1, -1, -2], ![1, -1, -1], ![1, -1, 0], ![1, -1, 1], ![1, -1, 2],
    ![1, 0, -1], ![1, 0, 0], ![1, 0, 1], ![1, 1, -2], ![1, 1, -1], ![1, 1, 0], ![1, 1, 1], ![1, 1, 2],
    ![1, 2, -1], ![1, 2, 1]]

/-- Neighbours, as bit sets. -/
def leafNb : List ℕ :=
  [1118216, 16843136, 2164752, 229377, 598020, 8454720, 4260896, 344066, 655362, 2129952, 1056832,
   9584644, 8126465, 17859600, 1050752, 19014152, 255, 8947976, 2101376, 4329744, 31745, 299524, 528448,
   133152, 40962]

/-- For every ray but the pole a colouring of the others with pole 0. -/
def leafCerts : List ℕ :=
  [160326, 4492593, 822307, 160326, 822307, 9225223, 9225223, 4492593, 4492339, 4612135, 9224263, 820263,
   156231, 9224263, 23200945, 4604967, 0, 836647, 4230577, 418375, 9207879, 4349991, 418375, 836647, 6439987]

/-- A colouring. -/
def leafColour : ℕ := 105728

/-- The 14 bases, in a good order for the search. -/
def leafTris : List (Fin 25 × Fin 25 × Fin 25) :=
  [(1, 7, 16), (2, 4, 16), (5, 6, 16), (0, 3, 16), (12, 18, 21), (13, 15, 24), (11, 14, 20), (8, 17, 19),
   (11, 17, 23), (10, 13, 20), (9, 15, 21), (12, 19, 22), (0, 12, 20), (3, 15, 17)]

/-- Inner product of whole-number vectors. -/
def idot (p q : Fin 3 → ℤ) : ℤ := p 0 * q 0 + p 1 * q 1 + p 2 * q 2

/-- The graph of all right angles between the 25 rays. -/
def leafG : SimpleGraph (Fin 25) where
  Adj v w := v ≠ w ∧ idot (leaf v) (leaf w) = 0
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [← h.2]; unfold idot; ring⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem leaf_adj : ∀ v w : Fin 25, (v ≠ w ∧ idot (leaf v) (leaf w) = 0) ↔
    (leafNb.getD v 0).testBit w = true := by decide +kernel

theorem leafCerts_ok : ∀ q : Fin 25, q ≠ 16 →
    certOK (fun v => leafNb.getD v 0) q (leafCerts.getD q 0) = true ∧
    (leafCerts.getD q 0).testBit 16 = false := by decide +kernel

/-- A colouring of all: no two joined, all triangles hit. -/
theorem leafColour_ok : (∀ v w : Fin 25, leafColour.testBit v = true → leafColour.testBit w = true →
      (leafNb.getD v 0).testBit w = false) ∧
    ∀ u v : Fin 25, (leafNb.getD u 0).testBit v = true → leafColour.testBit u = false →
      leafColour.testBit v = false →
      (leafNb.getD u 0 &&& leafNb.getD v 0) ||| leafColour = leafColour := by decide +kernel

/-- Search over the bases; `used` are the rays with colour 0. -/
def refuteL : List (Fin 25 × Fin 25 × Fin 25) → ℕ → Bool
  | [], _ => false
  | (a, b, c) :: T, used =>
    (used.testBit a || refuteL T (used ||| leafNb.getD a 0)) &&
    (used.testBit b || refuteL T (used ||| leafNb.getD b 0)) &&
    (used.testBit c || refuteL T (used ||| leafNb.getD c 0))

theorem refuteL_sound (c : Set (Fin 25)) (hc : ∀ v ∈ c, ∀ w ∈ c, (leafNb.getD v 0).testBit w = false) :
    ∀ (T : List (Fin 25 × Fin 25 × Fin 25)) (used : ℕ), (∀ v ∈ c, used.testBit v = false) →
      refuteL T used = true → ∃ t ∈ T, t.1 ∉ c ∧ t.2.1 ∉ c ∧ t.2.2 ∉ c := by
  intro T
  induction T with
  | nil => intro used _ h; simp [refuteL] at h
  | cons t T ih =>
    intro used hz h
    obtain ⟨p, q, r⟩ := t
    simp only [refuteL, Bool.and_eq_true, Bool.or_eq_true] at h
    have key : ∀ v ∈ c, (used.testBit v = true ∨ refuteL T (used ||| leafNb.getD v 0) = true) →
        ∃ t ∈ (p, q, r) :: T, t.1 ∉ c ∧ t.2.1 ∉ c ∧ t.2.2 ∉ c := by
      intro v hv h
      rcases h with h | h
      · rw [hz v hv] at h; simp at h
      · obtain ⟨t, ht, h⟩ := ih _ (fun w hw => by
          rw [Nat.testBit_or, hz w hw, Bool.false_or]; exact hc v hv w hw) h
        exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    by_cases hp : p ∈ c
    · exact key p hp h.1.1
    by_cases hq : q ∈ c
    · exact key q hq h.1.2
    by_cases hr : r ∈ c
    · exact key r hr h.2
    exact ⟨_, List.mem_cons_self, hp, hq, hr⟩

/-- No colouring with pole 0. -/
theorem leaf_refuted : refuteL leafTris (2 ^ 16) = true := by decide +kernel

theorem leafTris_ok : (leafTris.all fun t => (leafNb.getD t.1 0).testBit t.2.1 &&
    ((leafNb.getD t.1 0).testBit t.2.2 && (leafNb.getD t.2.1 0).testBit t.2.2)) = true := by decide +kernel

/-- **The 25 rays are a piece with pole `(1,0,0)`.** -/
theorem leaf_piece : Piece leafG 16 := by
  constructor
  · intro c hc ht
    by_contra h16
    obtain ⟨t, ht', a, b, d⟩ := refuteL_sound c (fun v hv w hw => by
      by_contra h; exact hc v hv w hw ((leaf_adj v w).2 (by simpa using h))) leafTris (2 ^ 16)
      (fun v hv => Nat.testBit_two_pow_of_ne fun e => h16 (by rwa [show v = 16 from Fin.ext e.symm] at hv))
      leaf_refuted
    have := List.all_eq_true.1 leafTris_ok t ht'
    simp only [Bool.and_eq_true] at this
    rcases ht t.1 t.2.1 t.2.2 ((leaf_adj _ _).2 this.1) ((leaf_adj _ _).2 this.2.1)
      ((leaf_adj _ _).2 this.2.2) trivial trivial trivial with m | m | m
    · exact a m
    · exact b m
    · exact d m
  · refine ⟨{v | leafColour.testBit v = true}, fun v hv w hw h => ?_, fun u v w a b e _ _ _ => ?_⟩
    · have := leafColour_ok.1 v w hv hw
      rw [(leaf_adj v w).1 h] at this; cases this
    · simp only [Set.mem_ofPred_eq]
      by_contra hn
      simp only [not_or, Bool.not_eq_true] at hn
      have := congrArg (Nat.testBit · w) (leafColour_ok.2 u v ((leaf_adj _ _).1 a) hn.1 hn.2.1)
      simp only [Nat.testBit_or, Nat.testBit_and, (leaf_adj _ _).1 b, (leaf_adj _ _).1 e, hn.2.2] at this
      simp at this
  · intro q hq
    obtain ⟨h1, h2⟩ := leafCerts_ok q hq
    obtain ⟨a, b, d⟩ := cert_sound (G := leafG) (fun v w h => (leaf_adj v w).1 h) h1
    exact ⟨_, a, b, d, by simpa using h2⟩

/-- 54 right angles. -/
theorem leaf_edges : ((Finset.univ : Finset (Fin 25 × Fin 25)).filter
    fun p => p.1 < p.2 ∧ (leafNb.getD p.1 0).testBit p.2 = true).card = 54 := by decide +kernel

/-- No two of the 25 rays on one line. -/
theorem leaf_cross : ∀ v w : Fin 25, v ≠ w → leaf v ⨯₃ leaf w ≠ 0 := by decide +kernel

/-- Off the pole, the projection to the moving plane is not zero. -/
theorem leaf_moves : ∀ v : Fin 25, v ≠ 16 → leaf v 1 ≠ 0 ∨ leaf v 2 ≠ 0 := by decide +kernel

theorem leaf_pole : leaf 16 = ![1, 0, 0] := by decide +kernel

end CriticalFields
