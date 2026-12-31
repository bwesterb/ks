import SmallCuts.TwoRays
import TwoTerminals.Four
import ThreeSquares.Space

/-! # The angle between the two rays (054b, section 3) -/

open Classical
open scoped InnerProductSpace
open TriangleRules BowTies OneCut TwoTerminals ThreeSquares

namespace SmallCuts

variable {V : Type} {x : V → E} {S : Set V} {p q : V}

/-- Two bases that keep `p` and `q` from being 1 together: `|cos| ≤ 1/3` (027f, two bases). -/
theorem third_of (hx : IsRays x) {n : ℕ} {L : List (Finset (Fin n))} {f : Fin n → V} (hf : Picture x S L f) (i j : Fin n) (t₁ t₂ : Finset (Fin n))
    (h1 : t₁.card = 3) (h2 : t₂.card = 3) (h1' : ∀ a ∈ t₁, ∀ b ∈ t₁, a ≠ b → joined L a b) (h2' : ∀ a ∈ t₂, ∀ b ∈ t₂, a ≠ b → joined L a b)
    (no : ∀ a ∈ t₁, ∀ b ∈ t₂, joined L i a ∨ joined L j a ∨ joined L i b ∨ joined L j b ∨ joined L a b) : absCos (x (f i)) (x (f j)) ≤ 1 / 3 := by
  by_contra h
  push Not at h
  have base : ∀ t : Finset (Fin n), t.card = 3 → (∀ a ∈ t, ∀ b ∈ t, a ≠ b → joined L a b) → Exchange.IsBase x (t.map ⟨f, hf.1⟩) := by
    intro t ht h
    refine ⟨?_, by rw [Finset.card_map, ht]⟩
    intro a ha b hb ab
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    exact (adj_iff hx).2 ((hf.2.2 _ _).2 (h a ha b hb fun e => ab (by rw [e])))
  obtain ⟨c, hc, ci, cj, hF⟩ := two_bases (x := x) (F := {t₁.map ⟨f, hf.1⟩, t₂.map ⟨f, hf.1⟩}) ⟨hx.ne_zero, hx.not_parallel⟩ (by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact base _ h1 h1'
    · rw [Finset.mem_singleton.1 ht]; exact base _ h2 h2') Finset.card_le_two h
  obtain ⟨u, hu, uc⟩ := hF _ (Finset.mem_insert_self _ _)
  obtain ⟨w, hw, wc⟩ := hF _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hw
  have bad : ∀ {a b}, joined L a b → f a ∈ c → f b ∈ c → False := fun h k1 k2 => hc _ k1 _ k2 (hf.1.ne h.1) ((hf.2.2 _ _).2 h)
  rcases no a ha b hb with k | k | k | k | k
  exacts [bad k ci uc, bad k cj uc, bad k ci wc, bad k cj wc, bad k uc wc]

/-- **The eight-ray side**: `|cos| ≤ 1/3`. -/
theorem IsClifton.angle (hx : IsRays x) (h : IsClifton x S p q) : absCos (x p) (x q) ≤ 1 / 3 := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  exact third_of hx hf 0 1 {2, 5, 7} {3, 4, 6} (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The ten-ray side**: `|cos| ≥ √8/3`. -/
theorem IsImplies.angle (hx : IsRays x) (h : IsImplies x S p q) : √8 / 3 ≤ absCos (x p) (x q) := by
  obtain ⟨f, hf, rfl, rfl⟩ := h
  have h1 := third_of hx hf 1 9 {2, 5, 7} {3, 4, 6} (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have o : ∀ i j, joined implies i j → ⟪x (f i), x (f j)⟫_ℝ = 0 := fun i j h => (hf.2.2 i j).2 h
  have ps := ThreeSquares.baseSum (x (f 0)) (x (f 8)) (x (f 9)) (x (f 1)) ⟨hx.ne_zero _, hx.ne_zero _, hx.ne_zero _, o 0 8 (by decide +kernel), o 0 9 (by decide +kernel),
    o 8 9 (by decide +kernel)⟩ (hx.ne_zero _)
  have h0 : cosSq (x (f 1)) (x (f 8)) = 0 := by unfold cosSq; rw [o 1 8 (by decide +kernel)]; simp
  have h9 : cosSq (x (f 1)) (x (f 9)) ≤ 1 / 9 := by
    have := (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1 / 3)).1 h1
    linarith
  rw [absCos, show √8 / 3 = √(8 / 9) by rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by linarith)

/-- **The last column of the table of 054b.** -/
theorem Table2.angle {A B : Set V} [Fintype V] (hx : IsRays x) (h : Table2 x p q A B) :
    (typ2 x A p q = {(true, true)} ∧ absCos (x p) (x q) ≤ 1 / 3) ∨ (typ2 x A p q = {(true, false)} ∧ √8 / 3 ≤ absCos (x p) (x q)) :=
  h.imp (fun h => ⟨h.1, h.2.2.1.angle hx⟩) fun h => ⟨h.1, h.2.2.1.angle hx⟩

end SmallCuts
