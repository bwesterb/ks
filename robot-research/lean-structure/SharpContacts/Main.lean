import ExtremeEights.Main
import SharpContacts.Reduce
import SharpContacts.Colour

/-!
# 056bp40: main theorems (upper bounds)

READ THIS.  `eight`, `nine`, `ten`: at most 25, 31, 38 pairs, from: `EighthFour`, `EightSearch` (056bp23, 056bp29), `NoEight 31` (056bp35), `EightGraphs`, `NineGraphs` (the 24 and 15 signatures) and
`Extensions` (the search of this text).  Nothing else is assumed: each of the 18 graphs has a colouring (`good_all`, kernel).  The lower bounds and `SharpPairs` are in `Examples.lean`.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset

namespace SharpContacts

variable {V : Type} {x : V → E}

/-! ### The old graphs have colourings -/

/-- One colouring for each of the 18 graphs, as a binary number. -/
def colour18 : List ℕ := [272475, 279868, 2973, 68915, 8655, 10651, 198773, 2097279, 2101455, 2098767, 2101311, 2105519, 133022, 264863, 4194431, 511, 8554125, 2220392]

/-- The bits of `s` have no edge and meet each triangle. -/
def goodColour (m : Fin 18) (s : ℕ) : Bool :=
  (List.finRange (size m)).all fun i => (List.finRange (size m)).all fun j => !joined m i j || (!(s.testBit i && s.testBit j) && (s.testBit i || s.testBit j || (List.finRange (size m)).all fun k => !(joined m i k && joined m j k) || s.testBit k))

set_option maxRecDepth 100000 in
theorem good_all : ∀ m : Fin 18, goodColour m (colour18.getD m 0) = true := by decide +kernel

theorem size_le : ∀ m : Fin 18, 22 ≤ size m ∧ size m ≤ 26 := by decide +kernel

/-- Each of the 18 graphs has a colouring. -/
theorem graph_colour {m : Fin 18} {q : Fin (size m) → V} (h : IsGraph x m q) [DecidableEq V] : ∃ S, ExtremeEights.Colours (orthGraph x) (univ.image q) S := by
  let s := colour18.getD m 0
  have ok : ∀ i j, joined m i j = true → ¬(s.testBit i = true ∧ s.testBit j = true) ∧ (s.testBit i = true ∨ s.testBit j = true ∨ ∀ k, joined m i k = true → joined m j k = true → s.testBit k = true) := fun i j ij => by
    have g := good_all m
    unfold goodColour at g
    have g := List.all_eq_true.1 (List.all_eq_true.1 g i (List.mem_finRange i)) j (List.mem_finRange j)
    rw [ij, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, List.all_eq_true] at g
    refine ⟨fun k => ?_, (or_assoc.1 g.2).imp id (Or.imp id fun g k h1 h2 => ?_)⟩
    · have := g.1; rw [show colour18.getD m 0 = s from rfl, k.1, k.2] at this; exact absurd this (by decide)
    · have := g k (List.mem_finRange k); rw [h1, h2] at this; exact this
  have edge : ∀ i j, (orthGraph x).Adj (q i) (q j) → joined m i j = true := fun i j a => (h.angle i j).1 a.2
  refine ⟨{v | ∃ i, q i = v ∧ s.testBit i = true}, ?_, fun T hT cl => ?_⟩
  · rintro _ ⟨i, rfl, hi⟩ _ ⟨j, rfl, hj⟩ a
    exact (ok i j (edge i j a)).1 ⟨hi, hj⟩
  · obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := SimpleGraph.is3Clique_iff.1 cl
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hT (show u ∈ _ by simp)); obtain ⟨j, -, rfl⟩ := mem_image.1 (hT (show v ∈ _ by simp)); obtain ⟨k, -, rfl⟩ := mem_image.1 (hT (show w ∈ _ by simp))
    rcases (ok i j (edge _ _ uv)).2 with g | g | g
    · exact ⟨q i, by simp, i, rfl, g⟩
    · exact ⟨q j, by simp, j, rfl, g⟩
    · exact ⟨q k, by simp, k, rfl, g k (edge _ _ uw) (edge _ _ vw)⟩

/-- **Section 3**: none of the 18 graphs is on the rays of a system without a colouring through 31 rays (all right angles between the old rays being those of the graph). -/
theorem no_graph (H : Extensions) [Fintype V] (ks : IsKS x) (c31 : Fintype.card V ≤ 31) {m : Fin 18} {q : Fin (size m) → V} (g : IsGraph x m q) : False := by
  classical
  have hx : RealRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  have cq : (univ.image q).card = size m := by rw [card_image_of_injective _ g.inj, card_univ, Fintype.card_fin]
  have sm := size_le m
  refine ExtremeEights.ks_none ks (ExtremeEights.by_search (subset_univ (univ.image q)) (graph_colour g) (n := 31 - size m) (by rw [card_univ, cq]; omega) fun O dis o1 on cov _ => ?_)
  obtain ⟨c, D, K, I, t⟩ := H V x m q hx g O (by convert dis) o1 (by omega) (by convert marked_of (SevenAndThree.noSquare hx.1 hx.2) dis cov)
  exact ⟨c, _, by convert t.test⟩

/-! ### Eight, nine and ten bases -/

/-- **Eight bases.** -/
theorem eight (H1 : EighthFour) (H2 : EightSearch) (H8 : ExtremeEights.NoEight 31) (G : EightGraphs) (H : Extensions) : AtMost 31 8 25 := fun V _ x ks c31 e h => by
  have b := (eightBases H1 H2 V x e h).2.1
  by_contra lt
  have h26 : (touching x e).card = 26 := by omega
  rcases ExtremeEights.touching26 H1 H2 x e h h26 with k | ⟨m, σ, τ, ex⟩
  · obtain ⟨m, q, -, g, -⟩ := G V x e h h26 k
    exact no_graph H ks c31 g
  · -- disjoint bases: 26 different contacts
    have d := disjoint_pairs h fun i j a b k => by
      have := (ex.disjoint (σ.symm i) (σ.symm j) ((τ (σ.symm i)).symm a) ((τ (σ.symm j)).symm b) (by simpa using k)).1
      exact σ.symm.injective this
    have := H8 V x ks c31 e h
    omega

/-- **Nine bases**, from the bound for eight. -/
theorem nine (B : AtMost 31 8 25) (G : NineGraphs) (H : Extensions) : AtMost 31 9 31 := fun V _ x ks c31 e h => by
  have h8 : ∀ k : Fin 9, (touching x fun i => e (k.succAbove i)).card ≤ 25 := fun k => B V x ks c31 _ (h.sub (Fin.succAbove_right_injective (p := k)))
  have a := average h8
  by_contra lt
  have h32 : (touching x e).card = 32 := by omega
  obtain ⟨m, q, -, g, -⟩ := G V x e h h32 (matching h8 h32)
  exact no_graph H ks c31 g

/-- **One base more**: `T J' ≤ (T + 2) J`, for any number of rays. -/
theorem step {n T J J' : ℕ} (B : AtMost n (T + 1) J) (h : (T + 2) * J < T * (J' + 1)) : AtMost n (T + 2) J' := fun V _ x ks c e hb => by
  have a := average (x := x) (e := e) fun k => B V x ks c _ (hb.sub (Fin.succAbove_right_injective (p := k)))
  by_contra lt
  have : T * (J' + 1) ≤ T * (touching x e).card := Nat.mul_le_mul_left _ (by omega)
  have e1 : T + 1 - 1 = T := rfl
  rw [e1] at a
  exact absurd (this.trans a) (by rw [show T + 1 + 1 = T + 2 from rfl]; omega)

/-- **Ten bases**, from the bound for nine: `8 J ≤ 310`. -/
theorem ten (B : AtMost 31 9 31) : AtMost 31 10 38 := step (T := 8) B (by norm_num)

/-- The same step again (not in the text): 46 and 55 pairs for eleven and twelve bases. -/
theorem eleven_twelve (B : AtMost 31 10 38) : AtMost 31 11 46 ∧ AtMost 31 12 55 :=
  have a : AtMost 31 11 46 := step (T := 9) B (by norm_num)
  ⟨a, step (T := 10) a (by norm_num)⟩

/-- **All upper bounds.** -/
theorem upper (H1 : EighthFour) (H2 : EightSearch) (H8 : ExtremeEights.NoEight 31) (G8 : EightGraphs) (G9 : NineGraphs) (H : Extensions) : AtMost 31 8 25 ∧ AtMost 31 9 31 ∧ AtMost 31 10 38 :=
  have a := eight H1 H2 H8 G8 H
  have b := nine a G9 H
  ⟨a, b, ten b⟩

end SharpContacts
