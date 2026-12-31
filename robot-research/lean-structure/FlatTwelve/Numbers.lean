import FlatTwelve.Statement
import FlatTwelve.Main

/-!
# The numbers of section 1 of math-model 056af, for every form
-/

open Classical
open TwoThreefold
open CommonMate hiding excess
open TwoHighStars (sharedMates sideRays)
open SixResidual (times)
open ThreeWings (sides_add_free sum_mul)

namespace FlatTwelve

open Place

variable {V : Type} [Fintype V] {G : SimpleGraph V} {place : V → Place} {p : Fin 3 → V} {l : Fin 3 → V → ℝ} {N H b m : ℕ}

/-- **The numbers of the texts**: `k(X) = 1 + s₁`, `k(Y) = 2 + s₂`, `k(Z) = 3 + s₃`; `1 ≤ sᵢ ≤ 2`, `s₁ = b - 1`, `g = 8 - ∑ sᵢ`; `34 - N` rays are in two bases;
`N = 9 + a + n`, `n = 24 - ∑ sᵢ - p`, `n ≥ m` (15 in the text), `p = 33 - N - (∑ sᵢ - a)`.  Here `sᵢ` is the number of sides of label `i`, `g` = `triples`,
`a` = `numUnpaired`, `n` = `numInner`, `p` = `excess`. -/
theorem Rules.numbers (F : Rules G place p l N H b m) :
    (load G (p 0) = 1 + (sides G place p 0).card ∧ load G (p 1) = 2 + (sides G place p 1).card ∧ load G (p 2) = 3 + (sides G place p 2).card) ∧
    (∀ i, 1 ≤ (sides G place p i).card ∧ (sides G place p i).card ≤ 2) ∧ (sides G place p 0).card + 1 = b ∧
    (triples G place).card + ∑ i, (sides G place p i).card = 8 ∧
    (Finset.univ.filter fun v => mul G v = 2).card + N = 34 ∧
    N = 9 + numUnpaired G place + numInner place ∧
    numInner place + excess G place + ∑ i, (sides G place p i).card = 24 ∧ m ≤ numInner place ∧
    excess G place + N + ∑ i, (sides G place p i).card = 33 + numUnpaired G place := by
  have P := F.placed
  rw [← F.order]
  have sq : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬G.Adj d a := P.square
  have c1 := P.card_rays
  have c2 := P.rest_card
  have c3 := P.rest_split
  have c4 := P.occurrences
  obtain ⟨m0, m1, m2⟩ := F.frame
  rw [Fin.sum_univ_three, m0, m1, m2] at c1 c2
  rw [F.twelve] at c2
  have one : ∀ v, 1 ≤ mul G v := fun v => by
    by_cases h : v = p 0
    · rw [h, m0]; norm_num
    · exact (F.others v h).1
  have c5 : ∑ v with ∃ q, place v = inner q, mul G v = excess G place + numInner place := by
    unfold excess numInner
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => (Nat.sub_add_cancel (one v)).symm
  have K : ∀ i, load G (p i) + mul G (p i) = 4 + (sides G place p i).card := fun i => by
    have a := touched_card P.sq (p i)
    have b := free_add_touched (G := G) (p i)
    have c := sides_add_free P i
    rw [F.twelve] at b; omega
  have k0 := K 0; have k1 := K 1; have k2 := K 2
  rw [m0] at k0; rw [m1] at k1; rw [m2] at k2
  have u0 := F.load_one (p 0); have u1 := F.load_one (p 1); have u2 := F.load_one (p 2)
  rw [m0] at u0; rw [m1] at u1; rw [m2] at u2
  have mB : ∀ j, p j ∈ Finset.univ.image p := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have T : ∀ i j, Together G (p i) (p j) := fun i j => ⟨_, P.frame_base, mB i, mB j⟩
  have A : ∀ {i j : Fin 3}, i ≠ j → G.Adj (p i) (p j) := fun h => P.axes_adj h
  have g0 := TwoHighStars.load_ge one (p 0)
  have h0 := F.high_extra
  have hc := F.count
  have hb := F.sides_at
  have cX : cost G (p 1) (p 0) = 2 := by unfold cost; rw [ite_eq_left (T 1 0), m0]
  have cX' : cost G (p 2) (p 0) = 2 := by unfold cost; rw [ite_eq_left (T 2 0), m0]
  have cY' : cost G (p 2) (p 1) = 1 := by unfold cost; rw [ite_eq_left (T 2 1), m1]
  have pos_extra : ∀ {v w}, Extra G v w → 1 ≤ cost G v w := fun {v w} h => by unfold cost; rw [ite_eq_right h.2]; exact one w
  -- `s₂ ≥ 1`
  have s1 : 1 ≤ (sides G place p 1).card := by
    by_contra hs
    have small : ∀ w, G.Adj (p 1) w → w ≠ p 0 → cost G (p 1) w = 0 := fun w hw hn => by
      have : cost G (p 1) (p 0) + cost G (p 1) w ≤ load G (p 1) := by
        unfold load
        rw [← Finset.sum_pair hn.symm]
        exact Finset.sum_le_sum_of_subset fun a ha => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          exacts [Finset.mem_filter.2 ⟨Finset.mem_univ _, A (by decide)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩]
      omega
    have z1 : sharedMates G (p 1) ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      have : ∀ a ∈ Finset.univ.filter fun w => G.Adj (p 1) w ∧ Together G (p 1) w ∧ 2 ≤ mul G w, a = p 0 := fun a ha => by
        obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 ha
        by_contra hn
        have := small a h1 hn
        unfold cost at this; rw [ite_eq_left h2] at this; omega
      rw [this a ha, this b hb]
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (F.ordinary_extra (p 1) m1 z1)
    have hw := (Finset.mem_filter.1 hw).2
    have := pos_extra hw
    rw [small w hw.1 (by rintro rfl; exact hw.2 (T 1 0))] at this; omega
  have s2 : 1 ≤ (sides G place p 2).card := by
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (F.private_extra (p 2) m2)
    have hw := (Finset.mem_filter.1 hw).2
    have h1 := pos_extra hw
    have : cost G (p 2) (p 0) + (cost G (p 2) (p 1) + cost G (p 2) w) ≤ load G (p 2) := by
      unfold load
      have n0 : w ≠ p 0 := by rintro rfl; exact hw.2 (T 2 0)
      have n1 : w ≠ p 1 := by rintro rfl; exact hw.2 (T 2 1)
      rw [← Finset.sum_pair n1.symm, ← Finset.sum_insert (by simp [P.inj.ne (show (0 : Fin 3) ≠ 1 by decide), n0.symm])]
      exact Finset.sum_le_sum_of_subset fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        exacts [Finset.mem_filter.2 ⟨Finset.mem_univ _, A (by decide)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, A (by decide)⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hw.1⟩]
    omega
  have ord : (Finset.univ.filter fun v => mul G v = 2).card + Fintype.card V = 34 := by
    have a := sum_mul G
    rw [F.twelve, ← Finset.add_sum_erase _ _ (Finset.mem_univ (p 0)), m0] at a
    have b : ∑ v ∈ Finset.univ.erase (p 0), mul G v = (Finset.univ.erase (p 0)).card + ((Finset.univ.erase (p 0)).filter fun v => mul G v = 2).card := by
      rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have := F.others v (Finset.ne_of_mem_erase hv)
      split_ifs <;> omega
    have c : (Finset.univ.erase (p 0)).filter (fun v => mul G v = 2) = Finset.univ.filter fun v => mul G v = 2 := by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      exact ⟨fun h => h.2, fun h => ⟨by rintro rfl; omega, h⟩⟩
    have d := Finset.card_erase_add_one (Finset.mem_univ (p 0))
    rw [Finset.card_univ] at d
    rw [c] at b; omega
  have hm : m ≤ numInner place := F.interiors
  rw [Fin.sum_univ_three] at *
  refine ⟨⟨by omega, by omega, by omega⟩, fun i => ?_, by omega, by omega, ord, by omega, by omega, hm, by omega⟩
  fin_cases i
  exacts [⟨by change 1 ≤ (sides G place p 0).card; omega, by change (sides G place p 0).card ≤ 2; omega⟩,
    ⟨s1, by change (sides G place p 1).card ≤ 2; omega⟩, ⟨s2, by change (sides G place p 2).card ≤ 2; omega⟩]

/-- **`d = 34 - N - H - p`**: every active ray in two bases is a plane ray counted by `d` or a repeated interior ray; so the choice of the wing makes the number
`p` of repetitions as small as possible. -/
theorem Rules.support_eq (F : Rules G place p l N H b m) : support G (p 0) (Finset.univ.image p) + excess G place + H + N = 34 := by
  have P := F.placed
  have one : ∀ v, 1 ≤ mul G v := fun v => by
    by_cases h : v = p 0
    · rw [h, F.frame.1]; norm_num
    · exact (F.others v h).1
  obtain ⟨-, -, -, -, ord, -⟩ := F.numbers
  rw [← ord, ← F.count]
  have inn : ∀ {v q}, place v = inner q → ∀ i, ¬G.Adj (p i) v := fun {v q} h i a => by
    rcases (P.axis_adj i v).1 a with ⟨j, -, rfl⟩ | ⟨s, hs⟩
    · rw [(P.axis_iff j _).2 rfl] at h; cases h
    · rw [hs] at h; cases h
  have ex : excess G place = (Finset.univ.filter fun v => mul G v = 2 ∧ ∃ q, place v = inner q).card := by
    unfold excess
    rw [Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : ∃ q, place v = inner q
    · have n : v ≠ p 0 := by
        rintro rfl
        obtain ⟨q, h⟩ := h
        rw [(P.axis_iff 0 _).2 rfl] at h; cases h
      have := F.others v n
      simp only [h, and_true, ite_true]
      split_ifs <;> omega
    · simp [h]
  have key : (Finset.univ.filter fun v => mul G v = 2) = ((Finset.univ.filter fun v => Act G (p 0) v ∧ mul G v = 2 ∧ ∃ y ∈ Finset.univ.image p, G.Adj v y) ∪
      Finset.univ.filter fun v => mul G v = 2 ∧ ∃ q, place v = inner q) ∪ Finset.univ.filter fun w => G.Adj (p 0) w ∧ Together G (p 0) w ∧ 2 ≤ mul G w := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, exists_exists_eq_and]
    constructor
    · intro h
      by_cases a : G.Adj (p 0) v
      · exact Or.inr ⟨a, F.mates v a h, h.ge⟩
      · have n0 : v ≠ p 0 := by rintro rfl; have := F.frame.1; omega
        rcases e : place v with j | ⟨j, s⟩ | q
        · have := (P.axis_iff j v).1 e
          subst this
          exact absurd (P.axes_adj fun q => n0 (by rw [q])) a
        · exact Or.inl (Or.inl ⟨⟨n0, a⟩, h, j, ((P.axis_adj j v).2 (Or.inr ⟨s, e⟩)).symm⟩)
        · exact Or.inl (Or.inr ⟨h, q, rfl⟩)
    · rintro ((h | h) | ⟨a, -, k⟩)
      · exact h.2.1
      · exact h.1
      · exact le_antisymm (F.others v a.ne').2 k
  rw [ex, key, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · unfold support sharedMates; congr!
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, exists_exists_eq_and] at h1 h2
    obtain ⟨-, -, i, a⟩ := h1
    obtain ⟨-, q, hq⟩ := h2
    exact inn hq i a.symm
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h | ⟨-, q, hq⟩
    · exact h.1.2 h2.1
    · exact inn hq 0 h2.1

end FlatTwelve
