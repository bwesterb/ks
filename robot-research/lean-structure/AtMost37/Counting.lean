import AtMost37.Local

/-!
# The linear inequalities hold
-/

namespace AtMost37

open Classical TriangleRules
open EndPrices
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {e : P ≃ V}

section
variable (h : Layout G e)
include h

attribute [local irreducible] m q k d n D XX cnt Ws Cs Ls

set_option maxHeartbeats 1000000 in
theorem counts (hE : 38 ≤ numExtra G) : ∃ CC WW LL : ℤ,
    Counts (cnt G e Cs) (cnt G e Ws) (cnt G e Ls) CC WW (D G e Ws Ls : ℕ) LL (XX G e : ℕ) ∧
    ∑ v ∈ Cs, (q G e v : ℤ) = 2 * CC ∧ (D G e Ws Ws : ℤ) = 2 * WW ∧ (D G e Ls Ls : ℤ) = 2 * LL := by
  obtain ⟨CC, WW, LL, h1, h2, h3, h4, h5, h6⟩ := numbers h
  have sC := sum_types (G := G) (e := e) (S := Cs) (ty := ty0) (by decide) fun v hv => type0 h (isC_not hv)
  have sL := sum_types (G := G) (e := e) (S := Ls) (ty := ty0) (by decide) fun v hv => type0 h (isL_not hv)
  have sW := sum_types (G := G) (e := e) (S := Ws) (ty := ty1) (by decide) fun v hv => type1 h hv
  -- degree sums
  have dC : ∑ v ∈ Cs, ((m G e v : ℤ) - q G e v) = ∑ v ∈ Ws, (q G e v : ℤ) + ∑ v ∈ Ls, (q G e v : ℤ) := by
    simp only [mq, Finset.sum_add_distrib]
    simp only [← Nat.cast_sum, sum_d, sum_q]
  have dW : ∑ v ∈ Ws, ((m G e v : ℤ) - q G e v) = 2 * WW + (D G e Ws Ls : ℕ) := by
    simp only [mq, Finset.sum_add_distrib]
    simp only [← Nat.cast_sum, sum_d]
    rw [h2]; push_cast; ring
  have dL : ∑ v ∈ Ls, ((m G e v : ℤ) - q G e v) = 2 * LL + (D G e Ws Ls : ℕ) := by
    simp only [mq, Finset.sum_add_distrib]
    simp only [← Nat.cast_sum, sum_d]
    rw [h3, D_symm]; push_cast; ring
  have tot : ∑ v ∈ Cs, (m G e v : ℤ) + (∑ v ∈ Ws, (m G e v : ℤ) + ∑ v ∈ Ls, (m G e v : ℤ)) = 2 * numExtra G := by
    have : ∑ v, m G e v = 2 * numExtra G := by
      rw [← sum_mm, ← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun v _ => (mm_eq v).symm
    rw [sum_all] at this
    exact_mod_cast this
  have qC : ∑ v ∈ Cs, (q G e v : ℤ) = 2 * CC := by exact_mod_cast h1
  -- the paths
  have pU := paths h
  rw [sum_all] at pU
  have uC : ∑ v ∈ Cs, ((((if isW v then 1 else 0) + q G e v : ℕ) : ℤ) * (((if isW v then 1 else 0) + q G e v : ℕ) - 1)
      + if isC v = true then (q G e v : ℤ) else 0) = ∑ v ∈ Cs, (q G e v : ℤ) * q G e v :=
    Finset.sum_congr rfl fun v hv => by simp [isC_not hv, mem_Cs.1 hv]; ring
  have uW : ∑ v ∈ Ws, ((((if isW v then 1 else 0) + q G e v : ℕ) : ℤ) * (((if isW v then 1 else 0) + q G e v : ℕ) - 1)
      + if isC v = true then (q G e v : ℤ) else 0) = ∑ v ∈ Ws, ((q G e v : ℤ) * q G e v + q G e v) :=
    Finset.sum_congr rfl fun v hv => by
      have : isC v = false := by revert v; decide +kernel
      simp [mem_Ws.1 hv, this]; ring
  have uL : ∑ v ∈ Ls, ((((if isW v then 1 else 0) + q G e v : ℕ) : ℤ) * (((if isW v then 1 else 0) + q G e v : ℕ) - 1)
      + if isC v = true then (q G e v : ℤ) else 0) = ∑ v ∈ Ls, (q G e v : ℤ) * (q G e v - 1) :=
    Finset.sum_congr rfl fun v hv => by
      have : isC v = false := by revert v; decide +kernel
      simp [isL_not hv, this]
  rw [uC, uW, uL] at pU
  -- low wings
  have low : (WW : ℤ) + (XX G e : ℕ) ≤ ∑ v ∈ Ws, if m G e v + q G e v + 1 ≤ 3 then ((m G e v : ℤ) - q G e v) else 0 := by
    have a1 := ww_low h
    have a2 : (∑ v ∈ Ws, if m G e v + q G e v + 1 ≤ 3 then ((m G e v : ℤ) - q G e v) else 0) =
        ((D G e (lowW G e) Ws + D G e (lowW G e) Ls : ℕ) : ℤ) := by
      unfold D lowW
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← kW h hv, mq]
      split_ifs <;> simp
    rw [a2]
    unfold XX
    push_cast
    omega
  have nd : (∑ u ∈ Ls, if 4 ≤ m G e u + q G e u then ((m G e u - q G e u - 2 : ℕ) : ℤ) else 0) ≤ (XX G e : ℕ) := by
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 (need h))
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [kL h hv]
    split_ifs <;> simp
  have cC : ∑ v ∈ Cs, (1 : ℤ) = 4 := by rw [Finset.sum_const, card_Cs]; rfl
  have cW : ∑ v ∈ Ws, (1 : ℤ) = 16 := by rw [Finset.sum_const, card_Ws]; rfl
  have cL : ∑ v ∈ Ls, (1 : ℤ) = 9 := by rw [Finset.sum_const, card_Ls]; rfl
  have h5' : (WW : ℤ) + 3 * CC + ∑ v ∈ Ws, (q G e v : ℤ) ≤ 18 := by exact_mod_cast h5
  have h6' : ((D G e Ws Ls : ℕ) : ℤ) + 2 * ∑ v ∈ Ls, (q G e v : ℤ) ≤ 24 := by exact_mod_cast h6
  have tot' : (38 : ℤ) ≤ CC + (∑ v ∈ Ws, (q G e v : ℤ) + ∑ v ∈ Ls, (q G e v : ℤ)) + WW + (D G e Ws Ls : ℕ) + LL := by
    rw [Finset.sum_sub_distrib] at dC dW dL
    have : (38 : ℤ) ≤ numExtra G := by exact_mod_cast hE
    linarith
  refine ⟨CC, WW, LL, ?_, qC, by exact_mod_cast h2, by exact_mod_cast h3⟩
  have z0 : ∀ S a b, 0 ≤ cnt G e S a b := fun S a b => by unfold cnt; positivity
  constructor
  · exact z0 _
  · exact z0 _
  · exact z0 _
  · have := sC fun _ _ => 1
    rw [cC] at this
    norm_num [ty0] at this; linarith only [this]
  · have := sW fun _ _ => 1
    rw [cW] at this
    norm_num [ty1] at this; linarith only [this]
  · have := sL fun _ _ => 1
    rw [cL] at this
    norm_num [ty0] at this; linarith only [this]
  · have := sC fun _ b => b
    rw [qC] at this
    norm_num [ty0] at this; linarith only [this]
  · have a1 := sC fun a b => a - b
    have a2 := sW fun _ b => b
    have a3 := sL fun _ b => b
    rw [dC, a2, a3] at a1
    norm_num [ty0, ty1] at a1; linarith only [a1]
  · have a1 := sW fun a b => a - b
    rw [dW] at a1
    norm_num [ty1] at a1; linarith only [a1]
  · have a1 := sL fun a b => a - b
    rw [dL] at a1
    norm_num [ty0] at a1; linarith only [a1]
  · have a2 := sW fun _ b => b
    have a3 := sL fun _ b => b
    rw [a2, a3] at tot'
    norm_num [ty0, ty1] at tot'; linarith only [tot']
  · have a1 := sC fun _ b => (b : ℤ) * b
    have a2 := sW fun _ b => (b : ℤ) * b + b
    have a3 := sL fun _ b => (b : ℤ) * (b - 1)
    rw [a1, a2, a3] at pU
    norm_num [ty0, ty1] at pU; linarith only [pU]
  · exact_mod_cast h4
  · have a3 := sL fun _ b => b
    rw [a3] at h6'
    norm_num [ty0] at h6'; linarith only [h6']
  · have a2 := sW fun _ b => b
    rw [a2] at h5'
    norm_num [ty1] at h5'; linarith only [h5']
  · have a2 := sW fun a b => if a + b + 1 ≤ 3 then (a : ℤ) - b else 0
    rw [a2] at low
    norm_num [ty1] at low; linarith only [low]
  · have a3 := sL fun a b => if 4 ≤ a + b then ((a - b - 2 : ℕ) : ℤ) else 0
    rw [a3] at nd
    norm_num [ty0] at nd; linarith only [nd]
  · have := mPP h 4
    rw [sW fun a b => if 4 ≤ a + b + 1 then (a : ℤ) - b else 0, sL fun a b => if 4 ≤ a + b then (a : ℤ) - b else 0,
      sW fun a b => if a + b + 1 ≤ 7 - 4 then (a : ℤ) - b else 0,
      sL fun a b => if a + b ≤ 7 - 4 then (a : ℤ) - b else 0] at this
    norm_num [ty0, ty1] at this; linarith only [this]
  · have := mPP h 5
    rw [sW fun a b => if 5 ≤ a + b + 1 then (a : ℤ) - b else 0, sL fun a b => if 5 ≤ a + b then (a : ℤ) - b else 0,
      sW fun a b => if a + b + 1 ≤ 7 - 5 then (a : ℤ) - b else 0,
      sL fun a b => if a + b ≤ 7 - 5 then (a : ℤ) - b else 0] at this
    norm_num [ty0, ty1] at this; linarith only [this]
  · have := mPP h 6
    rw [sW fun a b => if 6 ≤ a + b + 1 then (a : ℤ) - b else 0, sL fun a b => if 6 ≤ a + b then (a : ℤ) - b else 0,
      sW fun a b => if a + b + 1 ≤ 7 - 6 then (a : ℤ) - b else 0,
      sL fun a b => if a + b ≤ 7 - 6 then (a : ℤ) - b else 0] at this
    norm_num [ty0, ty1] at this; linarith only [this]
  · have := mPC h 1
    rw [sW fun a b => if 1 ≤ a + b + 1 then (b : ℤ) else 0, sL fun a b => if 1 ≤ a + b then (b : ℤ) else 0,
      sC fun a b => if a + b ≤ 7 - 1 then (a : ℤ) - b else 0] at this
    norm_num [ty0, ty1] at this; linarith only [this]
  · have := mPC h 2
    rw [sW fun a b => if 2 ≤ a + b + 1 then (b : ℤ) else 0, sL fun a b => if 2 ≤ a + b then (b : ℤ) else 0,
      sC fun a b => if a + b ≤ 7 - 2 then (a : ℤ) - b else 0] at this
    norm_num [ty0, ty1] at this; linarith only [this]
  · have := mPC h 3
    rw [sW fun a b => if 3 ≤ a + b + 1 then (b : ℤ) else 0, sL fun a b => if 3 ≤ a + b then (b : ℤ) else 0,
      sC fun a b => if a + b ≤ 7 - 3 then (a : ℤ) - b else 0] at this
    norm_num [ty0, ty1] at this; linarith only [this]
  · have := mPC h 4
    rw [sW fun a b => if 4 ≤ a + b + 1 then (b : ℤ) else 0, sL fun a b => if 4 ≤ a + b then (b : ℤ) else 0,
      sC fun a b => if a + b ≤ 7 - 4 then (a : ℤ) - b else 0] at this
    norm_num [ty0, ty1] at this; linarith only [this]
  · have := mPC h 5
    rw [sW fun a b => if 5 ≤ a + b + 1 then (b : ℤ) else 0, sL fun a b => if 5 ≤ a + b then (b : ℤ) else 0,
      sC fun a b => if a + b ≤ 7 - 5 then (a : ℤ) - b else 0] at this
    norm_num [ty0, ty1] at this; linarith only [this]
  · have := mPC h 6
    rw [sW fun a b => if 6 ≤ a + b + 1 then (b : ℤ) else 0, sL fun a b => if 6 ≤ a + b then (b : ℤ) else 0,
      sC fun a b => if a + b ≤ 7 - 6 then (a : ℤ) - b else 0] at this
    norm_num [ty0, ty1] at this; linarith only [this]
  · have := mCC h 4
    rw [sC fun a b => if 4 ≤ a + b then (b : ℤ) else 0, sC fun a b => if a + b ≤ 7 - 4 then (b : ℤ) else 0] at this
    norm_num [ty0] at this; linarith only [this]
  · have := mCC h 5
    rw [sC fun a b => if 5 ≤ a + b then (b : ℤ) else 0, sC fun a b => if a + b ≤ 7 - 5 then (b : ℤ) else 0] at this
    norm_num [ty0] at this; linarith only [this]
  · have := mCC h 6
    rw [sC fun a b => if 6 ≤ a + b then (b : ℤ) else 0, sC fun a b => if a + b ≤ 7 - 6 then (b : ℤ) else 0] at this
    norm_num [ty0] at this; linarith only [this]

end

end AtMost37
