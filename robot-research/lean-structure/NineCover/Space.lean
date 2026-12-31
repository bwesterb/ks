import NineCover.Statement
import NineTransfer.Main
import ForcedCosts.Main
import FourPairs.Main

/-!
# Adding the external ray: `X` becomes the vertex `none` of `Option Y`

`with_pole`: `X` is on the line of no ray of the nine bases (027c), so the rays and `X` are different rays.  The nine bases then forbid the vertex `none` at one, and the
earlier theorems about a ray of the system apply, whether or not other rays at a right angle to `X`, or new bases through `X`, arise.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open Exchange Cutting

set_option linter.unusedSectionVars false

namespace NineCover

variable {Y : Type} [Fintype Y] {y : Y → E} {X : E}

/-- The rays with `X`. -/
def pt (y : Y → E) (X : E) (p : Option Y) : E := p.elim X y

@[simp] theorem pt_none : pt y X none = X := rfl
@[simp] theorem pt_some (a : Y) : pt y X (some a) = y a := rfl

theorem mem_flat {a : Y} : a ∈ flat y X ↔ ⟪X, y a⟫_ℝ = 0 := by simp [flat]

theorem mem_bases' {t : Finset Y} : t ∈ TwoThreefold.bases (orthGraph y) ↔ IsBase y t := SimpleGraph.mem_cliqueFinset_iff

/-- The bases as sets of vertices of `Option Y`. -/
noncomputable abbrev up (y : Y → E) : Finset (Finset (Option Y)) := ActiveProblem.lift (TwoThreefold.bases (orthGraph y))

theorem mem_up {t : Finset (Option Y)} : t ∈ up y ↔ ∃ s, IsBase y s ∧ s.map Function.Embedding.some = t := by
  unfold up ActiveProblem.lift
  rw [Finset.mem_map]
  exact ⟨fun ⟨s, h, e⟩ => ⟨s, mem_bases'.1 h, e⟩, fun ⟨s, h, e⟩ => ⟨s, mem_bases'.2 h, e⟩⟩

theorem some_mem {s : Finset Y} {a : Y} : some a ∈ s.map Function.Embedding.some ↔ a ∈ s := by simp

theorem none_mem {s : Finset Y} : none ∉ s.map Function.Embedding.some := by simp

theorem base_up {s : Finset Y} (h : IsBase y s) : IsBase (pt y X) (s.map Function.Embedding.some) := by
  refine ⟨?_, by rw [Finset.card_map, h.card_eq]⟩
  rintro p hp q hq n
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hp)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hq)
  have k := h.isClique ha hb fun e => n (congrArg _ e)
  exact ⟨n, k.2⟩

namespace Blocks
variable (S : Blocks y X)
include S

/-- **`X` is absent**: it is on the line of no ray.  Otherwise it is in one of the nine bases, and the at most eight others allow it (027c). -/
theorem not_line (a : Y) (r : ℝ) : X ≠ r • y a := by
  intro e
  have r0 : r ≠ 0 := by rintro rfl; exact S.pole (by rw [e, zero_smul])
  obtain ⟨t, ht, hat⟩ := S.covered a
  have h9 := NineRequired.basePrice_nine y a ((TwoThreefold.bases (orthGraph y)).filter fun t => a ∉ t) S.rays
    (fun s hs => ⟨mem_bases'.1 (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩) (fun c hc hac => by
      obtain ⟨s, hs, h⟩ := S.blocks (c \ {b | ⟪X, y b⟫_ℝ = 0}) (fun b hb => hb.2) fun b hb d hd k => hc b hb.1 d hd.1 k.1 k.2
      have has : a ∉ s := fun h' => h a h' ⟨hac, fun h0 => S.rays.ne_zero a ((inner_self_eq_zero (𝕜 := ℝ)).1 (by
        have : ⟪X, y a⟫_ℝ = 0 := h0
        rw [e, real_inner_smul_left] at this
        exact (mul_eq_zero.1 this).resolve_left r0))⟩
      refine ⟨s, by simpa using ⟨hs, has⟩, fun b hb hbc => h b hb ⟨hbc, fun h0 => ?_⟩⟩
      have h0 : ⟪X, y b⟫_ℝ = 0 := h0
      rw [e, real_inner_smul_left] at h0
      exact hc a hac b hbc (fun e => has (e ▸ hb)) ((mul_eq_zero.1 h0).resolve_left r0))
  have : ((TwoThreefold.bases (orthGraph y)).filter fun t => a ∉ t).card < 9 := by
    rw [← S.nine]
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨t, ht, fun h => h hat⟩)
  omega

theorem with_pole : Cutting.IsRays (pt y X) where
  ne_zero := by rintro (_ | a); exacts [S.pole, S.rays.ne_zero a]
  not_parallel := by
    rintro (_ | a) (_ | b) n r e
    · exact n rfl
    · have e : y b = r • X := e
      have r0 : r ≠ 0 := by rintro rfl; exact S.rays.ne_zero b (by rw [e, zero_smul])
      exact S.not_line b r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
    · exact S.not_line a r e
    · exact S.rays.not_parallel a b (fun h => n (congrArg _ h)) r e

theorem up_base : ∀ t ∈ up y, IsBase (pt y X) t ∧ none ∉ t := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := mem_up.1 ht
  exact ⟨base_up hs, none_mem⟩

theorem up_card : (up y).card = 9 := by unfold up ActiveProblem.lift; rw [Finset.card_map, S.nine]

theorem forces : Forces (pt y X) (up y) none := by
  intro c hc h0
  obtain ⟨t, ht, h⟩ := S.blocks {a | some a ∈ c} (fun a ha => hc none h0 (some a) ha (by simp)) fun a ha b hb k => hc _ ha _ hb (fun e => k.1 (Option.some.inj e)) k.2
  refine ⟨_, Finset.mem_coe.2 (mem_up.2 ⟨t, mem_bases'.1 ht, rfl⟩), fun p hp hpc => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
  exact h a ha hpc

/-- A base has at most one horizontal ray: two would have `X` as the third. -/
theorem one_flat {t : Finset Y} (ht : IsBase y t) {p q : Y} (hp : p ∈ t) (hq : q ∈ t) (h1 : ⟪X, y p⟫_ℝ = 0) (h2 : ⟪X, y q⟫_ℝ = 0) : p = q :=
  Option.some.inj (NineRequired.separate S.with_pole (base_up ht) none_mem (some_mem.2 hp) (some_mem.2 hq) h1 h2)

theorem sq : TwoThreefold.NoSquare (orthGraph (pt y X)) := SevenApart.noSquare S.with_pole

theorem sqY : TwoThreefold.NoSquare (orthGraph y) := SevenApart.noSquare S.rays

/-- "Each terminal occurs at most three times": 056bo, for the external ray. -/
theorem group {p : Y} (hp : p ∈ flat y X) : ActiveProblem.times (TwoThreefold.bases (orthGraph y)) p ≤ 3 := by
  have h := FourPairs.at_most_three S.with_pole (fun t ht => (S.up_base t ht).1) S.up_card.le S.forces (y := some p) (show ⟪X, y p⟫_ℝ = 0 from mem_flat.1 hp)
  refine le_trans (Finset.card_le_card_of_injOn (fun s => s.map Function.Embedding.some) (fun s hs => ?_) fun s _ s' _ e => Finset.map_injective _ e) h
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
  exact FourPairs.mem_through.2 ⟨mem_up.2 ⟨s, mem_bases'.1 h1, rfl⟩, some_mem.2 h2⟩

end Blocks

/-- The pair contexts, in both forms. -/
theorem pairs_up : ActivePairs.pairs (pt y X) none (up y) =
    (pairsOf (TwoThreefold.bases (orthGraph y)) (flat y X)).map ⟨Finset.map Function.Embedding.some, Finset.map_injective _⟩ := by
  ext t
  unfold ActivePairs.pairs pairsOf NineRequired.Touched
  simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk, mem_up]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, p, hp, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
    exact ⟨s, ⟨mem_bases'.2 hs, a, ha, mem_flat.2 h⟩, rfl⟩
  · rintro ⟨s, ⟨hs, a, ha, h⟩, rfl⟩
    exact ⟨⟨s, mem_bases'.1 hs, rfl⟩, some a, some_mem.2 ha, show ⟪X, y a⟫_ℝ = 0 from mem_flat.1 h⟩

theorem pairs_card : (ActivePairs.pairs (pt y X) none (up y)).card = (pairsOf (TwoThreefold.bases (orthGraph y)) (flat y X)).card := by
  rw [pairs_up, Finset.card_map]

end NineCover
