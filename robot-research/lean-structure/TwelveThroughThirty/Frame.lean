import TwelveThroughThirty.Statement
import TwoThreefold.Main
import TwoThreefold.Count
import TwoMoreLines.Main
import LastPattern.Main

/-!
# A base as a frame

For a base `{p 0, p 1, p 2}` of a system covered by eleven bases, each ray in one base or two:

* `frame_of`: an orthonormal frame on its three lines;
* `load_eq`: the number `k` of `TwoThreefold` is `z + m + q`;
* `sides_card`, `triples_card`: the numbers of sides with label `i` and of interior triples;
* `mem_triples`: the interior triples are the bases without a contact to the frame;
* `missed_card`: their number for any base;
* `least_le`: the sign test.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TwelveThroughThirty

open EndPrices hiding NoSquare touched
open TwoMoreLines (Covered11)
open TwoThreefold hiding bases
open SixResidual (ks_rays ks_system)
open SixResidual (unit_orthonormal unit_onLine)
open Place

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem tri {t : Finset V} (ht : t ∈ bases 𝔾) : ∃ p : Fin 3 → V, Finset.univ.image p = t ∧ ∀ i j, i ≠ j → (𝔾).Adj (p i) (p j) := by
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := SimpleGraph.is3Clique_iff.1 (EndPrices.mem_bases.1 ht)
  refine ⟨![u, v, w], by ext z; simp [Fin.exists_fin_succ, eq_comm], fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact uv
    | exact uw
    | exact vw
    | exact uv.symm
    | exact uw.symm
    | exact vw.symm

/-- An orthonormal frame on three pairwise orthogonal rays. -/
theorem frame_of (h0 : ∀ v, x v ≠ 0) {p : Fin 3 → V} (hp : ∀ i j, i ≠ j → (𝔾).Adj (p i) (p j)) :
    ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ ∀ i, SixResidual.OnLine x (e i) (p i) :=
  ⟨_, unit_orthonormal (fun i => h0 (p i)) fun i j hij => (hp i j hij).2, fun i => (unit_onLine fun i => h0 (p i)).2 ⟨1, (one_smul _ _).symm⟩⟩

theorem mul_eq (v : V) : mul 𝔾 v = numBases 𝔾 v := rfl

theorem together_iff {u v : V} (h : (𝔾).Adj u v) : ¬Together 𝔾 u v ↔ Partner 𝔾 u v := by
  rw [partner_iff]; exact ⟨fun k => ⟨h, k⟩, fun k => k.2⟩

section
variable (S : Covered11 x)
include S

theorem load_eq (v : V) : TwoThreefold.load 𝔾 v = kk 𝔾 v := by
  have h1 := TwoThreefold.touched_card (noSquare S.ks) v
  have h2 := touched_flat S.flat S.square v
  have h3 : TwoThreefold.touched 𝔾 v = EndPrices.touched 𝔾 v := by
    ext t
    simp only [TwoThreefold.touched, EndPrices.touched, Finset.mem_filter]
    rfl
  rw [h3, h2, mul_eq] at h1
  omega

variable {e : Fin 3 → E} {p : Fin 3 → V} (he : Orthonormal ℝ e) (hp : ∀ i, SixResidual.OnLine x (e i) (p i))
include he hp

theorem rest_sum : (rest 𝔾 p).card + ∑ i, numBases 𝔾 (p i) = 13 := by
  have h := (placed_of (ks_rays S.ks) he hp).rest_card
  have : (TwoThreefold.bases 𝔾).card = 11 := S.eleven
  rw [this] at h; exact h

/-- **The sides with label `i`**: `k(p i)`, less one for every other axis that is a centre. -/
theorem sides_card (i : Fin 3) : (sides 𝔾 (placeOf x e) p i).card + ∑ j, numBases 𝔾 (p j) = kk 𝔾 (p i) + numBases 𝔾 (p i) + 2 := by
  have hx := ks_rays S.ks
  have hT := (ks_system S.ks).1
  have h1 := sides_add_free hx he hp hT i
  have h2 := free_add_touched (G := 𝔾) (p i)
  have h3 := TwoThreefold.touched_card (noSquare S.ks) (p i)
  rw [load_eq S, mul_eq] at h3
  have h4 : (TwoThreefold.bases 𝔾).card = 11 := S.eleven
  have h5 := rest_sum S he hp
  have h6 : (SixResidual.residual x (SixResidual.allBases x) e) = rest 𝔾 p := by
    ext t; rw [mem_residual_iff hx hp]; simp [rest]
  rw [h6] at h1
  omega

theorem triples_card : (triples 𝔾 (placeOf x e)).card + ∑ i, (sides 𝔾 (placeOf x e) p i).card + ∑ i, numBases 𝔾 (p i) = 13 := by
  have h1 := (placed_of (ks_rays S.ks) he hp).rest_split
  have h2 := rest_sum S he hp
  omega

/-- **The interior triples are the bases without a contact to the frame.** -/
theorem mem_triples {t : Finset V} : t ∈ triples 𝔾 (placeOf x e) ↔ t ∈ missed 𝔾 (Finset.univ.image p) := by
  have P := placed_of (ks_rays S.ks) he hp
  simp only [triples, missed, Finset.mem_filter]
  refine and_congr_right fun ht => ⟨fun h => ⟨Finset.disjoint_left.2 fun u hu ut => ?_, fun u hu v hv a => ?_⟩, fun h v hv => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨q, hq⟩ := h _ ut
    rw [P.axis_place] at hq; cases hq
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨q, hq⟩ := h _ hv
    rcases (P.axis_adj i v).1 a with ⟨j, -, rfl⟩ | ⟨s, hs⟩
    · rw [P.axis_place] at hq; cases hq
    · rw [hs] at hq; cases hq
  · have mi : ∀ i, p i ∈ Finset.univ.image p := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases hpl : placeOf x e v with i | ⟨i, s⟩ | q
    · exact absurd ((P.axis_iff i v).1 hpl ▸ hv) (Finset.disjoint_left.1 h.1 (mi i))
    · exact absurd (P.of_plane hpl) (h.2 _ (mi i) v hv)
    · exact ⟨q, rfl⟩

theorem triples_eq : triples 𝔾 (placeOf x e) = missed 𝔾 (Finset.univ.image p) := Finset.ext fun _ => mem_triples S he hp

theorem axes_sum (f : V → ℕ) : ∑ v ∈ Finset.univ.image p, f v = ∑ i, f (p i) :=
  Finset.sum_image fun i _ j _ h => (placed_of (ks_rays S.ks) he hp).inj h

end

/-- **The number of the bases without a contact to the base `t`.** -/
theorem missed_card (S : Covered11 x) {t : Finset V} (ht : t ∈ bases 𝔾) :
    (missed 𝔾 t).card + ∑ v ∈ t, kk 𝔾 v = 7 + ∑ v ∈ t, numBases 𝔾 v := by
  obtain ⟨p, rfl, hp⟩ := tri ht
  obtain ⟨e, he, ho⟩ := frame_of S.ks.ne_zero hp
  have h1 := triples_card S he ho
  have h2 := fun i => sides_card S he ho i
  rw [axes_sum S he ho, axes_sum S he ho, ← triples_eq S he ho]
  have a := h2 0; have b := h2 1; have c := h2 2
  simp only [Fin.sum_univ_three] at *
  omega

/-! ### The sign test -/

section
variable {G : SimpleGraph V} {place : V → Place} {p : Fin 3 → V} {l : Fin 3 → V → ℝ}

/-- A side determines a set of two octants. -/
theorem side_word (P : Placed G place p l) {t : Finset V} {i : Fin 3} (ht : t ∈ sides G place p i) :
    ∃ s : Bool, ∀ q, (∃ v ∈ t, place v = inner q) ↔ SixResidual.pos q i = s := by
  obtain ⟨-, -, h, hh, s, hs⟩ := Finset.mem_filter.1 ht
  exact ⟨s, P.side_words ht hh hs⟩

/-- **The sign test** (056, section 3). -/
theorem least_le (P : Placed G place p l) (hU : GraphUncolourable G (TwoThreefold.bases G)) :
    least (sides G place p 0).card (sides G place p 1).card (sides G place p 2).card ≤ (triples G place).card := by
  -- the octants that some interior triple misses
  have key : ∀ (A : Finset (Fin 4)), (∀ q ∈ A, ∃ i, ∀ t ∈ sides G place p i, ∃ v ∈ t, place v = inner q) → A.card ≤ (triples G place).card := by
    intro A hA
    have h1 : ∀ q ∈ A, ∃ t ∈ triples G place, ∀ v ∈ t, place v ≠ inner q := by
      intro q hq
      by_contra hno
      push Not at hno
      obtain ⟨i, hi⟩ := hA q hq
      obtain ⟨t, ht, h⟩ := P.blocked_octant hU (q := q) (fun t ht hin => hno t (Finset.mem_filter.2 ⟨ht, hin⟩)) i
      obtain ⟨v, hv, h'⟩ := hi t ht
      exact h v hv h'
    choose! f hf hf' using h1
    refine Finset.card_le_card_of_injOn f hf fun q hq q' hq' h => ?_
    obtain ⟨tb, hin⟩ := Finset.mem_filter.1 (hf q hq)
    obtain ⟨m, hm⟩ := P.triple_words tb hin
    have e1 : q = m := by by_contra hn; obtain ⟨v, hv, h'⟩ := (hm q).2 hn; exact hf' q hq v hv h'
    have e2 : q' = m := by by_contra hn; obtain ⟨v, hv, h'⟩ := (hm q').2 hn; exact hf' q' hq' v (h ▸ hv) h'
    rw [e1, e2]
  have zero : ∀ i, (sides G place p i).card = 0 → 4 ≤ (triples G place).card := fun i h =>
    key Finset.univ fun q _ => ⟨i, fun t ht => by rw [Finset.card_eq_zero.1 h] at ht; simp at ht⟩
  have one : ∀ i, (sides G place p i).card = 1 → ∃ s : Bool, ∀ q, SixResidual.pos q i = s → ∀ t ∈ sides G place p i, ∃ v ∈ t, place v = inner q := by
    intro i h
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h
    obtain ⟨s, hs⟩ := side_word P (t := t) (i := i) (by rw [ht]; simp)
    refine ⟨s, fun q hq t' ht' => ?_⟩
    rw [ht, Finset.mem_singleton] at ht'
    subst ht'
    exact (hs q).2 hq
  have two : ∀ i j, i ≠ j → (sides G place p i).card = 1 → (sides G place p j).card = 1 → 3 ≤ (triples G place).card := by
    intro i j hij h1 h2
    obtain ⟨s, hs⟩ := one i h1
    obtain ⟨s', hs'⟩ := one j h2
    refine le_trans ?_ (key {q | SixResidual.pos q i = s ∨ SixResidual.pos q j = s'} fun q hq => ?_)
    · clear * - hij; revert i j s s'; decide
    · rcases (Finset.mem_filter.1 hq).2 with h | h
      exacts [⟨i, hs q h⟩, ⟨j, hs' q h⟩]
  have single : ∀ i, (sides G place p i).card = 1 → 2 ≤ (triples G place).card := by
    intro i h1
    obtain ⟨s, hs⟩ := one i h1
    refine le_trans ?_ (key {q | SixResidual.pos q i = s} fun q hq => ⟨i, hs q (Finset.mem_filter.1 hq).2⟩)
    clear * -; revert i s; decide
  unfold least
  split_ifs with h h h
  · rcases h with h | h | h
    exacts [zero 0 h, zero 1 h, zero 2 h]
  · rcases h with h | h | h
    exacts [two 0 1 (by decide) h.1 h.2, two 0 2 (by decide) h.1 h.2, two 1 2 (by decide) h.1 h.2]
  · rcases h with h | h | h
    exacts [single 0 h, single 1 h, single 2 h]
  · exact Nat.zero_le _

end

end TwelveThroughThirty
