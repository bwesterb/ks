import NoFourfold.Main

/-!
# More general forms

* `one_star`: a ray in ANY number of bases, no other shared ray, and at most six further bases: there is a
  colouring.  (The case "five and six loose" of math-model 019 for every multiplicity; also Theorem S of
  `StarBases`, here for lists of bases and any further right angles, by a proof without the cell lemma.)
  With 11 bases: multiplicity at least 5; with 12 bases: at least 6.
-/

namespace NoFourfold

open Classical TriangleRules
open TakeOver PatternRule StarBases

/-- The two losses at `w = π/4`: nothing per base, `(1 - 1/√3)/2 - 1/6` per ray that may beat. -/
theorem loss_four : lossBase (Real.pi / 4) = 0 ∧ lossBeater (Real.pi / 4) ≤ 0.04467 := by
  have hπ := Real.pi_pos
  have f1 : Mates.f (2 * (Real.pi / 4)) = 1 / 6 := by
    have s0 := Mates.s_zero
    rw [Mates.s_eq] at s0
    norm_num at s0
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, s0]
  have e : 2 * (Real.pi / 4) / Real.pi = 1 / 2 := by field_simp; norm_num
  have c : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  constructor
  · unfold lossBase lossBeater; rw [e, f1]; ring
  · unfold lossBeater cap
    rw [e, f1, c]
    have : (0.57734:ℝ) ≤ √(1 / 2 / (1 + 1 / 2)) := by
      apply Real.le_sqrt_of_sq_le; norm_num
    linarith

/-- **One star and at most six loose bases have a colouring**, for a ray `v` in any number of bases. -/
theorem one_star {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}
    (hx : TakeOver.Position G x) (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V}
    (cv : Covered T v) (only : ∀ w, Shared T w → w = v) (h6 : (away T v).card ≤ 6) :
    ¬GraphUncolourable G T := by
  intro hG
  have hπ := Real.pi_pos
  have parts := three_parts hx hT hG v
  have c1 := star_out hN hT cv
  have c2 := out_out hN hT v
  have c3 := out_all (G := G) (T := T) v
  have c4 := star_all hN hT cv (P := leaves T v \ out T v) fun a ha => Or.inr (Finset.mem_sdiff.1 ha).1
  have c5 := star_all hN hT cv (P := {v}) fun a ha => Or.inl (Finset.mem_singleton.1 ha)
  obtain ⟨l1, -⟩ := private_sum hx hT (Q := leaves T v \ out T v) fun w hw => by
    obtain ⟨h1, t, ht, -, h2⟩ := mem_leaves.1 (Finset.mem_sdiff.1 hw).1
    exact ⟨⟨t, ht, h2⟩, fun h => h1 (only w h)⟩
  obtain ⟨-, o2⟩ := private_sum hx hT (Q := out T v) fun w hw => by
    obtain ⟨t, ht, h1, h2⟩ := mem_out.1 hw
    exact ⟨⟨t, ht, h2⟩, fun h => h1 (only w h ▸ h2)⟩
  have bv : beaters G T v ≤ e G T {v} (out T v) := by
    have : beaters G T v ≤ e G T {v} (T.biUnion id) := by
      unfold beaters e
      rw [Finset.sum_singleton, ← Finset.card_filter]
      refine Finset.card_le_card fun u hu => ?_
      obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_filter.2 ⟨mem_union_iff.2 h2, h1,
        h3.resolve_right fun h' => h1.ne' (only u h'.2)⟩
    exact this.trans c5
  have b := (bounds x G T hx hT v cv).2.1 (Real.pi / 4) (by positivity) (by linarith)
  rw [loss_four.1, mul_zero, zero_add] at b
  have b' := mul_le_mul_of_nonneg_left loss_four.2 (Nat.cast_nonneg (α := ℝ) (beaters G T v))
  have bv' : (beaters G T v : ℝ) ≤ e G T {v} (out T v) := by exact_mod_cast bv
  have n2 : (out T v).card ≤ 3 * (away T v).card :=
    (Finset.card_biUnion_le_card_mul _ _ 3 fun s hs => (hT s (mem_away.1 hs).1).card_eq.le).trans
      (by omega)
  have offd : ((away T v ×ˢ away T v).filter fun q => Disjoint q.1 q.2) ⊆ (away T v).offDiag := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
    refine Finset.mem_offDiag.2 ⟨h3, h4, fun h => ?_⟩
    rw [h, disjoint_self] at h2
    have := (hT _ (mem_away.1 h4).1).card_eq
    rw [h2] at this; simp at this
  have q1 := c2.trans (Finset.card_le_card offd)
  rw [Finset.offDiag_card] at q1
  have q2 := free_card_le (T := T) v
  have mono := e_mono_left (G := G) (T := T) (Q := out T v)
    (Finset.sdiff_subset : leaves T v \ out T v ⊆ leaves T v)
  have q3 : e G T (out T v) (out T v) ≤ 30 := q1.trans (by
    generalize (away T v).card = l at h6
    interval_cases l <;> norm_num)
  have n3 : ((out T v).card : ℝ) ≤ 18 := by exact_mod_cast (by omega : (out T v).card ≤ 18)
  have d1 : (e G T (leaves T v \ out T v) (T.biUnion id) : ℝ) + 3 * e G T {v} (out T v) ≤ 18 := by
    exact_mod_cast (by omega :
      e G T (leaves T v \ out T v) (T.biUnion id) + 3 * e G T {v} (out T v) ≤ 18)
  have d2 : (e G T (out T v) (T.biUnion id) : ℝ) + 2 * e G T {v} (out T v) ≤ 48 := by
    exact_mod_cast (by omega :
      e G T (out T v) (T.biUnion id) + 2 * e G T {v} (out T v) ≤ 48)
  have m0 : (0:ℝ) ≤ e G T {v} (out T v) := Nat.cast_nonneg _
  linarith

/-- The sum in `Charging` for all bases of a set of rays is at least 1. -/
def LossAtLeastOne {V : Type} [Fintype V] (x : V → E) : Prop :=
  1 ≤ ∑ v with Covered ((orthGraph x).cliqueFinset 3) v,
    if Shared ((orthGraph x).cliqueFinset 3) v
      then F (through ((orthGraph x).cliqueFinset 3) v).card
        (beaters (orthGraph x) ((orthGraph x).cliqueFinset 3) v)
      else P (beaters (orthGraph x) ((orthGraph x).cliqueFinset 3) v)

/-- **Charging for a Kochen-Specker system**: any multiplicities, any number of bases. -/
theorem ks_charging {V : Type} [Fintype V] {x : V → E} (h : IsKS x) : LossAtLeastOne x :=
  charging x (orthGraph x) _ ⟨h.ne_zero, fun _ _ h => h.2⟩
    (fun _ ht => SimpleGraph.mem_cliqueFinset_iff.1 ht) h.uncol

end NoFourfold
