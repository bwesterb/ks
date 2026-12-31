import TwoPartitions.Main

/-!
# Controls

1. The shifts of 057zzat cannot give size ten: there are no three of them (`no_shifts_ten`), so the separate placement is needed.
2. `Exact` read off for two sizes: 9 (27 rays, 54 right angles, rank 17 over the field with two elements) and 2027.
3. A list with one partition only: two partitions are really more than one (`one_only`).
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)

namespace TwoPartitions.Examples

theorem no_shifts_ten : ¬ ∃ p q s, Good 10 p q s := fun ⟨p, q, s, h⟩ => by
  have := h.sum; have := h.pq; have := h.qs; have := h.half; omega

theorem size_nine : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (x : V → E) (P Q : Finset (Finset V)), RealRays x ∧ Fintype.card V = 27 ∧ (orthGraph x).edgeSet.ncard = 54 ∧ P.card = 9 ∧ Q.card = 9 ∧
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun t : (P ∪ Q : Finset (Finset V)) => row (ZMod 2) t.1)) = 17 := by
  obtain ⟨V, i1, i2, x, P, Q, h⟩ := exact_every 9 le_rfl
  exact ⟨V, i1, i2, x, P, Q, h.rays, h.card, h.angles, h.sizes.1, h.sizes.2, h.rank (ZMod 2)⟩

theorem size_2027 : TwoWays 2027 := by
  obtain ⟨V, i1, i2, x, P, Q, h⟩ := exact_every 2027 (by norm_num)
  refine ⟨V, i1, i2, x, P, Q, h.rays, h.card, h.first, h.second, fun e => ?_⟩
  obtain ⟨t, ht⟩ := card_pos.1 (by rw [h.sizes.1]; norm_num : 0 < P.card)
  exact disjoint_left.1 h.disjoint ht (e ▸ ht)

/-- Three axes have exactly one partition. -/
theorem one_only : ¬ TwoWays 1 := by
  rintro ⟨V, _, _, x, P, Q, -, c, hP, hQ, ne⟩
  have u : ∀ {R : Finset (Finset V)}, IsPartition (orthGraph x) R → R = {univ} := fun {R} hR => by
    have r := hR.card; rw [c] at r
    obtain ⟨t, rfl⟩ := card_eq_one.1 (by omega : R.card = 1)
    rw [(card_eq_iff_eq_univ t).1 (((hR.base t (mem_singleton_self t)).card_eq).trans c.symm)]
  exact ne ((u hP).trans (u hQ).symm)

end TwoPartitions.Examples
