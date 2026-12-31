import EvenBases.Once
import EvenBases.Rotation

/-!
# Controls

1. The 27 rays of the rotation: 27 rays, each in exactly two of the 18 bases, no other base, 54 right angles; an even family exists (so `twiceThrough29` and `corollary29` are not empty).
2. The deficiency one in `corollary29` and `through31` is attained.
3. These 27 rays have a colouring.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays same noSquare)

namespace EvenBases.Examples

set_option linter.constructorNameAsVariable false

theorem used_eighteen : used eighteen = univ := eq_univ_iff_forall.2 fun p => mem_used.2 (label_mem p)
theorem mult_eighteen : ∀ p : Label, mult eighteen p = 2 := by decide +kernel
theorem clique_U (i : Fin 9) : (∀ p ∈ U i, ∀ q ∈ U i, p ≠ q → Joined p q) ∧ (U i).card = 3 := by
  refine ⟨fun p hp q hq pq => ⟨pq, i, Or.inl ⟨hp, hq⟩⟩, ?_⟩
  rw [U, card_eq_three]; exact ⟨_, _, _, by simp, by simp, by simp, rfl⟩
theorem clique_W (i : Fin 9) : (∀ p ∈ W i, ∀ q ∈ W i, p ≠ q → Joined p q) ∧ (W i).card = 3 := by
  refine ⟨fun p hp q hq pq => ⟨pq, i, Or.inr ⟨hp, hq⟩⟩, ?_⟩
  rw [W, card_eq_three]; exact ⟨_, _, _, by simp, by simp, by simp, rfl⟩
/-- Four right angles at each ray, so 54. -/
theorem card_joined : ∀ p : Label, (univ.filter fun q => Joined p q).card = 4 := by decide +kernel

/-- **The 27 rays**: exactly 54 right angles, exactly the 18 bases, every ray in two. -/
theorem exists_family : ∃ x : Label → E, RealRays x ∧ EvenFamily x eighteen ∧ (used eighteen).card = 27 ∧ (∀ p, mult eighteen p = 2) ∧ (∀ t, (orthGraph x).IsNClique 3 t ↔ t ∈ eighteen) ∧ eighteen.card = 18 ∧
    (orthGraph x).edgeSet.ncard = 54 := by
  obtain ⟨x, hx, h⟩ := rotationExample
  have base : ∀ t ∈ eighteen, (orthGraph x).IsNClique 3 t := fun t ht => by
    rcases mem_union.1 ht with k | k <;> obtain ⟨i, -, rfl⟩ := mem_image.1 k
    · exact ⟨fun p hp q hq pq => (h p q).2 ((clique_U i).1 p hp q hq pq), (clique_U i).2⟩
    · exact ⟨fun p hp q hq pq => (h p q).2 ((clique_W i).1 p hp q hq pq), (clique_W i).2⟩
  refine ⟨x, hx, ⟨⟨_, U_mem 0⟩, base, fun v => by rw [mult_eighteen]; exact even_two⟩, by rw [used_eighteen]; simp, mult_eighteen, fun t => ⟨fun ht => ?_, base t⟩, card_eighteen, ?_⟩
  · obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    obtain ⟨s, hs, ha, hb⟩ := joined_mem a b ((h a b).1 ab)
    rw [same (noSquare hx.1 hx.2) ht (base s hs) ab.1 (by simp) (by simp) ha hb]; exact hs
  · classical
    have d := SimpleGraph.sum_degrees_eq_twice_card_edges (orthGraph x)
    have s : ∀ v ∈ univ, (orthGraph x).degree v = 4 := fun v _ => by
      have a : (orthGraph x).neighborFinset v = univ.filter fun q => Joined v q := by
        ext w; rw [SimpleGraph.mem_neighborFinset, mem_filter]; exact ⟨fun k => ⟨mem_univ _, (h v w).1 k⟩, fun k => (h v w).2 k.2⟩
      exact (SimpleGraph.card_neighborFinset_eq_degree _ v).symm.trans ((congrArg card a).trans (card_joined v))
    have c27 : (univ : Finset Label).card = 27 := by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [sum_congr rfl s, sum_const, c27, smul_eq_mul] at d
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; omega

/-- **Deficiency one is attained**: the sum of all 18 rows is zero. -/
theorem relation : (fun _ => 1 : eighteen → ZMod 2) ∈ relations eighteen ∧ (fun _ => 1 : eighteen → ZMod 2) ≠ 0 := by
  have s : support (fun _ => 1 : eighteen → ZMod 2) = eighteen := by
    ext t; constructor
    · intro h; obtain ⟨s, -, rfl⟩ := mem_image.1 h; exact s.2
    · intro h; exact (mem_support _ ⟨t, h⟩).2 rfl
  refine ⟨LinearMap.mem_ker.2 (funext fun v => ?_), fun k => one_ne_zero (congrFun k ⟨_, U_mem 0⟩)⟩
  rw [← mult_support, s, mult_eighteen]; rfl

/-- **The 27 rays have a colouring.** -/
theorem coloured (x : Label → E) (h : ∀ p q, (orthGraph x).Adj p q ↔ Joined p q) : ¬ IsKS x := fun ks => by
  refine not_ks ks (by simp) (f := id) Function.injective_id fun t ht => ?_
  obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
  rw [image_id]
  rcases mem_union.1 hs with k | k <;> obtain ⟨i, -, rfl⟩ := mem_image.1 k
  · exact ⟨fun p hp q hq pq => (h p q).2 ((clique_U i).1 p hp q hq pq), (clique_U i).2⟩
  · exact ⟨fun p hp q hq pq => (h p q).2 ((clique_W i).1 p hp q hq pq), (clique_W i).2⟩

end EvenBases.Examples
