import ExceptionalBases.Main
import ExceptionalBases.Slots

/-! # Controls: the system of Conway and Kochen meets every condition of `Family` but the last -/

open TriangleRules BowTies BalancedCuts
open Exchange.Examples (vec dot ck z inner_vec ck_isKS)
open scoped InnerProductSpace

namespace ExceptionalBases

open Classical

/-- The 31 rays. -/
noncomputable def kochen : Finset Ray := Finset.univ.image fun i : Fin 31 => point (z i)

theorem z_ne : ∀ i : Fin 31, z i ≠ (0, 0, 0) := by decide +kernel
theorem z_yu : ∀ p ∈ yuList, ∃ i : Fin 31, cross p (z i) = (0, 0, 0) := by decide +kernel
theorem z_old : (Finset.univ.filter fun i : Fin 31 => ¬∃ p ∈ oldList, cross (z i) p = (0, 0, 0)).card ≤ 14 := by decide +kernel

theorem at_z (i : Fin 31) : At (point (z i)) (z i) := at_point fun k => z_ne i (vec_zero.1 k)

theorem point_injective : Function.Injective fun i : Fin 31 => point (z i) := fun i j e => by
  by_contra n
  obtain ⟨c, c0, h⟩ := at_z i
  have e : point (z i) = point (z j) := e
  obtain ⟨d, d0, k⟩ := at_z j
  rw [e, k] at h
  refine ck_isKS.not_parallel i j n (d⁻¹ * c) ?_
  show vec (z j) = (d⁻¹ * c) • vec (z i)
  rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ d0, one_smul]

theorem kochen_isCK : IsCK kochen := ⟨LinearIsometryEquiv.refl ℝ E, fun i => point (z i), point_injective, rfl, fun i => at_z i⟩

theorem kochen_uncol : Uncol kochen := fun ⟨c, hc⟩ => by
  have orth : ∀ i j, Orth ray (point (z i)) (point (z j)) ↔ ⟪ck i, ck j⟫_ℝ = 0 := fun i j => by
    rw [orth_at (at_z i) (at_z j)]
    show _ ↔ ⟪vec (z i), vec (z j)⟫_ℝ = 0
    rw [inner_vec]; exact Int.cast_eq_zero.symm
  have m : ∀ i, point (z i) ∈ kochen := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨u, v, w, -, -, -, o1, o2, o3, n1, n2, n3⟩ := ck_isKS.uncolourable {i | point (z i) ∈ c} fun a ha b hb _ o => BalancedCuts.apart rays hc ha hb ((orth a b).2 o)
  exact (meet hc (m u) (m v) (m w) ⟨(orth u v).2 o1, (orth u w).2 o2, (orth v w).2 o3⟩).elim n1 fun k => k.elim n2 n3

/-- **Only the last condition of `Family` fails**: the exception in both theorems is there. -/
theorem kochen_family : Y ⊆ kochen ∧ kochen.card ≤ 31 ∧ (new kochen).card ≤ 14 ∧ Uncol kochen ∧ IsCK kochen := by
  refine ⟨fun v hv => ?_, kochen_isCK.card.le, ?_, kochen_uncol, kochen_isCK⟩
  · obtain ⟨p, hp, h⟩ := mem_Y.1 hv
    obtain ⟨i, hi⟩ := z_yu p hp
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, (eq_of_cross h (at_z i) hi).symm⟩
  · refine (Finset.card_le_card (t := (Finset.univ.filter fun i : Fin 31 => ¬∃ p ∈ oldList, cross (z i) p = (0, 0, 0)).image fun i => point (z i)) fun v hv => ?_).trans (Finset.card_image_le.trans ?_)
    · obtain ⟨a, b⟩ := mem_new.1 hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 a
      refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, fun ⟨p, hp, e⟩ => b (mem_Z.2 ⟨p, hp, ?_⟩)⟩)
      rw [eq_of_cross (at_z i) (at_old hp) e]
      exact at_old hp
    · convert z_old

end ExceptionalBases
