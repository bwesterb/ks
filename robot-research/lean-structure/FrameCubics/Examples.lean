import FrameCubics.Systems
import Exchange.Examples

/-!
# Controls

* `ck_fullRank`: the 31 rays of Conway and Kochen meet the hypotheses of `repeated_basis`; their
  bases have full rank, without the colouring statement.
* `zero_cubic`: the colouring statement is false for the cubic 0.
* `one_basis`: full rank is false for a colourable family.
* `zonal_example`: nonzero zonal harmonic cubics exist.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open Exchange.Examples (ck ck_orth ck_isKS z dot)

namespace FrameCubics.Examples

theorem ck_mem {a b c : Fin 31} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : dot (z a) (z b) = 0 ∧ dot (z a) (z c) = 0 ∧ dot (z b) (z c) = 0) : {a, b, c} ∈ allBases ck := by
  obtain ⟨h1, h2, h3⟩ := h
  have o1 := ck_orth.2 h1
  have o2 := ck_orth.2 h2
  have o3 := ck_orth.2 h3
  refine ⟨Finset.card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩, ?_⟩
  intro p hp q hq pq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> first
    | exact absurd rfl pq
    | assumption
    | rwa [real_inner_comm]

theorem ck_repeated {a b c p q : Fin 31} (h1 : {a, b, c} ∈ allBases ck) (h2 : {a, p, q} ∈ allBases ck) (pa : p ≠ a)
    (d : p ≠ b ∧ p ≠ c) : Repeated ck (allBases ck) a := by
  refine ⟨_, h1, _, h2, by simp, by simp, p, by simp, pa, fun m hm r => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  exacts [ck_isKS.not_parallel _ _ pa.symm r, ck_isKS.not_parallel _ _ d.1.symm r, ck_isKS.not_parallel _ _ d.2.symm r]

/-- The bases of the 31 rays of Conway and Kochen have full rank. -/
theorem ck_fullRank : FullRank ck (allBases ck) := by
  have t : ({0, 3, 15} : Finset (Fin 31)) ∈ allBases ck := ck_mem (by decide) (by decide) (by decide) (by decide)
  have t1 : ({3, 0, 15} : Finset (Fin 31)) ∈ allBases ck := ck_mem (by decide) (by decide) (by decide) (by decide)
  have t2 : ({15, 0, 3} : Finset (Fin 31)) ∈ allBases ck := ck_mem (by decide) (by decide) (by decide) (by decide)
  refine repeated_basis (ks_family ck_isKS).1 (ks_family ck_isKS).2 t fun v hv => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ck_repeated t (ck_mem (b := 10) (c := 20) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide)
  · exact ck_repeated t1 (ck_mem (b := 14) (c := 16) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide)
  · exact ck_repeated t2 (ck_mem (b := 2) (c := 4) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide)

/-- The cubic 0 has no selection: `C ≠ 0` cannot be left out. -/
theorem zero_cubic : ¬∃ S, IsSelection (fun _ _ _ => 0) S := by
  rintro ⟨S, hS⟩
  exact (ks_family ck_isKS).2 _ (hS.colouring (ks_family ck_isKS).1 fun _ _ _ _ _ _ _ _ _ _ _ => rfl)

/-- One basis has a colouring and not full rank: uncolourability cannot be left out. -/
theorem one_basis {x : Fin 3 → E} : ¬FullRank x {Finset.univ} := by
  rintro ⟨-, b, hb, li⟩
  have := li.injective (a₁ := 0) (a₂ := 1) (by simp only [hb 0 |> Set.mem_singleton_iff.1, hb 1 |> Set.mem_singleton_iff.1])
  exact absurd this (by decide)

/-- A nonzero zonal harmonic cubic. -/
theorem zonal_example : ∃ C, IsCubic C ∧ IsHarmonic C ∧ (∃ a b c, C a b c ≠ 0) ∧ Zonal C (EuclideanSpace.single 2 1) := by
  have e : ∀ s : E, formOf (Pi.single 4 1) s s s = 2 * s 2 ^ 3 - 3 * s 0 ^ 2 * s 2 - 3 * s 1 ^ 2 * s 2 := fun s => by
    have : formOf (Pi.single 4 1) s s s = basic 4 s s s := by simp [formOf, Pi.single_apply]
    rw [this]; simp only [basic, mono]; ring
  refine ⟨_, formOf_cubic (Pi.single 4 1), formOf_harmonic _, ⟨EuclideanSpace.single 2 1, EuclideanSpace.single 2 1,
    EuclideanSpace.single 2 1, by rw [e]; simp⟩, 1, fun s => ?_⟩
  rw [e, ip, ip, ip]
  simp
  ring

end FrameCubics.Examples
