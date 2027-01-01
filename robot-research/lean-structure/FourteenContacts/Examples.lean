import FourteenContacts.Main

/-!
# Controls for 056bp45

READ THIS.  `example_fourteen`: a figure exists: 23 rays with integer coordinates, `J = 31`, at most 25 on every eight, `E = 14`; free pairs `(0,2,1), (0,1,-2)`; `(0,1,2), (0,2,-1)`; `(0,3,1), (0,1,-3)`.  The coordinates are checked by the kernel.
`seventeen`: the fixed rays are the thirteen of Yu and Oh and the four further ones.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks

namespace FourteenContacts

/-- The rays by number, as in `cc`. -/
def Zs : Fin 23 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![0, 1, -1], ![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![2, 1, -1], ![1, -1, 1], ![2, -1, 1], ![1, 1, -1], ![2, 1, 1], ![1, -1, -1], ![2, -1, -1], ![1, 1, 1],
    ![0, 2, 1], ![0, 1, -2], ![0, 1, 2], ![0, 2, -1], ![0, 3, 1], ![0, 1, -3]]
def es : Fin 9 → Fin 3 → Fin 23 := ![![1, 5, 6], ![2, 7, 8], ![3, 9, 10], ![3, 11, 12], ![4, 13, 14], ![4, 15, 16], ![0, 17, 18], ![0, 19, 20], ![0, 21, 22]]

theorem z_zero : ∀ v, ∃ k, Zs v k ≠ 0 := by decide +kernel
theorem z_apart : ∀ v w, v ≠ w → ∃ k l, Zs w k * Zs v l ≠ Zs w l * Zs v k := by decide +kernel
theorem z_base : ∀ i a b, a ≠ b → Zs (es i a) 0 * Zs (es i b) 0 + Zs (es i a) 1 * Zs (es i b) 1 + Zs (es i a) 2 * Zs (es i b) 2 = 0 := by decide +kernel
theorem z_inj : ∀ i a b, es i a = es i b → a = b := by decide +kernel
theorem z_different : ∀ i j, i ≠ j → ∃ a, ∀ b, es j b ≠ es i a := by decide +kernel
theorem z_lines : ∀ (i : Fin 6) a, Zs (es (Fin.castLE (by decide) i) a) = lines i a := by decide +kernel
theorem z_axis : ∀ i : Fin 3, Zs (es (Fin.natAdd 6 i) 0) = ![1, 0, 0] := by decide +kernel
theorem z_free : ∀ i : Fin 3, ∀ a, ∀ z ∈ ([![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![0, 1, -1]] : List (Fin 3 → ℤ)), ∃ k l, Zs (es (Fin.natAdd 6 i) a) k * z l ≠ Zs (es (Fin.natAdd 6 i) a) l * z k := by decide +kernel

/-- The seventeen fixed rays of `lines` and the axis: thirteen and four. -/
theorem seventeen : (∀ z ∈ yuOh ++ four, ∃ v : Fin 17, Zs (Fin.castLE (by decide) v) = z ∨ Zs (Fin.castLE (by decide) v) = -z) ∧ ∀ v : Fin 17, ∃ z ∈ yuOh ++ four, Zs (Fin.castLE (by decide) v) = z ∨ Zs (Fin.castLE (by decide) v) = -z := by decide +kernel

/-- **The example with `E = 14`.** -/
theorem example_fourteen : ∃ (x : Fin 23 → E) (e : Fin 9 → Fin 3 → Fin 23), Extreme x e ∧ (contacts x e).card = 14 := by
  let f : Fin 3 → E := EuclideanSpace.basisFun (Fin 3) ℝ
  have F : Orthonormal ℝ f := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
  have I := frame_of F
  have co := along_co I
  have cross : ∀ {z w : Fin 3 → ℤ} {r : ℝ}, along f z = r • along f w → ∀ k l, z k * w l = z l * w k := fun {z w r} h k l => by
    have c : ∀ k, (z k : ℝ) = r * w k := fun k => by rw [← co z, h, real_inner_smul_left, co]
    have : (z k : ℝ) * w l = z l * w k := by rw [c k, c l]; ring
    exact_mod_cast this
  let x : Fin 23 → E := fun v => along f (Zs v)
  have B : Bases x es :=
    { rays := ⟨fun v h => by
          obtain ⟨k, hk⟩ := z_zero v
          have := co (Zs v) k
          rw [show along f (Zs v) = 0 from h, inner_zero_left] at this; exact hk (by exact_mod_cast this.symm), fun v w ne r h => by
          obtain ⟨k, l, hk⟩ := z_apart v w ne; exact hk (cross h k l)⟩
      inj := fun i a b h => z_inj i a b h
      base := fun i a b ab => by
        show ⟪along f _, along f _⟫_ℝ = 0
        rw [I.inner, co, co, co, co, co, co]; exact_mod_cast z_base i a b ab
      different := fun i j k => by
        by_contra ij
        obtain ⟨a, ha⟩ := z_different i j ij
        have : es i a ∈ StrongLinks.setOf es j := k ▸ StrongLinks.mem_setOf.2 ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := StrongLinks.mem_setOf.1 this; exact ha b hb }
  refine ⟨x, es, every_figure_ok _ x es f 1 B ⟨F, fun i => ⟨1, fun a => ⟨1, ?_⟩⟩, fun i => ⟨0, 1, ?_⟩⟩ fun i a z hz r h => ?_⟩
  · rw [one_smul, ← z_lines]; rfl
  · rw [one_smul, axis_along f, ← z_axis i]; rfl
  · obtain ⟨k, l, hk⟩ := z_free i a z hz; exact hk (cross h k l)

end FourteenContacts
