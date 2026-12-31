import PathSigns.Autos
import Mathlib.FieldTheory.Finiteness

/-!
# Section 2: the number of normalised solutions is a power of two

`Kernel G`: the solutions of the homogeneous system on the wedges (the kernel of `A`; its dimension
is `m - rank A`).  `card_normal`: if the system is consistent, there are exactly `2 ^ h` normalised
solutions, `h = dim (Kernel G) - n`.  With it section 5 has the bounds of the text.
-/

namespace PathSigns

open TriangleRules

variable {V : Type*} {G : SimpleGraph V}

/-- The equations without their constants, for signs of wedges that are 0 off the wedges. -/
def Kernel (G : SimpleGraph V) : Submodule (ZMod 2) (V → V → V → ZMod 2) where
  carrier := {w | (∃ d : V → V → ZMod 2, (∀ p q, d p q = d q p) ∧ (∀ p, d p p = 0) ∧
      ∀ p a b q, Walk G p a b q → d p q = w a p b + w b a q) ∧
    (∀ x a b, G.Adj x a → G.Adj x b → a ≠ b → w x b a = w x a b) ∧
    ∀ x a b, ¬(G.Adj x a ∧ G.Adj x b ∧ a ≠ b) → w x a b = 0}
  zero_mem' := ⟨⟨0, by simp, by simp, by simp⟩, by simp, by simp⟩
  add_mem' := by
    rintro w w' ⟨⟨d, h1, h2, h3⟩, h4, h5⟩ ⟨⟨d', h1', h2', h3'⟩, h4', h5'⟩
    refine ⟨⟨d + d', fun p q => ?_, fun p => ?_, fun p a b q W => ?_⟩, fun x a b xa xb ab => ?_, fun x a b n => ?_⟩
    · simp only [Pi.add_apply]; rw [h1, h1']
    · simp only [Pi.add_apply]; rw [h2, h2', add_zero]
    · simp only [Pi.add_apply]; rw [h3 _ _ _ _ W, h3' _ _ _ _ W]; ring
    · simp only [Pi.add_apply]; rw [h4 _ _ _ xa xb ab, h4' _ _ _ xa xb ab]
    · simp only [Pi.add_apply]; rw [h5 _ _ _ n, h5' _ _ _ n, add_zero]
  smul_mem' := by
    rintro c w ⟨⟨d, h1, h2, h3⟩, h4, h5⟩
    refine ⟨⟨c • d, fun p q => ?_, fun p => ?_, fun p a b q W => ?_⟩, fun x a b xa xb ab => ?_, fun x a b n => ?_⟩
    · simp only [Pi.smul_apply]; rw [h1]
    · simp only [Pi.smul_apply]; rw [h2, smul_zero]
    · simp only [Pi.smul_apply]; rw [h3 _ _ _ _ W, smul_add]
    · simp only [Pi.smul_apply]; rw [h4 _ _ _ xa xb ab]
    · simp only [Pi.smul_apply]; rw [h5 _ _ _ n, smul_zero]

/-- The solutions are a translate of the kernel. -/
theorem add_mem_kernel {w w' : V → V → V → ZMod 2} (h : w ∈ Solutions G) : w' ∈ Solutions G ↔ w + w' ∈ Kernel G := by
  obtain ⟨⟨d, S⟩, o⟩ := h
  have c1 : ∀ r s t : ZMod 2, r + (s + t) = s + (r + t) := by decide
  constructor
  · rintro ⟨⟨d', S'⟩, o'⟩
    refine ⟨⟨d + d', fun p q => ?_, fun p => ?_, fun p a b q W => ?_⟩, fun x a b xa xb ab => ?_, fun x a b n => ?_⟩
    · simp only [Pi.add_apply]; rw [S.symm, S'.symm]
    · simp only [Pi.add_apply]; rw [S.closed, S'.closed, add_zero]
    · simp only [Pi.add_apply]; rw [S.path _ _ _ _ W, S'.path _ _ _ _ W]; ring
    · simp only [Pi.add_apply]; rw [S.reverse _ _ _ xa xb ab, S'.reverse _ _ _ xa xb ab]
      generalize w x a b = r; generalize w' x a b = s; revert r s; decide
    · simp only [Pi.add_apply]; rw [o _ _ _ n, o' _ _ _ n, add_zero]
  · rintro ⟨⟨e, h1, h2, h3⟩, h4, h5⟩
    refine ⟨⟨d + e, fun x a b xa xb ab => ?_, fun p q => ?_, fun p => ?_, fun p a b q W => ?_⟩, fun x a b n => ?_⟩
    · have := h4 _ _ _ xa xb ab
      simp only [Pi.add_apply] at this
      rw [S.reverse _ _ _ xa xb ab] at this
      revert this
      generalize w x a b = r; generalize w' x a b = s; generalize w' x b a = t; revert r s t; decide
    · simp only [Pi.add_apply]; rw [S.symm, h1]
    · simp only [Pi.add_apply]; rw [S.closed, h2, add_zero]
    · have := h3 _ _ _ _ W
      simp only [Pi.add_apply] at this ⊢
      rw [S.path _ _ _ _ W, this]
      generalize w a p b = r; generalize w b a q = s; generalize w' a p b = t; generalize w' b a q = u
      revert r s t u; decide
    · have := h5 _ _ _ n
      simp only [Pi.add_apply] at this
      rwa [o _ _ _ n, zero_add] at this

/-- The number `h` of the text. -/
noncomputable def hNumber (G : SimpleGraph V) [Fintype V] : ℕ := Module.finrank (ZMod 2) (Kernel G) - Fintype.card V

variable [Fintype V] {i j k : V → V}

theorem card_solutions_kernel {w : V → V → V → ZMod 2} (h : w ∈ Solutions G) :
    Nat.card (Solutions G) = 2 ^ Module.finrank (ZMod 2) (Kernel G) := by
  have inv : ∀ u : V → V → V → ZMod 2, w + (w + u) = u := fun u => by
    funext x a b; simp only [Pi.add_apply]; rw [← add_assoc, two, zero_add]
  let e : Solutions G ≃ Kernel G :=
    { toFun := fun u => ⟨w + u.1, (add_mem_kernel h).1 u.2⟩
      invFun := fun u => ⟨w + u.1, (add_mem_kernel h).2 (by rw [inv]; exact u.2)⟩
      left_inv := fun u => Subtype.ext (inv u.1)
      right_inv := fun u => Subtype.ext (inv u.1) }
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- **Section 2**: a consistent system has exactly `2 ^ h` normalised solutions, and `h ≥ 0`. -/
theorem card_normal [DecidableEq V] (T : Three G i j k) {w : V → V → V → ZMod 2} (h : w ∈ Solutions G) :
    Nat.card (Normal G i j k) = 2 ^ hNumber G ∧ Fintype.card V ≤ Module.finrank (ZMod 2) (Kernel G) := by
  have a := card_solutions T
  rw [card_solutions_kernel h] at a
  have le : Fintype.card V ≤ Module.finrank (ZMod 2) (Kernel G) :=
    (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).1 ⟨_, a⟩
  refine ⟨?_, le⟩
  have : 2 ^ Module.finrank (ZMod 2) (Kernel G) = 2 ^ Fintype.card V * 2 ^ hNumber G := by
    rw [← pow_add]; congr 1; unfold hNumber; omega
  rw [this] at a
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) a).symm

open Classical in
/-- The signs of a placement, on the wedges. -/
theorem placement_solution {y : V → E} (hy : UnitRays G y) : ∃ w, w ∈ Solutions G := by
  have S := moved_system hy (RelIso.refl _)
  refine ⟨reO G 0 (moved y (RelIso.refl _ : G ≃g G)), ⟨_, fun x a b xa xb ab => ?_, S.symm, S.closed, fun p a b q W => ?_⟩, fun x a b n => ite_eq_right n⟩
  · rw [reO_on _ _ ⟨xb, xa, ab.symm⟩, reO_on _ _ ⟨xa, xb, ab⟩]; unfold reW; rw [S.reverse _ _ _ xa xb ab]; simp
  · rw [S.path _ _ _ _ W, reO_on _ _ ⟨W.pa.symm, W.ab, W.pb⟩, reO_on _ _ ⟨W.ab.symm, W.bq, W.aq⟩]; unfold reW; simp

/-- **Section 5**: `4 · 2 ^ h` for an ordered edge, `8 |E| · 2 ^ h` in all. -/
theorem automorphism_bounds {x₀ : V → E} (hx : IsEmbedding G x₀) (con : G.Connected) (T : Three G i j k) :
    (∀ x a, G.Adj x a → Nat.card {g : G ≃g G // g x = x ∧ g a = a} ≤ 4 * 2 ^ hNumber G) ∧
      Nat.card (G ≃g G) ≤ 8 * Nat.card G.edgeSet * 2 ^ hNumber G := by
  classical
  obtain ⟨y, hy⟩ := exists_unit hx
  obtain ⟨w, hw⟩ := placement_solution hy
  rw [← (card_normal T hw).1]
  exact ⟨fun x a xa => card_edge_stabiliser hy con T xa, card_automorphisms hy con T⟩

end PathSigns
