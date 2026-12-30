import RigidCorner.Statement

/-! # The combinatorial part: which extra pairs there are between `X` and `Y`, `Z` -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace RigidCorner

variable {V : Type} {x : V → E} {X Y Z : Fin 5 → V}

instance (ρ) : Decidable (Renumbers ρ) := by unfold Renumbers; infer_instance

lemma mem_extra {P Q : Fin 5 → V} {i j} : (i, j) ∈ extraPairs x P Q ↔ Extra x (P i) (Q j) := by
  simp [extraPairs]

lemma Extra.symm {v w : V} (h : Extra x v w) : Extra x w v :=
  ⟨h.1.symm, fun ⟨u, a, b⟩ => h.2 ⟨u, b, a⟩⟩

lemma mate_orth {W : Fin 5 → V} (hW : IsBowTie x W) {i j : Fin 5} (hij : i ≠ j)
    (h : i = 0 ∨ j = 0 ∨ j = mate i) : Orth x (W i) (W j) := by
  have : ∀ i j : Fin 5, i ≠ j → (i = 0 ∨ j = 0 ∨ j = mate i) → ∃ k, InHalf k i ∧ InHalf k j := by
    decide
  obtain ⟨k, a, b⟩ := this i j hij h
  exact hW.orth a b hij

lemma bowtie_of {W : Fin 5 → V} (hinj : Function.Injective W)
    (h : ∀ i j, i ≠ j → (i = 0 ∨ j = 0 ∨ j = mate i) → Orth x (W i) (W j)) : IsBowTie x W := by
  refine ⟨hinj, ?_, ?_⟩ <;> intro i j hij <;> fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact h _ _ (by decide) (by decide)

lemma renumber_bowtie {W : Fin 5 → V} (hW : IsBowTie x W) {ρ : Equiv.Perm (Fin 5)}
    (hρ : Renumbers ρ) : IsBowTie x (W ∘ ρ) := by
  refine bowtie_of (hW.different.comp ρ.injective) fun i j hij h => ?_
  refine mate_orth hW (ρ.injective.ne hij) ?_
  rcases h with rfl | rfl | rfl
  · exact .inl hρ.1
  · exact .inr (.inl hρ.1)
  · exact .inr (.inr (hρ.2 _))

lemma apart_comp {P Q : Fin 5 → V} (h : Apart P Q) (ρ σ : Equiv.Perm (Fin 5)) :
    Apart (P ∘ ρ) (Q ∘ σ) := fun _ _ => h _ _

lemma apart_symm {P Q : Fin 5 → V} (h : Apart P Q) : Apart Q P := fun i j => (h j i).symm

lemma row_unique (hx : IsRays x) {P Q : Fin 5 → V} (hQ : IsBowTie x Q) (h : Apart P Q)
    {i j j' : Fin 5} (a : Orth x (P i) (Q j)) (b : Orth x (P i) (Q j')) : j = j' :=
  ray_bowtie_unique hx hQ (fun j => h i j) a b

lemma extraPairs_comp (P Q : Fin 5 → V) (ρ σ : Equiv.Perm (Fin 5)) (e : Fin 5 × Fin 5) :
    e ∈ extraPairs x (P ∘ ρ) (Q ∘ σ) ↔ (ρ.prodCongr σ) e ∈ extraPairs x P Q := by
  obtain ⟨i, j⟩ := e; simp [extraPairs]

lemma card_comp (P Q : Fin 5 → V) (ρ σ : Equiv.Perm (Fin 5)) :
    (extraPairs x (P ∘ ρ) (Q ∘ σ)).card = (extraPairs x P Q).card :=
  Finset.card_equiv (ρ.prodCongr σ) (extraPairs_comp P Q ρ σ)

/-- The argument for two bow-ties: with an arrow `Y → X` to `X 1` the two other pairs start at
`X 3` and `X 4` and go to different bases of `Y`. -/
lemma two_wings (hx : IsRays x) (hX : IsBowTie x X) (hY : IsBowTie x Y) (hXY : Apart X Y)
    (h1 : Extra x (Y 0) (X 1)) (h3 : 3 ≤ (extraPairs x X Y).card) :
    ∃ σ, Renumbers σ ∧ Extra x (X 3) (Y (σ 1)) ∧ Extra x (X 4) (Y (σ 3)) ∧
      extraPairs x X Y = {(1, 0), (3, σ 1), (4, σ 3)} := by
  have hh : ∀ i, ∃ k, InHalf k i := exists_half
  have only : ∀ i j, Extra x (X i) (Y j) → (i = 1 ∧ j = 0) ∨ ((i = 3 ∨ i = 4) ∧ j ≠ 0) := by
    intro i j h
    by_cases hj : j = 0
    · subst hj
      exact .inl ⟨row_unique hx hX (apart_symm hXY) h.1.symm h1.1, rfl⟩
    · refine .inr ⟨?_, hj⟩
      by_contra hi
      obtain ⟨l, hl⟩ := hh j
      have hi' : InHalf 0 i := by
        revert hi; clear * -; revert i; decide
      exact hj (half_half_unique hx hX hY hXY hi' (by decide : InHalf 0 1) hl (.inl rfl) h.1
        h1.1.symm).2
  have h3' : ∃ j, Extra x (X 3) (Y j) := by
    by_contra! H
    have : extraPairs x X Y ⊆ ((Finset.univ.filter fun j => Extra x (X 4) (Y j)).image fun j => ((4 : Fin 5), j)) ∪ {(1, 0)} := by
      rintro ⟨i, j⟩ h
      rw [mem_extra] at h
      rcases only i j h with ⟨rfl, rfl⟩ | ⟨rfl | rfl, -⟩
      · simp
      · exact absurd h (H j)
      · simp [h]
    have c1 : (Finset.univ.filter fun j => Extra x (X 4) (Y j)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact row_unique hx hY hXY ha.1 hb.1
    have := Finset.card_le_card this
    have c2 := Finset.card_union_le ((Finset.univ.filter fun j => Extra x (X 4) (Y j)).image fun j => ((4 : Fin 5), j)) {(1, 0)}
    have c3 := (Finset.card_image_le (s := Finset.univ.filter fun j => Extra x (X 4) (Y j)) (f := fun j => ((4 : Fin 5), j)))
    simp only [Finset.card_singleton] at c2
    omega
  have h4' : ∃ j, Extra x (X 4) (Y j) := by
    by_contra! H
    have : extraPairs x X Y ⊆ ((Finset.univ.filter fun j => Extra x (X 3) (Y j)).image fun j => ((3 : Fin 5), j)) ∪ {(1, 0)} := by
      rintro ⟨i, j⟩ h
      rw [mem_extra] at h
      rcases only i j h with ⟨rfl, rfl⟩ | ⟨rfl | rfl, -⟩
      · simp
      · simp [h]
      · exact absurd h (H j)
    have c1 : (Finset.univ.filter fun j => Extra x (X 3) (Y j)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact row_unique hx hY hXY ha.1 hb.1
    have := Finset.card_le_card this
    have c2 := Finset.card_union_le ((Finset.univ.filter fun j => Extra x (X 3) (Y j)).image fun j => ((3 : Fin 5), j)) {(1, 0)}
    have c3 := (Finset.card_image_le (s := Finset.univ.filter fun j => Extra x (X 3) (Y j)) (f := fun j => ((3 : Fin 5), j)))
    simp only [Finset.card_singleton] at c2
    omega
  obtain ⟨j, hj⟩ := h3'
  obtain ⟨j', hj'⟩ := h4'
  have j0 : j ≠ 0 := by rcases only _ _ hj with ⟨h, -⟩ | ⟨-, h⟩; exacts [absurd h (by decide), h]
  have j0' : j' ≠ 0 := by rcases only _ _ hj' with ⟨h, -⟩ | ⟨-, h⟩; exacts [absurd h (by decide), h]
  have hd : ¬∃ l, InHalf l j ∧ InHalf l j' := by
    rintro ⟨l, a, b⟩
    exact absurd (half_half_unique hx hX hY hXY (by decide : InHalf 1 3) (by decide : InHalf 1 4)
      a b hj.1 hj'.1).1 (by decide)
  have : ∀ j j' : Fin 5, j ≠ 0 → j' ≠ 0 → (¬∃ l, InHalf l j ∧ InHalf l j') →
      ∃ σ, Renumbers σ ∧ σ 1 = j ∧ σ 3 = j' := by decide +kernel
  obtain ⟨σ, hσ, rfl, rfl⟩ := this j j' j0 j0' hd
  refine ⟨σ, hσ, hj, hj', ?_⟩
  ext ⟨i, k⟩
  rw [mem_extra]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro h
    rcases only i k h with ⟨rfl, rfl⟩ | ⟨rfl | rfl, -⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, row_unique hx hY hXY h.1 hj.1⟩)
    · exact .inr (.inr ⟨rfl, row_unique hx hY hXY h.1 hj'.1⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h1.symm, hj, hj']

/-- A corner with the numbering of the text: `X = x a b c d`, `Y = y U U' V V'`,
`Z = z P P' Q Q'`. -/
structure Labelled (x : V → E) (X Y Z : Fin 5 → V) : Prop where
  rays : IsRays x
  bX : IsBowTie x X
  bY : IsBowTie x Y
  bZ : IsBowTie x Z
  aXY : Apart X Y
  aXZ : Apart X Z
  aYZ : Apart Y Z
  ya : Extra x (Y 0) (X 1)
  zc : Extra x (Z 0) (X 3)
  cU : Extra x (X 3) (Y 1)
  dV : Extra x (X 4) (Y 3)
  aP : Extra x (X 1) (Z 1)
  bQ : Extra x (X 2) (Z 3)
  setXY : extraPairs x X Y = {(1, 0), (3, 1), (4, 3)}
  setXZ : extraPairs x X Z = {(3, 0), (1, 1), (2, 3)}

theorem Corner.labelled (H : Corner x X Y Z) : ∃ ρ σ τ : Equiv.Perm (Fin 5),
    Renumbers ρ ∧ Renumbers σ ∧ Renumbers τ ∧ Labelled x (X ∘ ρ) (Y ∘ σ) (Z ∘ τ) := by
  obtain ⟨i, j, i0, j0, ji, jm, hi, hj⟩ := H.arrows
  have : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → j ≠ i → j ≠ mate i → ∃ σ, Renumbers σ ∧ σ 1 = i ∧ σ 3 = j := by
    decide +kernel
  obtain ⟨ρ, hρ, rfl, rfl⟩ := this i j i0 j0 ji jm
  have hsw : ∃ π : Equiv.Perm (Fin 5), Renumbers π ∧ π 1 = 3 ∧ π 3 = 1 ∧ π 4 = 2 := by decide +kernel
  obtain ⟨π, hπ, p1, p3, p4⟩ := hsw
  have bX := renumber_bowtie H.bowtieX hρ
  obtain ⟨σ, hσ, a1, a2, a3⟩ := two_wings (X := X ∘ ρ) H.rays bX H.bowtieY
    (apart_comp H.apartXY ρ 1) hi (by
      have := card_comp (x := x) X Y ρ 1
      rw [Equiv.Perm.coe_one, Function.comp_id] at this
      rw [this, H.threeXY])
  obtain ⟨τ, hτ, b1, b2, b3⟩ := two_wings (X := (X ∘ ρ) ∘ π) H.rays (renumber_bowtie bX hπ) H.bowtieZ
    (fun i j => H.apartXZ _ j) (by simpa [p1] using hj) (by
      have := card_comp (x := x) (X ∘ ρ) Z π 1
      have h2 := card_comp (x := x) X Z ρ 1
      rw [Equiv.Perm.coe_one, Function.comp_id] at this h2
      rw [this, h2, H.threeXZ])
  refine ⟨ρ, σ, τ, hρ, hσ, hτ, H.rays, bX, renumber_bowtie H.bowtieY hσ, renumber_bowtie H.bowtieZ hτ,
    apart_comp H.apartXY _ _, apart_comp H.apartXZ _ _, apart_comp H.apartYZ _ _,
    by simpa [hσ.1] using hi, by simpa [hτ.1] using hj, a1, a2, by simpa [p3] using b1,
    by simpa [p4] using b2, ?_, ?_⟩
  · ext ⟨i, j⟩
    have := extraPairs_comp (x := x) (X ∘ ρ) Y 1 σ (i, j)
    rw [Equiv.Perm.coe_one, Function.comp_id] at this
    rw [this, a3]
    have h0 := hσ.1
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.Perm.coe_one, id, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, σ.injective.eq_iff]
    conv_lhs => rw [← h0]
    simp only [σ.injective.eq_iff]
  · ext ⟨i, j⟩
    have := extraPairs_comp (x := x) ((X ∘ ρ) ∘ π) Z π⁻¹ τ (i, j)
    have e : ((X ∘ ρ) ∘ π) ∘ ⇑π⁻¹ = X ∘ ρ := by ext k; simp
    rw [e] at this
    rw [this, b3]
    have h0 := hτ.1
    have t0 : τ j = 0 ↔ j = 0 := by
      conv_lhs => rw [← h0]
      exact τ.injective.eq_iff
    have q1 : π⁻¹ i = 1 ↔ i = 3 := by rw [Equiv.Perm.inv_eq_iff_eq, p1]
    have q3 : π⁻¹ i = 3 ↔ i = 1 := by rw [Equiv.Perm.inv_eq_iff_eq, p3]
    have q4 : π⁻¹ i = 4 ↔ i = 2 := by rw [Equiv.Perm.inv_eq_iff_eq, p4]
    simp only [Equiv.prodCongr_apply, Prod.map, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, t0, q1, q3, q4, τ.injective.eq_iff]

end RigidCorner
