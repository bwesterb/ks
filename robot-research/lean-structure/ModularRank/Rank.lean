import ModularRank.Density
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Rank over two fields

`Indep.real`: rows that are independent modulo `p` are independent over ℝ (the minor criterion; the proof is that of M401).
`exists_basis`, `card_le_rank`: the rank is the size of the largest independent sublist.  `reduce`: the nonzero terms of a dependence modulo `p`.
-/

open Finset

namespace ModularRank

open EvenBases

variable {V : Type} [DecidableEq V] {T : Finset (Finset V)}

theorem Indep.mono {R : Type*} [AddCommMonoid R] {S : Finset (Finset V)} (h : Indep R T) (sub : S ⊆ T) : Indep R S := fun c hc t ht => by
  classical
  have := h (fun s => if s ∈ S then c s else 0) (fun v => ?_) t (sub ht)
  · rwa [ite_eq_left ht] at this
  · refine Eq.trans ?_ (hc v); unfold rel
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext s; simp only [mem_filter]; exact ⟨fun k => ⟨k.2, k.1.2⟩, fun k => ⟨⟨sub k.1, k.2⟩, k.1⟩⟩

theorem rel_eq {R : Type*} [Semiring R] (c : Finset V → R) (v : V) : rel T c v = ∑ t ∈ T, c t * row R t v := by
  unfold rel row; rw [sum_filter]; exact sum_congr rfl fun t _ => by split_ifs <;> simp

theorem indep_iff {R : Type*} [Ring R] : Indep R T ↔ LinearIndepOn R (row R) (T : Set (Finset V)) := by
  rw [linearIndepOn_finset_iff]
  refine forall_congr' fun c => ?_
  have : (∀ v, rel T c v = 0) ↔ ∑ t ∈ T, c t • row R t = 0 := by
    rw [funext_iff]; refine forall_congr' fun v => ?_
    rw [rel_eq, Finset.sum_apply]; rfl
  rw [this]

theorem card_le_rank {R : Type*} [Field R] {S : Finset (Finset V)} (sub : S ⊆ T) (h : Indep R S) : S.card ≤ rowRank R T := by
  have i := indep_iff.1 h
  have fin : (row R '' (T : Set (Finset V))).Finite := T.finite_toSet.image _
  have : FiniteDimensional R (Submodule.span R (row R '' (T : Set (Finset V)))) := FiniteDimensional.span_of_finite R fin
  have e : Module.finrank R (Submodule.span R (row R '' (S : Set (Finset V)))) = S.card := by
    have := finrank_span_eq_card (R := R) i.linearIndependent
    rw [Set.image_eq_range]
    exact this.trans (by simp)
  rw [← e]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (by exact_mod_cast sub)))

theorem exists_basis (R : Type*) [Field R] (T : Finset (Finset V)) : ∃ S ⊆ T, Indep R S ∧ S.card = rowRank R T := by
  classical
  obtain ⟨S, sub, -, sp, i⟩ := exists_linearIndepOn_extension (K := R) (v := row R) (s := ∅) (t := (T : Set (Finset V))) (linearIndepOn_empty _ _) (Set.empty_subset _)
  have fS : S.Finite := T.finite_toSet.subset sub
  obtain ⟨S, rfl⟩ := fS.exists_finset_coe
  have hS : Indep R S := indep_iff.2 i
  have hT : S ⊆ T := by exact_mod_cast sub
  refine ⟨S, hT, hS, le_antisymm (card_le_rank hT hS) ?_⟩
  have fin : (row R '' (S : Set (Finset V))).Finite := S.finite_toSet.image _
  have : FiniteDimensional R (Submodule.span R (row R '' (S : Set (Finset V)))) := FiniteDimensional.span_of_finite R fin
  have le := Submodule.finrank_mono (Submodule.span_le.2 sp)
  have := finrank_span_finset_le_card (R := R) (S.image (row R))
  rw [coe_image] at this
  exact le.trans (this.trans card_image_le)

section
variable {R Q : Type*} [Fintype R] [Fintype Q] {p : ℕ} [Fact p.Prime]

open Matrix in
/-- No kernel modulo `p`: no real kernel (as in M401, `PathSigns.zero_of_injective`). -/
theorem zero_of_injective (C : Matrix R Q ℤ) (h : ∀ u : Q → ZMod p, C.map (Int.cast : ℤ → ZMod p) *ᵥ u = 0 → u = 0) (l : Q → ℝ)
    (hl : C.map (Int.cast : ℤ → ℝ) *ᵥ l = 0) : l = 0 := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : Matrix Q R (ZMod p), L * C.map (Int.cast : ℤ → ZMod p) = 1 := by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' (C.map (Int.cast : ℤ → ZMod p)))
      (LinearMap.ker_eq_bot'.2 fun u hu => h u (by simpa using hu))
    refine ⟨LinearMap.toMatrix' g, ?_⟩
    have := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  let L' : Matrix Q R ℤ := L.map fun z => (z.val : ℤ)
  have e : L'.map (Int.cast : ℤ → ZMod p) = L := by ext i j; simp [L']
  have d : ((L' * C).det : ZMod p) = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det (L' * C)
    simp only [Int.coe_castRingHom] at this
    rw [this, show (Int.castRingHom (ZMod p)).mapMatrix (L' * C) = L'.map (Int.cast : ℤ → ZMod p) * C.map (Int.cast : ℤ → ZMod p) from Matrix.map_mul, e, hL, det_one]
  have d0 : (L' * C).det ≠ 0 := fun z => by rw [z] at d; simp at d
  have d1 : ((L' * C).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    have := (Int.castRingHom ℝ).map_det (L' * C)
    simp only [Int.coe_castRingHom] at this
    rw [show (L' * C).map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix (L' * C) from rfl, ← this]; exact_mod_cast d0
  refine Matrix.eq_zero_of_mulVec_eq_zero d1 ?_
  rw [show (L' * C).map (Int.cast : ℤ → ℝ) = L'.map (Int.cast : ℤ → ℝ) * C.map (Int.cast : ℤ → ℝ) from Matrix.map_mul (f := Int.castRingHom ℝ), ← mulVec_mulVec, hl, mulVec_zero]
end

theorem rel_attach {R : Type*} [CommRing R] (u : T → R) (v : V) : rel T (fun s => if hs : s ∈ T then u ⟨s, hs⟩ else 0) v = ∑ s : T, (if v ∈ s.1 then 1 else 0) * u s := by
  rw [rel, sum_filter, ← sum_coe_sort T]
  refine sum_congr rfl fun s _ => ?_
  simp only [s.2, dite_true]; split_ifs <;> simp

/-- **Independent modulo `p`: independent over ℝ.** -/
theorem Indep.real {p : ℕ} [Fact p.Prime] (h : Indep (ZMod p) T) : Indep ℝ T := by
  intro c hc t ht
  let C : Matrix (used T) T ℤ := fun v s => if v.1 ∈ s.1 then 1 else 0
  have := zero_of_injective (p := p) C (fun u hu => ?_) (fun s => c s.1) ?_
  · exact congrFun this ⟨t, ht⟩
  · have k := h (fun s => if hs : s ∈ T then u ⟨s, hs⟩ else 0) fun v => by
      by_cases hv : v ∈ used T
      · rw [rel_attach]; refine Eq.trans ?_ (congrFun hu ⟨v, hv⟩)
        change _ = ∑ s : T, (((if v ∈ s.1 then 1 else 0 : ℤ)) : ZMod p) * u s
        exact sum_congr rfl fun s _ => by split_ifs <;> simp
      · exact rel_unused _ hv
    ext s
    have := k s.1 s.2
    simp only [s.2, dite_true] at this; exact this
  · ext v
    have := hc v.1
    rw [rel, sum_filter, ← sum_coe_sort T] at this
    refine Eq.trans ?_ this
    change ∑ s : T, (((if v.1 ∈ s.1 then 1 else 0 : ℤ)) : ℝ) * c s.1 = _
    exact sum_congr rfl fun s _ => by split_ifs <;> simp

/-- The nonzero terms of a dependence. -/
theorem reduce {R : Type*} [AddCommMonoid R] (h : ¬Indep R T) : ∃ S ⊆ T, S.Nonempty ∧ ∃ c : Finset V → R, (∀ t ∈ S, c t ≠ 0) ∧ ∀ v, rel S c v = 0 := by
  classical
  unfold Indep at h
  push Not at h
  obtain ⟨c, hc, t, ht, c0⟩ := h
  refine ⟨T.filter fun t => c t ≠ 0, filter_subset _ _, ⟨t, mem_filter.2 ⟨ht, c0⟩⟩, c, fun s hs => (mem_filter.1 hs).2, fun v => ?_⟩
  refine Eq.trans ?_ (hc v)
  rw [rel, rel, filter_comm, sum_filter_ne_zero]

/-- A ray of a dependence without zero terms is in at least two bases. -/
theorem two_le {R : Type*} [AddCommMonoid R] {c : Finset V → R} (c0 : ∀ t ∈ T, c t ≠ 0) (hc : ∀ v, rel T c v = 0) : ∀ v ∈ used T, 2 ≤ mult T v := fun v hv => by
  have := mult_pos.1 hv
  by_contra k
  obtain ⟨t, ht⟩ := card_eq_one.1 (by unfold mult at *; omega : (T.filter fun t => v ∈ t).card = 1)
  have := hc v
  rw [rel, ht, sum_singleton] at this
  exact c0 t (mem_filter.1 (ht ▸ mem_singleton_self t)).1 this

end ModularRank
