import Mathlib.Algebra.Order.Ring.Cone
import Mathlib.Algebra.Order.Ring.Ordering.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Data.Real.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic

/-! # A real place lifts to an ordering (Baer-Krull, only existence) -/

namespace Specialize

variable {F : Type*} [Field F]

/-- The axioms of a preordering, for a set. -/
structure Pre (P : Set F) : Prop where
  add : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P
  mul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P
  sq : ∀ x, x * x ∈ P
  neg : (-1 : F) ∉ P

theorem Pre.inv {P : Set F} (h : Pre P) {x : F} (hx : x ∈ P) : x⁻¹ ∈ P := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero, ← h0]; exact hx
  · have : x⁻¹ = x * (x⁻¹ * x⁻¹) := by field_simp
    rw [this]; exact h.mul _ hx _ (h.sq _)

/-- Every preordering lies in a total one. -/
theorem Pre.exists_total {T : Set F} (hT : Pre T) : ∃ P, T ⊆ P ∧ Pre P ∧ ∀ x, x ∈ P ∨ -x ∈ P := by
  obtain ⟨P, hTP, hP⟩ := zorn_subset_nonempty {P : Set F | Pre P} (by
    intro c hc hch hne
    have two : ∀ x ∈ ⋃₀ c, ∀ y ∈ ⋃₀ c, ∃ s ∈ c, x ∈ s ∧ y ∈ s := by
      rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩
      rcases hch.total hs ht with h | h
      · exact ⟨t, ht, h hx, hy⟩
      · exact ⟨s, hs, hx, h hy⟩
    obtain ⟨s₀, hs₀⟩ := hne
    refine ⟨⋃₀ c, ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, fun x => ⟨s₀, hs₀, (hc hs₀).sq x⟩, ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs, a, b⟩ := two x hx y hy; exact ⟨s, hs, (hc hs).add _ a _ b⟩
    · obtain ⟨s, hs, a, b⟩ := two x hx y hy; exact ⟨s, hs, (hc hs).mul _ a _ b⟩
    · rintro ⟨s, hs, h⟩; exact (hc hs).neg h) T hT
  have pre : Pre P := hP.1
  refine ⟨P, hTP, pre, fun a => ?_⟩
  by_contra hn
  push Not at hn
  have z : (0 : F) ∈ P := by simpa using pre.sq 0
  have o : (1 : F) ∈ P := by simpa using pre.sq 1
  let P' : Set F := {t | ∃ p ∈ P, ∃ q ∈ P, t = p - a * q}
  have h' : Pre P' := by
    refine ⟨?_, ?_, fun x => ⟨x * x, pre.sq x, 0, z, by ring⟩, ?_⟩
    · rintro _ ⟨p, hp, q, hq, rfl⟩ _ ⟨r, hr, s, hs, rfl⟩
      exact ⟨p + r, pre.add _ hp _ hr, q + s, pre.add _ hq _ hs, by ring⟩
    · rintro _ ⟨p, hp, q, hq, rfl⟩ _ ⟨r, hr, s, hs, rfl⟩
      exact ⟨p * r + a * a * (q * s), pre.add _ (pre.mul _ hp _ hr) _ (pre.mul _ (pre.sq a) _ (pre.mul _ hq _ hs)),
        p * s + q * r, pre.add _ (pre.mul _ hp _ hs) _ (pre.mul _ hq _ hr), by ring⟩
    · rintro ⟨p, hp, q, hq, e⟩
      by_cases q0 : q = 0
      · rw [q0, mul_zero, sub_zero] at e; exact pre.neg (e ▸ hp)
      · apply hn.1
        have : a = (1 + p) * q⁻¹ := by rw [eq_mul_inv_iff_mul_eq₀ q0]; linear_combination e
        rw [this]; exact pre.mul _ (pre.add _ o _ hp) _ (pre.inv hq)
  exact hn.2 (hP.2 h' (fun p hp => ⟨p, hp, 0, z, by ring⟩) ⟨0, z, 1, o, by ring⟩)

/-- A total preordering is the set of nonnegative elements of an ordering of the field. -/
theorem Pre.exists_order {P : Set F} (h : Pre P) (ht : ∀ x, x ∈ P ∨ -x ∈ P) :
    ∃ (_ : LinearOrder F) (_ : IsStrictOrderedRing F), ∀ x : F, 0 ≤ x ↔ x ∈ P := by
  classical
  have as : ∀ x, x ∈ P → -x ∈ P → x = 0 := fun x hx hx' => by
    by_contra h0
    apply h.neg
    have : (-1 : F) = -x * x⁻¹ := by field_simp
    rw [this]; exact h.mul _ hx' _ (h.inv hx)
  have z : (0 : F) ∈ P := by simpa using h.sq 0
  let C : RingCone F :=
    { carrier := P
      add_mem' := fun {a b} ha hb => h.add a ha b hb
      mul_mem' := fun {a b} ha hb => h.mul a ha b hb
      zero_mem' := z
      one_mem' := by simpa using h.sq 1
      eq_zero_of_mem_of_neg_mem' := fun {a} ha hb => as a ha hb }
  let le : LinearOrder F :=
    { le := fun a b => b - a ∈ P
      le_refl := fun a => by change a - a ∈ P; rw [sub_self]; exact z
      le_trans := fun a b c h1 h2 => by
        rw [show c - a = (b - a) + (c - b) by ring]; exact h.add _ h1 _ h2
      le_antisymm := fun a b h1 h2 => by
        have h2' : a - b ∈ P := h2
        exact (sub_eq_zero.1 (as (b - a) h1 (by rw [neg_sub]; exact h2'))).symm
      le_total := fun a b => by
        have := ht (b - a); rw [neg_sub] at this; exact this
      toDecidableLE := Classical.decRel _ }
  have nn : ∀ x : F, 0 ≤ x ↔ x ∈ P := fun x => by change x - 0 ∈ P ↔ _; rw [sub_zero]
  have : IsOrderedAddMonoid F := ⟨fun a b hab c => by
    change (b + c) - (a + c) ∈ P
    rw [add_sub_add_right_eq_sub]; exact hab, fun a b hab c => by
    change (c + b) - (c + a) ∈ P
    rw [add_sub_add_left_eq_sub]; exact hab⟩
  have : ZeroLEOneClass F := ⟨(nn 1).2 (by simpa using h.sq 1)⟩
  exact ⟨le, IsStrictOrderedRing.of_mul_pos fun a b ha hb => lt_of_le_of_ne
    ((nn _).2 (h.mul _ ((nn a).1 ha.le) _ ((nn b).1 hb.le))) (mul_ne_zero ha.ne' hb.ne').symm, nn⟩

/-- **Section 3**: the ordering of a real residue field lifts: there is an ordering of `F` for which every unit of `O` with a positive
residue is positive. -/
theorem lift_order (O : ValuationSubring F) (ρ : IsLocalRing.ResidueField O →+* ℝ) :
    ∃ (_ : LinearOrder F) (_ : IsStrictOrderedRing F), ∀ a : O, 0 < ρ (IsLocalRing.residue O a) → (0 : F) < a := by
  let r : O →+* ℝ := ρ.comp (IsLocalRing.residue O)
  let T : Set F := {s | s = 0 ∨ ∃ t : F, t ≠ 0 ∧ ∃ a : O, 0 < r a ∧ s = a * (t * t)}
  have key : ∀ (a b : O) (t u : F), t ≠ 0 → 0 < r a → 0 < r b → u * t⁻¹ ∈ O → (a : F) * (t * t) + b * (u * u) ∈ T := by
    intro a b t u ht ha hb hu
    refine Or.inr ⟨t, ht, a + b * (⟨_, hu⟩ * ⟨_, hu⟩), ?_, ?_⟩
    · rw [map_add, map_mul, map_mul]
      have := mul_nonneg hb.le (mul_self_nonneg (r ⟨_, hu⟩)); linarith
    · push_cast; field_simp
  have pre : Pre T := by
    refine ⟨?_, ?_, fun x => ?_, ?_⟩
    · rintro x hx y hy
      rcases hx with rfl | ⟨t, ht, a, ha, rfl⟩
      · rwa [zero_add]
      rcases hy with rfl | ⟨u, hu, b, hb, rfl⟩
      · rw [add_zero]; exact Or.inr ⟨t, ht, a, ha, rfl⟩
      rcases O.mem_or_inv_mem (u * t⁻¹) with h | h
      · exact key a b t u ht ha hb h
      · rw [mul_inv, inv_inv, mul_comm] at h
        rw [add_comm]; exact key b a u t hu hb ha h
    · rintro x hx y hy
      rcases hx with rfl | ⟨t, ht, a, ha, rfl⟩
      · left; rw [zero_mul]
      rcases hy with rfl | ⟨u, hu, b, hb, rfl⟩
      · left; rw [mul_zero]
      exact Or.inr ⟨t * u, mul_ne_zero ht hu, a * b, by rw [map_mul]; exact mul_pos ha hb, by push_cast; ring⟩
    · by_cases h : x = 0
      · left; rw [h, zero_mul]
      · exact Or.inr ⟨x, h, 1, by rw [map_one]; exact one_pos, by push_cast; ring⟩
    · rintro (h | ⟨t, ht, a, ha, e⟩)
      · exact one_ne_zero (neg_eq_zero.1 h)
      rcases O.mem_or_inv_mem t with h | h
      · have : a * (⟨t, h⟩ * ⟨t, h⟩) = -1 := Subtype.ext (by push_cast; exact e.symm)
        have := congrArg r this
        rw [map_mul, map_mul, map_neg, map_one] at this
        have := mul_nonneg ha.le (mul_self_nonneg (r ⟨t, h⟩)); linarith
      · have : a = -(⟨t⁻¹, h⟩ * ⟨t⁻¹, h⟩) := Subtype.ext (by push_cast; field_simp; linear_combination -e)
        rw [this, map_neg, map_mul] at ha
        have := mul_self_nonneg (r ⟨t⁻¹, h⟩); linarith
  obtain ⟨P, hTP, hP, ht⟩ := pre.exists_total
  obtain ⟨i, j, h⟩ := hP.exists_order ht
  refine ⟨i, j, fun a ha => lt_of_le_of_ne ((h _).2 (hTP (Or.inr ⟨1, one_ne_zero, a, ha, by ring⟩))) fun e => ?_⟩
  have : a = 0 := Subtype.ext e.symm
  rw [this, map_zero, map_zero] at ha; exact lt_irrefl _ ha

/-- An element that lies between 0 and 1 for all orderings of `F` is integral at every real place. -/
theorem bounded_mem (O : ValuationSubring F) (ρ : IsLocalRing.ResidueField O →+* ℝ) (c : F)
    (hc : ∀ (_ : LinearOrder F) (_ : IsStrictOrderedRing F), 0 ≤ c ∧ c ≤ 1) : c ∈ O := by
  obtain ⟨i, j, h⟩ := lift_order O ρ
  obtain ⟨h0, h1⟩ := hc i j
  by_contra hn
  have hi : c⁻¹ ∈ O := (O.mem_or_inv_mem c).resolve_left hn
  have c0 : c ≠ 0 := fun e => hn (by rw [e]; exact O.zero_mem)
  have hnu : IsLocalRing.residue O ⟨c⁻¹, hi⟩ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]
    exact Or.inr hn
  have := h (1 - ⟨c⁻¹, hi⟩) (by rw [map_sub, map_one, hnu, sub_zero, map_one]; exact one_pos)
  push_cast at this
  have cp : 0 < c := lt_of_le_of_ne h0 (Ne.symm c0)
  have e : c * (1 - c⁻¹) = c - 1 := by field_simp
  have := mul_pos cp this
  rw [e] at this
  linarith

end Specialize
