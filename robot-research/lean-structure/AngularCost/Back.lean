import AngularCost.Pack

/-! Every system of two rings, with or without further bases through the pole, attains equality. -/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting QuadrantSwitches

namespace AngularCost

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {A : Set V} {p a b : E}

theorem lineAngle_smul {r : ℝ} (h : r ≠ 0) (p v : E) : lineAngle p (r • v) = lineAngle p v := by
  unfold lineAngle
  rw [real_inner_smul_right, abs_mul, norm_smul, Real.norm_eq_abs, mul_left_comm, mul_div_mul_left _ _ (abs_ne_zero.2 h)]

theorem IsTwoRings.stuck {T' : Finset (Finset V)} {m : ℕ} [NeZero m] {F : Place m → V} (R : IsTwoRings x T' A p a b m F) (hp : ‖p‖ = 1) (X : Axes p a b) (hm : m % 4 = 3)
    (sub : T' ⊆ T) : ¬CanSwitchOff x T A := by
  rintro ⟨c, h1, h2, h3⟩
  refine ring_stuck hp X hm ⟨{v | F v ∈ c}, fun v hv w hw n o => ?_, fun v hv k => h2 _ ((R.marks v).2 hv) k, fun t ht => ?_⟩
  · refine h1 _ hv _ hw (fun e => n (R.inj e)) ?_
    obtain ⟨r, -, e1⟩ := R.ray v
    obtain ⟨s, -, e2⟩ := R.ray w
    rw [e1, e2, real_inner_smul_left, real_inner_smul_right, o, mul_zero, mul_zero]
  · obtain ⟨v, hv, vc⟩ := h3 (t.image F) (sub (by rw [R.bases]; exact Finset.mem_image_of_mem _ ht))
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨w, hw, vc⟩

theorem IsTwoRings.sum (C : Capped x T A p) {m : ℕ} [NeZero m] {F : Place m → V} (R : IsTwoRings x (offPole x T A p) A p a b m F) (X : Axes p a b) (hm : m % 4 = 3) :
    ∑ s ∈ usedMarks T A, (times T s : ℝ) * cost p (x s) = Real.pi := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  obtain ⟨g, hg, e⟩ := C.mark (R.stuck C.unit X hm (Finset.filter_subset _ _))
  have card : (offPole x T A p).card = 2 * m := by
    rw [R.bases, Finset.card_image_of_injective _ (Finset.image_injective R.inj), ringBases_card]
  rw [e, ← Finset.sum_subset (Finset.filter_subset _ _ : offPole x T A p ⊆ T)]
  · have : ∀ t ∈ offPole x T A p, cost p (x (g t)) = Real.pi / (2 * m) := fun t ht => by
      have h1 := hg t (Finset.mem_filter.1 ht).1
      rw [R.bases] at ht
      obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h1.1
      have vm := (R.marks v).1 (hv ▸ h1.2)
      obtain ⟨r, r0, hr⟩ := R.ray v
      rw [← hv, hr]; unfold cost
      rw [lineAngle_smul r0, ringMark_angle C.unit X (by omega) vm, (height_mem (by omega)).2.2]
    refine (Finset.sum_congr rfl this).trans ?_
    rw [Finset.sum_const, card, nsmul_eq_mul]
    push_cast; field_simp
  · intro t ht n
    have : lineAngle p (x (g t)) = 0 := by
      by_contra k; exact n (Finset.mem_filter.2 ⟨ht, _, (hg t ht).1, (hg t ht).2, k⟩)
    unfold cost; rw [this]; simp

end AngularCost
