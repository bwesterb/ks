import AngularCost.Rings
import AngularCost.Cycle
import AngularCost.Trig

/-! A base with a high ray: its missed set and its shape are determined by the longitude and the height of that ray. -/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting QuadrantSwitches

namespace AngularCost

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {A : Set V} {p a b : E}

theorem two_up (p a b v : E) : (2 : ℕ) • up p a b v = (2 : ℕ) • ((flat a b v).arg : Real.Angle) := by
  unfold up
  rw [Real.Angle.coe_add, smul_add, ← Real.Angle.coe_nsmul 2 (_ * Real.pi), show 2 • (((if ⟪p, v⟫_ℝ < 0 then 1 else 0 : ℤ) : ℝ) * Real.pi) =
    (if ⟪p, v⟫_ℝ < 0 then 1 else 0 : ℤ) • (2 * Real.pi) by rw [zsmul_eq_mul, nsmul_eq_mul]; push_cast; ring, Real.Angle.coe_zsmul, Real.Angle.coe_two_pi, smul_zero, add_zero]

/-- The rays of a base with a high ray. -/
theorem Capped.high_base (C : Capped x T A p) (hor : ∀ t ∈ T, ∃ w ∈ t, w ∉ A ∧ ⟪p, x w⟫_ℝ = 0) {t : Finset V} (ht : t ∈ T) {u : V} (hu : u ∈ t) (uA : u ∉ A) (uz : ⟪p, x u⟫_ℝ ≠ 0) :
    ∃ w s, w ∈ t ∧ s ∈ t ∧ t = {u, w, s} ∧ t.filter (· ∉ A) = {u, w} ∧ s ∈ A ∧ w ∉ A ∧ ⟪p, x w⟫_ℝ = 0 ∧ u ≠ w ∧ u ≠ s ∧ w ≠ s := by
  obtain ⟨w, hw, wA, wz⟩ := hor t ht
  obtain ⟨v₁, v₂, s, n, n1, n2, e, sA, -, -, f⟩ := C.names ht
  have uw : u ≠ w := fun h => uz (h ▸ wz)
  have us : u ≠ s := fun h => uA (h ▸ sA)
  have ws : w ≠ s := fun h => wA (h ▸ sA)
  have hs : s ∈ t := by simp [e]
  have m1 : u ∈ ({v₁, v₂} : Finset V) := f ▸ Finset.mem_filter.2 ⟨hu, uA⟩
  have m2 : w ∈ ({v₁, v₂} : Finset V) := f ▸ Finset.mem_filter.2 ⟨hw, wA⟩
  have pr : ({u, w} : Finset V) = {v₁, v₂} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
    rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
    · exact absurd rfl uw
    · rfl
    · exact Finset.pair_comm _ _
    · exact absurd rfl uw
  refine ⟨w, s, hw, hs, ?_, f.trans pr.symm, sA, wA, wz, uw, us, ws⟩
  have : ∀ v, v ∈ ({u, w} : Finset V) ↔ v ∈ ({v₁, v₂} : Finset V) := fun v => by rw [pr]
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rw [e]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [← or_assoc, ← or_assoc, this v]

theorem Capped.one_high (C : Capped x T A p) (hor : ∀ t ∈ T, ∃ w ∈ t, w ∉ A ∧ ⟪p, x w⟫_ℝ = 0) {t : Finset V} (ht : t ∈ T) {u v : V} (hu : u ∈ t) (uA : u ∉ A) (uz : ⟪p, x u⟫_ℝ ≠ 0)
    (hv : v ∈ t) (vA : v ∉ A) (vz : ⟪p, x v⟫_ℝ ≠ 0) : u = v := by
  obtain ⟨w, s, -, -, -, f, -, -, wz, -⟩ := C.high_base hor ht hu uA uz
  have : v ∈ ({u, w} : Finset V) := f ▸ Finset.mem_filter.2 ⟨hv, vA⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl
  · rfl
  · exact absurd wz vz

/-- **The missed set of a base with a high ray** (section 4). -/
theorem Capped.high_missed (C : Capped x T A p) (X : Axes p a b) (hor : ∀ t ∈ T, ∃ w ∈ t, w ∉ A ∧ ⟪p, x w⟫_ℝ = 0) {t : Finset V} (ht : t ∈ T) {u : V} (hu : u ∈ t) (uA : u ∉ A)
    (uz : ⟪p, x u⟫_ℝ ≠ 0) (ψ : Real.Angle) :
    ψ ∈ missed x A p a b t ↔ 0 ≤ (ψ - (2 : ℕ) • up p a b (x u)).cos ∧ (ψ - (2 : ℕ) • up p a b (x u)).cos ≤ Real.sin (tilt p (x u)) := by
  obtain ⟨w, s, hw, -, -, f, -, wA, wz, uw, -, -⟩ := C.high_base hor ht hu uA uz
  have F := C.isFlat ht hu uA
  have G := C.isFlat ht hw wA
  have fu := F.flat_pos C.unit X
  have fw := G.flat_pos C.unit X
  have o := C.orth t ht u hu w hw uw
  have m : ψ ∈ missed x A p a b t ↔ ψ ∉ arc p a b (x u) ∧ ψ ∉ arc p a b (x w) := by
    unfold missed; rw [f]; simp
  rw [m, two_up, F.sin_tilt C.unit X]
  set θ := ψ - (2 : ℕ) • ((flat a b (x u)).arg : Real.Angle) with hθ
  set δ := (flat a b (x w)).arg - (flat a b (x u)).arg with hδ
  have cδ : Real.cos δ = 0 := by
    rw [frame_inner C.unit X, wz, mul_zero, add_zero, flat_inner, ← hδ] at o
    exact (mul_eq_zero.1 o).resolve_left (by positivity)
  have e : (ψ - (2 : ℕ) • ((flat a b (x w)).arg : Real.Angle)).cos = -θ.cos := by
    have : ψ - (2 : ℕ) • ((flat a b (x w)).arg : Real.Angle) = θ - ((2 * δ : ℝ) : Real.Angle) := by
      rw [hθ, hδ, ← Real.Angle.coe_nsmul, ← Real.Angle.coe_nsmul, sub_sub, ← Real.Angle.coe_add]
      congr 2; simp only [nsmul_eq_mul]; push_cast; ring
    rw [this, sub_eq_add_neg, Real.Angle.cos_add, Real.Angle.cos_neg, Real.Angle.sin_neg, Real.Angle.cos_coe, Real.Angle.sin_coe, Real.cos_two_mul, Real.sin_two_mul, cδ]
    ring
  unfold arc
  simp only [Set.mem_ofPred_eq, not_lt]
  rw [e, wz, ← hθ]
  have fu2 : 0 < ‖flat a b (x u)‖ ^ 2 := by positivity
  have fw2 : 0 < ‖flat a b (x w)‖ ^ 2 := by positivity
  rw [le_div_iff₀' fu2, and_comm]
  refine and_congr_left fun _ => ?_
  constructor <;> intro h <;> nlinarith

theorem horiz_turn (a b : E) (φ₀ φ : ℝ) : horiz (horiz a b φ₀) (horiz a b (φ₀ + Real.pi / 2)) φ = horiz a b (φ₀ + φ) := by
  unfold horiz
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add, Real.sin_add]
  module

theorem horiz_axes (X : Axes p a b) (φ₀ : ℝ) : Axes p (horiz a b φ₀) (horiz a b (φ₀ + Real.pi / 2)) where
  norm_a := horiz_norm X _
  norm_b := horiz_norm X _
  ab := by rw [horiz_inner X, sub_add_cancel_left, Real.cos_neg, Real.cos_pi_div_two]
  pa := (horiz_pole X _).1
  pb := (horiz_pole X _).1

theorem slot_turn (p a b : E) (φ₀ s φ : ℝ) (i : Fin 3) : slotRay p (horiz a b φ₀) (horiz a b (φ₀ + Real.pi / 2)) s φ i = slotRay p a b s (φ₀ + φ) i := by
  unfold slotRay; rw [horiz_turn, horiz_turn, add_assoc]

theorem horiz_congr {φ ψ : ℝ} (h : (φ : Real.Angle) = ψ) : horiz a b φ = horiz a b ψ := by
  unfold horiz
  rw [← Real.Angle.cos_coe, ← Real.Angle.sin_coe, h, Real.Angle.cos_coe, Real.Angle.sin_coe]

/-- **A high ray** of longitude `φ` and height `f = d` is the high ray of a slot. -/
theorem high_shape (hp : ‖p‖ = 1) (X : Axes p a b) {v : E} (F : Flat p v) (z : ⟪p, v⟫_ℝ ≠ 0) {φ : ℝ} (hφ : up p a b v = (φ : Real.Angle)) :
    ∃ r : ℝ, r ≠ 0 ∧ v = r • slotRay p a b (Real.sin (tilt p v)) φ 0 := by
  have fp := F.flat_pos hp X
  have sp : 0 < Real.sin (tilt p v) := Real.sin_pos_of_pos_of_lt_pi ((F.tilt_pos hp).2 z) (by linarith [F.tilt_lt hp, Real.pi_pos])
  have st := F.sin_tilt hp X
  set s := Real.sin (tilt p v)
  obtain ⟨u0, t0, u2, t2⟩ := coeff sp
  obtain ⟨σ, hσ, s1, s2⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ σ * |⟪p, v⟫_ℝ| = ⟪p, v⟫_ℝ ∧ horiz a b (flat a b v).arg = σ • horiz a b φ := by
    unfold up at hφ
    rw [← horiz_congr hφ]
    rcases lt_or_gt_of_ne z with h | h
    · refine ⟨-1, by norm_num, by rw [abs_of_neg h]; ring, ?_⟩
      rw [ite_eq_left h]; unfold horiz; push_cast
      rw [one_mul, Real.cos_add_pi, Real.sin_add_pi]; module
    · refine ⟨1, by norm_num, by rw [abs_of_pos h]; ring, ?_⟩
      rw [ite_eq_right h.not_gt]; simp
  have rep : v = ‖flat a b v‖ • horiz a b (flat a b v).arg + ⟪p, v⟫_ℝ • p := by
    obtain ⟨h1, h2⟩ := flat_arg (flat a b v)
    have := (X.frame (unit_ne hp)).repr v
    rw [hp, inv_one, one_smul] at this
    conv_lhs => rw [this]
    unfold horiz
    rw [smul_add, smul_smul, smul_smul, h1, h2, real_inner_comm v p]; rfl
  have hz : |⟪p, v⟫_ℝ| = ‖flat a b v‖ / Real.sqrt (1 / (1 + s)) * Real.sqrt (s / (1 + s)) := by
    refine (sq_eq_sq₀ (abs_nonneg _) (by positivity)).1 ?_
    rw [sq_abs, mul_pow, div_pow, u2, t2]
    have : ⟪p, v⟫_ℝ ^ 2 = s * ‖flat a b v‖ ^ 2 := by rw [st]; field_simp
    rw [this]; field_simp
  refine ⟨σ * (‖flat a b v‖ / Real.sqrt (1 / (1 + s))), ?_, ?_⟩
  · have : σ ≠ 0 := by rintro rfl; norm_num at hσ
    positivity
  · conv_lhs => rw [rep, s2, ← s1, hz]
    simp only [slotRay, Matrix.cons_val_zero, smul_add, smul_smul]
    congr 2
    · field_simp
    · ring

theorem slot_frame (hp : ‖p‖ = 1) (X : Axes p a b) {s : ℝ} (h0 : 0 < s) (φ : ℝ) : IsFrame (slotRay p a b s φ 0) (slotRay p a b s φ 1) (slotRay p a b s φ 2) := by
  have n : ∀ i, ‖slotRay p a b s φ i‖ = 1 := fun i => by
    have := slot_norm hp X h0 φ i; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg (slotRay p a b s φ i)]
  exact ⟨n 0, n 1, n 2, slot_orth hp X φ (by decide), slot_orth hp X φ (by decide), slot_orth hp X φ (by decide)⟩

/-- **The other two rays of the base** of a high ray. -/
theorem base_shape (hp : ‖p‖ = 1) (X : Axes p a b) {s φ : ℝ} (h0 : 0 < s) {u w v : E} (hw : w ≠ 0) (hv : v ≠ 0) {r : ℝ} (r0 : r ≠ 0) (hu : u = r • slotRay p a b s φ 0)
    (uw : ⟪u, w⟫_ℝ = 0) (uv : ⟪u, v⟫_ℝ = 0) (wv : ⟪w, v⟫_ℝ = 0) (wz : ⟪p, w⟫_ℝ = 0) :
    (∃ c : ℝ, c ≠ 0 ∧ w = c • slotRay p a b s φ 1) ∧ ∃ c : ℝ, c ≠ 0 ∧ v = c • slotRay p a b s φ 2 := by
  obtain ⟨u0, t0, -, -⟩ := coeff h0
  have I := slot_frame hp X h0 φ
  rw [hu, real_inner_smul_left] at uw uv
  have w1 : ⟪w, slotRay p a b s φ 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact (mul_eq_zero.1 uw).resolve_left r0
  have v1 : ⟪v, slotRay p a b s φ 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact (mul_eq_zero.1 uv).resolve_left r0
  have w3 : ⟪w, slotRay p a b s φ 2⟫_ℝ = 0 := by
    have e := I.inner p w
    rw [wz, w1, slot_pole hp X, slot_pole hp X, slot_pole hp X] at e
    simp only [Matrix.cons_val, mul_zero, zero_mul, zero_add] at e
    exact (mul_eq_zero.1 e.symm).resolve_left u0.ne'
  have ew := I.along2 w1 w3
  have wc : ⟪w, slotRay p a b s φ 1⟫_ℝ ≠ 0 := fun h => hw (by rw [ew, h, zero_smul])
  have v2 : ⟪v, slotRay p a b s φ 1⟫_ℝ = 0 := by
    rw [ew, real_inner_smul_left] at wv
    rw [real_inner_comm]; exact (mul_eq_zero.1 wv).resolve_left wc
  have ev := I.along3 v1 v2
  exact ⟨⟨_, wc, ew⟩, ⟨_, fun h => hv (by rw [ev, h, zero_smul]), ev⟩⟩

end AngularCost
