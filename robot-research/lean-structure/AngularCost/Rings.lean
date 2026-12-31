import AngularCost.Bound

/-! The equality examples: two rings of `m` bases each, `m = 3, 7, 11, ...`. -/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting QuadrantSwitches

namespace AngularCost

variable {p a b : E}

/-! ### The rays of a slot -/

theorem horiz_inner (X : Axes p a b) (φ ψ : ℝ) : ⟪horiz a b φ, horiz a b ψ⟫_ℝ = Real.cos (φ - ψ) := by
  unfold horiz
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, X.ab, real_inner_comm a b, real_inner_self_eq_norm_sq, X.norm_a, X.norm_b]
  rw [Real.cos_sub]; ring

theorem horiz_pole (X : Axes p a b) (φ : ℝ) : ⟪p, horiz a b φ⟫_ℝ = 0 ∧ ⟪horiz a b φ, p⟫_ℝ = 0 := by
  have : ⟪p, horiz a b φ⟫_ℝ = 0 := by unfold horiz; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, X.pa, X.pb]; ring
  exact ⟨this, by rw [real_inner_comm]; exact this⟩

/-- The two numbers `u`, `t` of section 1. -/
theorem coeff {s : ℝ} (h : 0 < s) : 0 < Real.sqrt (1 / (1 + s)) ∧ 0 < Real.sqrt (s / (1 + s)) ∧ Real.sqrt (1 / (1 + s)) ^ 2 = 1 / (1 + s) ∧
    Real.sqrt (s / (1 + s)) ^ 2 = s / (1 + s) :=
  ⟨Real.sqrt_pos.2 (by positivity), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)⟩

section slot
variable (hp : ‖p‖ = 1) (X : Axes p a b) {s : ℝ} (h0 : 0 < s) (φ ψ : ℝ)
include hp X

theorem inner_combo (α β γ δ : ℝ) : ⟪α • horiz a b φ + β • p, γ • horiz a b ψ + δ • p⟫_ℝ = α * γ * Real.cos (φ - ψ) + β * δ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, horiz_inner X, (horiz_pole X _).1, (horiz_pole X _).2,
    real_inner_self_eq_norm_sq, hp]
  ring

omit hp X in
theorem slotRay_eq (s φ : ℝ) (i : Fin 3) : slotRay p a b s φ i =
    (![Real.sqrt (1 / (1 + s)), 1, -Real.sqrt (s / (1 + s))] i) • horiz a b (φ + ![0, Real.pi / 2, 0] i) +
      (![Real.sqrt (s / (1 + s)), 0, Real.sqrt (1 / (1 + s))] i) • p := by
  fin_cases i <;> simp [slotRay]

theorem slot_pole (i : Fin 3) : ⟪p, slotRay p a b s φ i⟫_ℝ = ![Real.sqrt (s / (1 + s)), 0, Real.sqrt (1 / (1 + s))] i := by
  rw [slotRay_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, (horiz_pole X _).1, real_inner_self_eq_norm_sq, hp]; ring

include h0

theorem slot_norm (i : Fin 3) : ⟪slotRay p a b s φ i, slotRay p a b s φ i⟫_ℝ = 1 := by
  obtain ⟨-, -, h1, h2⟩ := coeff h0
  rw [slotRay_eq, inner_combo hp X, sub_self, Real.cos_zero]
  have : 1 / (1 + s) + s / (1 + s) = 1 := by field_simp
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> nlinarith

omit h0 in
theorem slot_orth {i j : Fin 3} (n : i ≠ j) : ⟪slotRay p a b s φ i, slotRay p a b s φ j⟫_ℝ = 0 := by
  rw [slotRay_eq, slotRay_eq, inner_combo hp X]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl n | (simp; try ring)

theorem high_high : ⟪slotRay p a b s φ 0, slotRay p a b s ψ 0⟫_ℝ = (Real.cos (φ - ψ) + s) / (1 + s) := by
  obtain ⟨-, -, h1, h2⟩ := coeff h0
  rw [slotRay_eq, slotRay_eq, inner_combo hp X]
  simp only [Matrix.cons_val, add_zero]
  rw [← sq, ← sq, h1, h2]; ring

omit h0 in
theorem low_low : ⟪slotRay p a b s φ 1, slotRay p a b s ψ 1⟫_ℝ = Real.cos (φ - ψ) := by
  rw [slotRay_eq, slotRay_eq, inner_combo hp X]
  simp

theorem slot_ne (i : Fin 3) : slotRay p a b s φ i ≠ 0 := fun h => by
  have := slot_norm hp X h0 φ i; rw [h, inner_zero_left] at this; norm_num at this

/-- Two of these rays on one line have the same slot, and the doubled longitudes agree. -/
theorem slot_line (h1 : s < 1) {i j : Fin 3} {r : ℝ} (h : slotRay p a b s ψ j = r • slotRay p a b s φ i) : i = j ∧ Real.cos (φ - ψ) ^ 2 = 1 := by
  obtain ⟨u0, t0, u2, t2⟩ := coeff h0
  have ut : Real.sqrt (s / (1 + s)) < Real.sqrt (1 / (1 + s)) := Real.sqrt_lt_sqrt (by positivity) (by gcongr)
  have r2 : r ^ 2 = 1 := by
    have := slot_norm hp X h0 ψ j
    rw [h, real_inner_smul_left, real_inner_smul_right, slot_norm hp X h0 φ i] at this; linarith
  have hz := congrArg (fun z => ⟪p, z⟫_ℝ) h
  simp only [real_inner_smul_right, slot_pole hp X] at hz
  have ij : i = j := by
    have hz2 := congrArg (· ^ 2) hz
    simp only [mul_pow, r2, one_mul] at hz2
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue] at hz2 ⊢ <;> nlinarith
  subst ij
  refine ⟨rfl, ?_⟩
  have hi := congrArg (fun z => ⟪slotRay p a b s φ i, z⟫_ℝ) h
  simp only [real_inner_smul_right, slot_norm hp X h0 φ i, mul_one] at hi
  rw [slotRay_eq, slotRay_eq, inner_combo hp X] at hi
  have e : 1 / (1 + s) + s / (1 + s) = 1 := by field_simp
  have s1 : 0 < s / (1 + s) := by positivity
  have s2 : 0 < 1 / (1 + s) := by positivity
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue, add_zero, one_mul, mul_zero, add_sub_add_right_eq_sub] at hz hi
  · have : r = 1 := by nlinarith
    have : Real.cos (φ - ψ) = 1 := by nlinarith
    rw [this]; norm_num
  · rw [hi]; exact r2
  · have : r = 1 := by nlinarith
    have : Real.cos (φ - ψ) = 1 := by nlinarith
    rw [this]; norm_num

end slot

/-! ### The longitudes -/

section ring
variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem height_mem (hm : 3 ≤ m) : 0 < height m ∧ height m < 1 ∧ Real.arcsin (height m) = Real.pi / (2 * m) := by
  have : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have h1 : 0 < Real.pi / (2 * m) := by positivity
  have h2 : Real.pi / (2 * m) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  unfold height
  refine ⟨Real.sin_pos_of_pos_of_lt_pi h1 (by linarith), ?_, Real.arcsin_sin (by linarith) h2.le⟩
  rw [← Real.sin_pi_div_two]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl h2

theorem step_eq (m : ℕ) [NeZero m] : Real.pi / 2 + Real.pi / (2 * m) = Real.pi * (m + 1) / (2 * m) := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

/-- The place determines the longitude modulo `π`. -/
theorem longitude_inj (hm : m % 4 = 3) {r r' : Fin 2} {k k' : ZMod m} (h : Real.cos (longitude m r k - longitude m r' k') ^ 2 = 1) : r = r' ∧ k = k' := by
  have hs : Real.sin (longitude m r k - longitude m r' k') = 0 := by
    have := Real.sin_sq_add_cos_sq (longitude m r k - longitude m r' k'); nlinarith
  obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.1 hs
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hpi := Real.pi_pos.ne'
  unfold longitude at hz
  rw [step_eq] at hz
  have key : 2 * (m : ℤ) * z = (k.val - k'.val) * (m + 1) + m * (r.val - r'.val) := by
    have : (2 * m * z : ℝ) = (k.val - k'.val) * (m + 1) + m * (r.val - r'.val) := by
      have e : ∀ r : Fin 2, (if r = 0 then 0 else Real.pi / 2) = r.val * (Real.pi / 2) := fun r => by fin_cases r <;> simp
      rw [e, e] at hz
      field_simp at hz
      linear_combination hz
    exact_mod_cast this
  have kl := ZMod.val_lt k
  have kl' := ZMod.val_lt k'
  obtain ⟨n, hn⟩ : ∃ n, m = 4 * n + 3 := ⟨m / 4, by omega⟩
  have d1 : ((k.val : ℤ) - k'.val) * (m + 1) = 4 * (((k.val : ℤ) - k'.val) * (n + 1)) := by
    have : (m : ℤ) = 4 * n + 3 := by exact_mod_cast hn
    rw [this]; ring
  have rr : (r.val : ℤ) = r'.val := by
    have e1 : 2 * (m : ℤ) * z = 4 * (((k.val : ℤ) - k'.val) * (n + 1)) + m * (r.val - r'.val) := by rw [← d1]; exact key
    have r1 := r.isLt
    have r2 := r'.isLt
    have c : ((r.val : ℤ) - r'.val = 0) ∨ ((r.val : ℤ) - r'.val = 1) ∨ ((r.val : ℤ) - r'.val = -1) := by omega
    have e2 : 2 * (m : ℤ) * z = 2 * (m * z) := by ring
    rcases c with c | c | c
    · omega
    · rw [c, e2] at e1; omega
    · rw [c, e2] at e1; omega
  refine ⟨Fin.ext (by exact_mod_cast rr), ZMod.val_injective m ?_⟩
  rw [rr, sub_self, mul_zero, add_zero] at key
  have dv : (m : ℤ) ∣ (k.val - k'.val) := ⟨2 * z - (k.val - k'.val), by linear_combination -key⟩
  have := Int.eq_zero_of_abs_lt_dvd dv (by rw [abs_lt]; omega)
  omega

theorem ringRays (hp : ‖p‖ = 1) (X : Axes p a b) (hm : m % 4 = 3) : IsRays (ringRay p a b m) := by
  obtain ⟨h0, h1, -⟩ := height_mem (m := m) (by omega)
  refine ⟨fun v => slot_ne hp X h0 _ _, ?_⟩
  rintro ⟨r, k, i⟩ ⟨r', k', j⟩ n c h
  obtain ⟨e1, e2⟩ := slot_line hp X h0 _ _ h1 h
  obtain ⟨e3, e4⟩ := longitude_inj hm e2
  exact n (Prod.ext e3 (Prod.ext e4 e1))

/-- The place of the following high ray of the ring. -/
theorem longitude_next (hm : m % 4 = 3) (r : Fin 2) (k : ZMod m) :
    Real.cos (longitude m r k - longitude m r (k + 1)) = -height m := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  obtain ⟨n, hn⟩ : ∃ n, m = 4 * n + 3 := ⟨m / 4, by omega⟩
  have hv : (k + 1).val = k.val + 1 ∨ (k + 1).val + m = k.val + 1 := by
    have : Fact (1 < m) := ⟨by omega⟩
    have kl := ZMod.val_lt k
    rw [ZMod.val_add, ZMod.val_one]
    rcases lt_or_ge (k.val + 1) m with c | c
    · exact Or.inl (Nat.mod_eq_of_lt c)
    · right; rw [show k.val + 1 = m by omega, Nat.mod_self]; omega
  have hc : Real.cos (Real.pi / 2 + Real.pi / (2 * m)) = -height m := by
    rw [add_comm, Real.cos_add_pi_div_two]; rfl
  unfold longitude
  rw [add_sub_add_right_eq_sub, ← hc]
  rcases hv with hv | hv
  · rw [hv, ← Real.cos_neg]; congr 1; push_cast; ring
  · have hv' : ((k + 1).val : ℝ) = k.val + 1 - m := by rw [eq_sub_iff_add_eq]; exact_mod_cast hv
    have hmn : (m : ℝ) = 4 * n + 3 := by exact_mod_cast hn
    have back : Real.cos (Real.pi / 2 + Real.pi / (2 * m)) = Real.cos (-(Real.pi / 2 + Real.pi / (2 * m)) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) := by
      rw [Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    rw [hv', back, step_eq]
    congr 1; push_cast; field_simp; rw [hmn]; ring

/-! ### The bases, the marks, and why the marks cannot all be 0 -/

omit [NeZero m] in
theorem mem_ringBase {v : Place m} {r : Fin 2} {k : ZMod m} : v ∈ ringBase m r k ↔ v.1 = r ∧ v.2.1 = k := by
  obtain ⟨r', k', i⟩ := v
  unfold ringBase; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) <;> exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; fin_cases i <;> simp

omit [NeZero m] in
theorem ringBase_inj {q q' : Fin 2 × ZMod m} (h : ringBase m q.1 q.2 = ringBase m q'.1 q'.2) : q = q' := by
  have : ((q.1, q.2, 0) : Place m) ∈ ringBase m q'.1 q'.2 := h ▸ mem_ringBase.2 ⟨rfl, rfl⟩
  obtain ⟨h1, h2⟩ := mem_ringBase.1 this
  exact Prod.ext h1 h2

theorem mem_ringBases {t : Finset (Place m)} : t ∈ ringBases m ↔ ∃ r k, t = ringBase m r k := by
  unfold ringBases; simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨r, k, h⟩ => ⟨r, k, h.symm⟩, fun ⟨r, k, h⟩ => ⟨r, k, h.symm⟩⟩

theorem ringBases_card (m : ℕ) [NeZero m] : (ringBases m).card = 2 * m := by
  unfold ringBases
  rw [Finset.card_image_of_injective _ fun q q' h => ringBase_inj h, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]

omit [NeZero m] in
theorem ringBase_isBase (hp : ‖p‖ = 1) (X : Axes p a b) (r : Fin 2) (k : ZMod m) : Exchange.IsBase (ringRay p a b m) (ringBase m r k) := by
  refine ⟨fun u hu w hw n => ⟨n, ?_⟩, ?_⟩
  · obtain ⟨u1, u2⟩ := mem_ringBase.1 hu
    obtain ⟨w1, w2⟩ := mem_ringBase.1 hw
    unfold ringRay
    rw [u1, u2, w1, w2]
    exact slot_orth hp X _ fun e => n (Prod.ext (u1.trans w1.symm) (Prod.ext (u2.trans w2.symm) e))
  · unfold ringBase
    rw [Finset.card_eq_three]
    exact ⟨_, _, _, by simp, by simp, by simp, rfl⟩

omit [NeZero m] in
theorem ringMark_angle (hp : ‖p‖ = 1) (X : Axes p a b) (hm : 3 ≤ m) {v : Place m} (hv : v ∈ ringMarks m) :
    Real.tan (lineAngle p (ringRay p a b m v)) ^ 2 = height m := by
  obtain ⟨h0, -, -⟩ := height_mem (m := m) hm
  have ne : ringRay p a b m v ≠ 0 := slot_ne hp X h0 _ _
  have n1 : ‖ringRay p a b m v‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact slot_norm hp X h0 _ _
  have z1 : ⟪p, ringRay p a b m v⟫_ℝ ^ 2 = 1 / (1 + height m) := by
    unfold ringRay; rw [show v.2.2 = 2 from hv, slot_pole hp X]; exact (coeff h0).2.2.1
  rw [tan_sq hp X ne, flat_quot hp X ne, n1, z1]; field_simp; ring

omit [NeZero m] in
theorem ringMark_cap (hp : ‖p‖ = 1) (X : Axes p a b) (hm : 3 ≤ m) {v : Place m} (hv : v ∈ ringMarks m) :
    lineAngle p (ringRay p a b m v) < Real.pi / 4 ∧ lineAngle p (ringRay p a b m v) = Real.arctan (Real.sqrt (height m)) := by
  have hpi := Real.pi_pos
  have h := ringMark_angle hp X hm hv
  obtain ⟨h0, h1, -⟩ := height_mem (m := m) hm
  have ne : ringRay p a b m v ≠ 0 := slot_ne hp X h0 _ _
  have cap : lineAngle p (ringRay p a b m v) < Real.pi / 4 := by
    have n1 : ‖ringRay p a b m v‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact slot_norm hp X h0 _ _
    have z1 : ⟪p, ringRay p a b m v⟫_ℝ ^ 2 = 1 / (1 + height m) := by
      unfold ringRay; rw [show v.2.2 = 2 from hv, slot_pole hp X]; exact (coeff h0).2.2.1
    rw [cap_height hp ne rfl, n1, z1, div_one]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have l0 := (lineAngle_mem p (ringRay p a b m v)).1
  refine ⟨cap, ?_⟩
  rw [← h, Real.sqrt_sq (Real.tan_nonneg_of_nonneg_of_le_pi_div_two l0 (by linarith)), Real.arctan_tan (by linarith) (by linarith)]

theorem ring_capped (hp : ‖p‖ = 1) (X : Axes p a b) (hm : 3 ≤ m) : Capped (ringRay p a b m) (ringBases m) (ringMarks m) p where
  unit := hp
  ne_zero _ := slot_ne hp X (height_mem (m := m) hm).1 _ _
  base t ht := by obtain ⟨r, k, rfl⟩ := mem_ringBases.1 ht; exact ringBase_isBase hp X r k
  cap _ hs := (ringMark_cap hp X hm hs).1
  marked t ht := by obtain ⟨r, k, rfl⟩ := mem_ringBases.1 ht; exact ⟨(r, k, 2), mem_ringBase.2 ⟨rfl, rfl⟩, rfl⟩

/-- A set of places on an odd ring without two consecutive ones. -/
theorem odd_ring (hm : m % 2 = 1) (H : Finset (ZMod m)) (h : ∀ k ∈ H, k + 1 ∉ H) : 2 * H.card + 1 ≤ m := by
  have d : Disjoint H (H.image (· + 1)) := Finset.disjoint_left.2 fun k hk hk' => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk'; exact h j hj hk
  have c := Finset.card_le_univ (H ∪ H.image (· + 1))
  rw [Finset.card_union_of_disjoint d, Finset.card_image_of_injective _ (add_left_injective 1), ZMod.card] at c
  omega

/-- **The marks of the example cannot all be 0.** -/
theorem ring_stuck (hp : ‖p‖ = 1) (X : Axes p a b) (hm : m % 4 = 3) : ¬CanSwitchOff (ringRay p a b m) (ringBases m) (ringMarks m) := by
  rintro ⟨c, h1, h2, h3⟩
  obtain ⟨h0, -, -⟩ := height_mem (m := m) (by omega)
  let S : Fin 2 → Fin 3 → Finset (ZMod m) := fun r i => Finset.univ.filter fun k => ((r, k, i) : Place m) ∈ c
  have hS : ∀ r i k, k ∈ S r i ↔ ((r, k, i) : Place m) ∈ c := fun r i k => by simp [S]
  have high : ∀ r, 2 * (S r 0).card + 1 ≤ m := fun r => odd_ring (by omega) _ fun k hk hk' => by
    rw [hS] at hk hk'
    have : Fact (1 < m) := ⟨by omega⟩
    refine h1 _ hk _ hk' (fun e => ?_) ?_
    · have := congrArg (fun v : Place m => v.2.1) e
      simp at this
    · change ⟪slotRay p a b (height m) (longitude m r k) 0, slotRay p a b (height m) (longitude m r (k + 1)) 0⟫_ℝ = 0
      rw [high_high hp X h0, longitude_next hm]; simp
  have low : (S 0 1).card + (S 1 1).card ≤ m := by
    have d : Disjoint (S 0 1) (S 1 1) := Finset.disjoint_left.2 fun k hk hk' => by
      rw [hS] at hk hk'
      refine h1 _ hk _ hk' (by simp) ?_
      change ⟪slotRay p a b (height m) (longitude m 0 k) 1, slotRay p a b (height m) (longitude m 1 k) 1⟫_ℝ = 0
      rw [low_low hp X]; unfold longitude; simp
    rw [← Finset.card_union_of_disjoint d]
    exact (Finset.card_le_univ _).trans (ZMod.card m).le
  have all : ∀ r, m ≤ (S r 0).card + (S r 1).card := fun r => by
    have : (Finset.univ : Finset (ZMod m)) ⊆ S r 0 ∪ S r 1 := fun k _ => by
      obtain ⟨v, hv, vc⟩ := h3 _ (mem_ringBases.2 ⟨r, k, rfl⟩)
      obtain ⟨r', k', i⟩ := v
      obtain ⟨e1, e2⟩ := mem_ringBase.1 hv
      simp only at e1 e2; subst e1 e2
      rw [Finset.mem_union, hS, hS]
      fin_cases i
      · exact Or.inl vc
      · exact Or.inr vc
      · exact absurd vc (h2 _ rfl)
    have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    rwa [Finset.card_univ, ZMod.card] at this
  have := high 0; have := high 1; have := all 0; have := all 1; omega

/-- **The example attains equality.** -/
theorem ring_sum (hp : ‖p‖ = 1) (X : Axes p a b) (hm : m % 4 = 3) :
    ∑ s ∈ usedMarks (ringBases m) (ringMarks m), (times (ringBases m) s : ℝ) * cost p (ringRay p a b m s) = Real.pi := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  obtain ⟨g, hg, e⟩ := (ring_capped hp X (m := m) (by omega)).mark (ring_stuck hp X hm)
  rw [e, Finset.sum_congr rfl fun t ht => show cost p (ringRay p a b m (g t)) = Real.pi / (2 * m) by
    unfold cost; rw [ringMark_angle hp X (by omega) (hg t ht).2, (height_mem (by omega)).2.2], Finset.sum_const, ringBases_card, nsmul_eq_mul]
  push_cast; field_simp

end ring

end AngularCost
