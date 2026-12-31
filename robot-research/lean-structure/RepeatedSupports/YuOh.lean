import RepeatedSupports.Test
import FourAngles.Family

/-! # The Yu-Oh rays cannot carry all four contacts (049zl, section 4) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles ForcedProjections TwoBaseMatrix BowTies NoMatchingPartition

namespace RepeatedSupports

/-! ### Integers -/

/-- Inner product. -/
def dt (a b : Fin 3 → ℤ) : ℤ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2
/-- Determinant. -/
def dd (a b c : Fin 3 → ℤ) : ℤ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- The integer form of "contacts `p, q; p, t` impossible". -/
def BadThree (p q t : Fin 3 → ℤ) : Prop := 0 < dt p q * dt p t * dt q t ∧ dt q t ^ 2 * dt p p < 9 * (dt p q * dt p t * dt q t) ∧
  27 * dd p q t ^ 2 * (dt p q * dt p t * dt q t) < (9 * (dt p q * dt p t * dt q t) - dt q t ^ 2 * dt p p) ^ 2

instance (p q t) : Decidable (BadThree p q t) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The twelve directions `(2,1,1)` up to symmetry. -/
def dirs : Fin 12 → Fin 3 → ℤ := ![![2, 1, 1], ![2, 1, -1], ![2, -1, 1], ![2, -1, -1], ![1, 2, 1], ![1, 2, -1], ![-1, 2, 1], ![-1, 2, -1],
  ![1, 1, 2], ![1, -1, 2], ![-1, 1, 2], ![-1, -1, 2]]

/-- The integer form of "the four squared cosines to `e` have a sum above 3" for squared lengths dividing 6. -/
def BadFour (p q s t e : Fin 3 → ℤ) : Prop := (6 / dt p p * dt p p = 6 ∧ 6 / dt q q * dt q q = 6 ∧ 6 / dt s s * dt s s = 6 ∧ 6 / dt t t * dt t t = 6) ∧
  18 * dt e e < 6 / dt p p * dt p e ^ 2 + 6 / dt q q * dt q e ^ 2 + 6 / dt s s * dt s e ^ 2 + 6 / dt t t * dt t e ^ 2

instance (p q s t e) : Decidable (BadFour p q s t e) := inferInstanceAs (Decidable (_ ∧ _))

/-- The four bases among the thirteen rays. -/
def bas : Fin 4 → Fin 3 → Fin 13 := ![![0, 1, 2], ![0, 3, 4], ![1, 5, 6], ![2, 7, 8]]

/-- Not at a right angle. -/
def no (i j : Fin 13) : Prop := dt (yuOh i) (yuOh j) ≠ 0
instance (i j) : Decidable (no i j) := inferInstanceAs (Decidable (_ ≠ _))

/-- Every colouring lies in one of twelve: from the members in the four bases. -/
def cand : Fin 12 → Fin 4 → Fin 13 := ![![0, 5, 7, 9], ![0, 5, 8, 11], ![0, 6, 7, 12], ![0, 6, 8, 10], ![1, 3, 7, 9], ![1, 3, 8, 10], ![1, 4, 7, 12],
  ![1, 4, 8, 11], ![2, 3, 5, 9], ![2, 3, 6, 10], ![2, 4, 5, 11], ![2, 4, 6, 12]]

theorem cand_covers : ∀ a b c d : Fin 3, no (bas 0 a) (bas 1 b) → no (bas 0 a) (bas 2 c) → no (bas 0 a) (bas 3 d) → no (bas 1 b) (bas 2 c) →
    no (bas 1 b) (bas 3 d) → no (bas 2 c) (bas 3 d) → ∃ k, ∀ v, no v (bas 0 a) → no v (bas 1 b) → no v (bas 2 c) → no v (bas 3 d) →
      ∃ i, v = cand k i := by decide

/-- All pairs of different members of one colouring: the four contacts are impossible. -/
theorem cand_bad : ∀ k, ∀ a b c d : Fin 4, a ≠ b → c ≠ d →
    (a = c ∧ BadThree (yuOh (cand k a)) (yuOh (cand k b)) (yuOh (cand k d))) ∨ (a = d ∧ BadThree (yuOh (cand k a)) (yuOh (cand k b)) (yuOh (cand k c))) ∨
    (b = c ∧ BadThree (yuOh (cand k b)) (yuOh (cand k a)) (yuOh (cand k d))) ∨ (b = d ∧ BadThree (yuOh (cand k b)) (yuOh (cand k a)) (yuOh (cand k c))) ∨
    ∃ e, BadFour (yuOh (cand k a)) (yuOh (cand k b)) (yuOh (cand k c)) (yuOh (cand k d)) (dirs e) := by decide +kernel

/-! ### From integers to vectors -/

theorem dt_real (a b : Fin 3 → ℤ) : ⟪real3 a, real3 b⟫_ℝ = (dt a b : ℝ) := by rw [inner_eq]; simp [real3, dt]
theorem dd_real (a b c : Fin 3 → ℤ) : vol (real3 a) (real3 b) (real3 c) = (dd a b c : ℝ) := by
  rw [vol_eq, inner_eq]; simp [real3, dd, cr]; ring

theorem diff_real {a b : Fin 3 → ℤ} (h0 : dt a a ≠ 0) (h : dt a b ^ 2 ≠ dt a a * dt b b) : Different (real3 a) (real3 b) := fun r e => by
  have h1 := dt_real a b; have h2 := dt_real b b; have h3 := dt_real a a
  rw [e, real_inner_smul_right, h3] at h1
  rw [e, real_inner_smul_right, real_inner_smul_left, h3] at h2
  exact h (by exact_mod_cast (show (dt a b : ℝ) ^ 2 = dt a a * dt b b by rw [← h1, ← h2]; ring))

/-- For any rays: the sum of the squared cosines to a direction `e` is at most three. -/
theorem sum_squares' {p q s t e : E} {f g : Fin 3 → E} (h : TwoBases p q s t f g) (p0 : p ≠ 0) (q0 : q ≠ 0) (s0 : s ≠ 0) (t0 : t ≠ 0) (e0 : e ≠ 0) :
    ⟪p, e⟫_ℝ ^ 2 / ⟪p, p⟫_ℝ + ⟪q, e⟫_ℝ ^ 2 / ⟪q, q⟫_ℝ + ⟪s, e⟫_ℝ ^ 2 / ⟪s, s⟫_ℝ + ⟪t, e⟫_ℝ ^ 2 / ⟪t, t⟫_ℝ ≤ 3 * ⟪e, e⟫_ℝ := by
  have H := sum_squares (h.scale ‖p‖⁻¹ ‖q‖⁻¹ ‖s‖⁻¹ ‖t‖⁻¹) (norm_smul_inv_norm p0) (norm_smul_inv_norm q0) (norm_smul_inv_norm s0) (norm_smul_inv_norm t0)
    (e := ‖e‖⁻¹ • e) (norm_smul_inv_norm e0)
  simp only [real_inner_smul_left, real_inner_smul_right, mul_pow] at H
  simp only [real_inner_self_eq_norm_sq]
  have n := norm_pos_iff.2 e0
  have := mul_le_mul_of_nonneg_left H (sq_nonneg ‖e‖)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
  field_simp

theorem blocks_flip {p q s t : E} (h : Blocks p q s t) : Blocks q p s t := by
  obtain ⟨f, g, B⟩ := h
  exact ⟨![f 0, f 2, f 1], g, all_fin (P := fun a => a ≠ 0) (B.f_ne 0) (B.f_ne 2) (B.f_ne 1), B.g_ne,
    orth_fin (B.f_orth 0 2 (by decide)) (B.f_orth 0 1 (by decide)) (B.f_orth 2 1 (by decide)), B.g_orth, B.xy, B.qv, B.pu, B.sw, B.tz⟩

theorem blocks_turn {p q s t : E} (h : Blocks p q s t) : Blocks s t p q := by
  obtain ⟨f, g, B⟩ := h
  exact ⟨g, f, B.g_ne, B.f_ne, B.g_orth, B.f_orth, by rw [real_inner_comm]; exact B.xy, B.sw, B.tz, B.pu, B.qv⟩

theorem bad_three {p q t : Fin 3 → ℤ} (h : BadThree p q t) (h1 : dt p p ≠ 0 ∧ dt p q ^ 2 ≠ dt p p * dt q q ∧ dt p t ^ 2 ≠ dt p p * dt t t) :
    ¬Blocks (real3 p) (real3 q) (real3 p) (real3 t) := by
  have n : dt p q ≠ 0 ∧ dt p t ≠ 0 := by
    constructor <;> intro e <;> have := h.1 <;> rw [e] at this <;> simp at this
  refine (test_free (by rw [dt_real]; exact_mod_cast n.1) (by rw [dt_real]; exact_mod_cast n.2) (diff_real h1.1 h1.2.1) (diff_real h1.1 h1.2.2)).2 ?_
  simp only [dt_real, dd_real]
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩

theorem real3_ne {a : Fin 3 → ℤ} (h : dt a a ≠ 0) : real3 a ≠ 0 := fun e => h (by
  have := dt_real a a; rw [e, inner_zero_left] at this; exact_mod_cast this.symm)

theorem bad_four {p q s t e : Fin 3 → ℤ} (h : BadFour p q s t e) (he : dt e e ≠ 0) : ¬Blocks (real3 p) (real3 q) (real3 s) (real3 t) := by
  rintro ⟨f, g, B⟩
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  have nz : ∀ {a : Fin 3 → ℤ}, 6 / dt a a * dt a a = 6 → dt a a ≠ 0 := fun {a} h e => by rw [e] at h; simp at h
  have H := sum_squares' B (real3_ne (nz h1)) (real3_ne (nz h2)) (real3_ne (nz h3)) (real3_ne (nz h4)) (real3_ne he)
  simp only [dt_real] at H
  have cv : ∀ {a : Fin 3 → ℤ}, 6 / dt a a * dt a a = 6 → ((dt a e : ℤ) : ℝ) ^ 2 / (dt a a : ℝ) = ((6 / dt a a : ℤ) : ℝ) * (dt a e : ℝ) ^ 2 / 6 :=
    fun {a} h => by
    have h' : ((6 / dt a a : ℤ) : ℝ) * (dt a a : ℝ) = 6 := by exact_mod_cast h
    have := nz h
    have n : (dt a a : ℝ) ≠ 0 := by exact_mod_cast this
    rw [div_eq_div_iff n (by norm_num)]; linear_combination (-(dt a e : ℝ) ^ 2) * h'
  rw [cv h1, cv h2, cv h3, cv h4] at H
  have h5' : (18 : ℝ) * dt e e < ((6 / dt p p : ℤ) : ℝ) * (dt p e : ℝ) ^ 2 + ((6 / dt q q : ℤ) : ℝ) * (dt q e : ℝ) ^ 2
    + ((6 / dt s s : ℤ) : ℝ) * (dt s e : ℝ) ^ 2 + ((6 / dt t t : ℤ) : ℝ) * (dt t e : ℝ) ^ 2 := by exact_mod_cast h5
  linarith

theorem yu_self : ∀ i, dt (yuOh i) (yuOh i) ≠ 0 := by decide
theorem yu_diff : ∀ i j, i ≠ j → dt (yuOh i) (yuOh j) ^ 2 ≠ dt (yuOh i) (yuOh i) * dt (yuOh j) (yuOh j) := by decide
theorem dirs_ne : ∀ e, dt (dirs e) (dirs e) ≠ 0 := by decide
theorem cand_inj : ∀ k, ∀ a b : Fin 4, a ≠ b → cand k a ≠ cand k b := by decide

/-- **Inside one colouring of the thirteen rays no four contacts are possible**, repeated or not. -/
theorem cand_impossible (k : Fin 12) {a b c d : Fin 4} (ab : a ≠ b) (cd : c ≠ d) :
    ¬Blocks (real3 (yuOh (cand k a))) (real3 (yuOh (cand k b))) (real3 (yuOh (cand k c))) (real3 (yuOh (cand k d))) := by
  have D : ∀ i j l : Fin 4, i ≠ j → i ≠ l → dt (yuOh (cand k i)) (yuOh (cand k i)) ≠ 0 ∧ _ ∧ _ := fun i j l h h' =>
    ⟨yu_self (cand k i), yu_diff _ _ (cand_inj k i j h), yu_diff _ _ (cand_inj k i l h')⟩
  intro B
  rcases cand_bad k a b c d ab cd with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨e, h⟩
  · exact bad_three h (D _ _ _ ab cd) B
  · exact bad_three h (D _ _ _ ab cd.symm) (blocks_turn (blocks_flip (blocks_turn B)))
  · exact bad_three h (D _ _ _ ab.symm cd) (blocks_flip B)
  · exact bad_three h (D _ _ _ ab.symm cd.symm) (blocks_turn (blocks_flip (blocks_turn (blocks_flip B))))
  · exact bad_four h (dirs_ne e) B

/-! ### The rays in a system -/

variable {V : Type} {x : V → E} {S : Set V} {f g : Fin 3 → V} {p q s t : V}

theorem Copy.orth {k : Fin 13 → V} {U : E ≃ₗᵢ[ℝ] E} (h : Copy x k U) (R : IsRays x) (i j : Fin 13) :
    Orth x (k i) (k j) ↔ dt (yuOh i) (yuOh j) = 0 := by
  obtain ⟨r, hr⟩ := h i; obtain ⟨r', hr'⟩ := h j
  have r0 : r ≠ 0 := by rintro rfl; exact R.ne_zero _ (by rw [hr, zero_smul])
  have r0' : r' ≠ 0 := by rintro rfl; exact R.ne_zero _ (by rw [hr', zero_smul])
  rw [Orth, hr, hr', real_inner_smul_left, real_inner_smul_right, U.inner_map_map, dt_real]
  simp [r0, r0']

theorem Copy.blocks {k : Fin 13 → V} {U : E ≃ₗᵢ[ℝ] E} (h : Copy x k U) (R : IsRays x) {a b c d : Fin 13}
    (B : Blocks (x (k a)) (x (k b)) (x (k c)) (x (k d))) : Blocks (real3 (yuOh a)) (real3 (yuOh b)) (real3 (yuOh c)) (real3 (yuOh d)) := by
  obtain ⟨F, G, B⟩ := B
  have mv : ∀ i (v : E), ⟪x (k i), v⟫_ℝ = 0 → ⟪real3 (yuOh i), U.symm v⟫_ℝ = 0 := fun i v hv => by
    obtain ⟨r, hr⟩ := h i
    have r0 : r ≠ 0 := by rintro rfl; exact R.ne_zero _ (by rw [hr, zero_smul])
    rw [hr, real_inner_smul_left] at hv
    rw [← U.inner_map_map, U.apply_symm_apply]; exact (mul_eq_zero.1 hv).resolve_left r0
  exact ⟨fun i => U.symm (F i), fun i => U.symm (G i), fun i => by simpa using B.f_ne i, fun i => by simpa using B.g_ne i,
    fun i j hij => by rw [U.symm.inner_map_map]; exact B.f_orth i j hij, fun i j hij => by rw [U.symm.inner_map_map]; exact B.g_orth i j hij,
    by rw [U.symm.inner_map_map]; exact B.xy, mv _ _ B.pu, mv _ _ B.qv, mv _ _ B.sw, mv _ _ B.tz⟩

theorem bas_base : ∀ l : Fin 4, ∀ i j : Fin 3, i ≠ j → dt (yuOh (bas l i)) (yuOh (bas l j)) = 0 := by decide

/-- **Forced ones among the thirteen rays cannot carry the four contacts**, for any set `S` that contains the thirteen rays and has a colouring;
`p ≠ q`, `s ≠ t`; `p, q` may coincide with `s, t`. -/
theorem no_contacts_in_yuOh (R : IsRays x) (hS : ∃ c, IsColouring x S c) {k : Fin 13 → V} {U : E ≃ₗᵢ[ℝ] E} (h : Copy x k U) (hk : ∀ i, k i ∈ S)
    {a b c d : Fin 13} (hab : a ≠ b) (hcd : c ≠ d) (ha : ForcedOneIn x S (k a)) (hb : ForcedOneIn x S (k b)) (hc : ForcedOneIn x S (k c))
    (hd : ForcedOneIn x S (k d)) : ¬Blocks (x (k a)) (x (k b)) (x (k c)) (x (k d)) := fun B => by
  obtain ⟨C, hC⟩ := hS
  have key : ∀ i j, k i ∈ C → k j ∈ C → no i j := fun i j hi hj e => by
    have o := (h.orth R i j).2 e
    by_cases hij : k i = k j
    · rw [hij] at o; exact R.ne_zero _ (inner_self_eq_zero.1 o)
    · exact hC.not_orth _ hi _ hj hij o
  have m : ∀ l, ∃ i, k (bas l i) ∈ C := fun l =>
    hC.meets (fun i => k (bas l i)) (fun i j hij => (h.orth R _ _).2 (bas_base l i j hij)) fun i => hk _
  obtain ⟨i0, m0⟩ := m 0; obtain ⟨i1, m1⟩ := m 1; obtain ⟨i2, m2⟩ := m 2; obtain ⟨i3, m3⟩ := m 3
  obtain ⟨n, hn⟩ := cand_covers i0 i1 i2 i3 (key _ _ m0 m1) (key _ _ m0 m2) (key _ _ m0 m3) (key _ _ m1 m2) (key _ _ m1 m3) (key _ _ m2 m3)
  have M : ∀ v, k v ∈ C → ∃ i, v = cand n i := fun v hv => hn v (key _ _ hv m0) (key _ _ hv m1) (key _ _ hv m2) (key _ _ hv m3)
  obtain ⟨a', rfl⟩ := M a (ha.2 C hC); obtain ⟨b', rfl⟩ := M b (hb.2 C hC)
  obtain ⟨c', rfl⟩ := M c (hc.2 C hC); obtain ⟨d', rfl⟩ := M d (hd.2 C hC)
  exact cand_impossible n (fun e => hab (by rw [e])) (fun e => hcd (by rw [e])) (h.blocks R B)

/-- **Section 4 of 049zl**: a ray-critical system with the six-vertex exception (`ContactPartition`, contacts possibly repeated) whose large
group contains the thirteen Yu-Oh rays: at least one of the four contacts is not among the thirteen. -/
theorem contact_outside_yuOh (C : RayCritical x) (P : ContactPartition x S f g p q s t) {k : Fin 13 → V} {U : E ≃ₗᵢ[ℝ] E} (h : Copy x k U)
    (hk : ∀ i, k i ∈ S) : p ∉ Set.range k ∨ q ∉ Set.range k ∨ s ∉ Set.range k ∨ t ∉ Set.range k := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩⟩ := hn
  obtain ⟨F1, F2, F3, F4⟩ := P.forced_contacts C.rays C.uncolourable
  refine no_contacts_in_yuOh C.rays (C.part (P.f_out 0)) h hk (fun e => P.pq C.rays (by rw [e])) (fun e => P.st C.rays (by rw [e])) F1 F2 F3 F4
    ⟨x ∘ f, x ∘ g, fun i => C.rays.ne_zero _, fun i => C.rays.ne_zero _, P.f_base, P.g_base, (P.one_edge 0 0).2 ⟨rfl, rfl⟩,
      (P.u.2 _ P.u.1).2 rfl, (P.v.2 _ P.v.1).2 rfl, (P.w.2 _ P.w.1).2 rfl, (P.z.2 _ P.z.1).2 rfl⟩

/-- `Copy` can be satisfied. -/
theorem copy_self : Copy (fun i => real3 (yuOh i)) id (LinearIsometryEquiv.refl ℝ E) := fun i => ⟨1, by simp⟩

end RepeatedSupports
