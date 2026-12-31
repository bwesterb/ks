import NineRequired.Search
import NineRequired.SignComplete2
import BowTies.Main

/-!
# From rays to signs (027c, "Signs of inner products")

`SignModel`: pairs `p i 0, p i 1` that span `u` and full triples `g j 0, g j 1, g j 2`, unit vectors with positive scalar product
with `u`, all on different lines; every two contexts have a right angle between them except the pairs of pairs excluded by `C`,
which have none.  Such a model gives a successful run of the search, so the four rows are impossible.
-/

open scoped InnerProductSpace
open TriangleRules

set_option linter.unusedSimpArgs false

namespace NineRequired

/-- The sign of a number as a digit. -/
noncomputable def sg (x : ℝ) : ℕ := if x = 0 then 0 else if 0 < x then 1 else 2

theorem sg_lt (x : ℝ) : sg x < 3 := by unfold sg; split_ifs <;> norm_num
theorem sg_zero {x : ℝ} : sg x = 0 ↔ x = 0 := by unfold sg; split_ifs <;> simp_all
theorem sg_one {x : ℝ} : sg x = 1 ↔ 0 < x := by
  unfold sg; split_ifs with h h' <;> simp_all
theorem sg_two {x : ℝ} : sg x = 2 ↔ x < 0 := by
  unfold sg; split_ifs with h h'
  · simp [h]
  · simp [h'.le]
  · simp only [true_iff]; exact lt_of_le_of_ne (not_lt.1 h') h

theorem sg_mul (x y : ℝ) : sg (x * y) = mulD (sg x) (sg y) := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [sg_two.2 hx, sg_two.2 hy, sg_one.2 (mul_pos_of_neg_of_neg hx hy)]; rfl
  · rw [hy, mul_zero, sg_zero.2 rfl, sg_two.2 hx]; rfl
  · rw [sg_two.2 hx, sg_one.2 hy, sg_two.2 (mul_neg_of_neg_of_pos hx hy)]; rfl
  · rw [hx, zero_mul, sg_zero.2 rfl]; simp [mulD]
  · rw [hx, zero_mul, sg_zero.2 rfl]; simp [mulD]
  · rw [hx, zero_mul, sg_zero.2 rfl]; simp [mulD]
  · rw [sg_one.2 hx, sg_two.2 hy, sg_two.2 (mul_neg_of_pos_of_neg hx hy)]; rfl
  · rw [hy, mul_zero, sg_zero.2 rfl, sg_one.2 hx]; rfl
  · rw [sg_one.2 hx, sg_one.2 hy, sg_one.2 (mul_pos hx hy)]; rfl

theorem bal_sum {x a b c : ℝ} (h : x = a + b + c) : bal (sg x) (sg a ||| (sg b ||| sg c)) = true := by
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb <;>
    rcases lt_trichotomy c 0 with hc | hc | hc <;>
    first
    | (rw [sg_two.2 (show x < 0 by linarith)]; simp only [sg_two.2, sg_one.2, sg_zero.2, *]; rfl)
    | (rw [sg_one.2 (show 0 < x by linarith)]; simp only [sg_two.2, sg_one.2, sg_zero.2, *]; rfl)
    | (rw [sg_zero.2 (show x = 0 by linarith)]; simp only [sg_two.2, sg_one.2, sg_zero.2, *]; rfl)
    | (simp only [sg_two.2, sg_one.2, sg_zero.2, *]; simp [bal])

/-! ### The geometry -/

/-- `b` pairs `p i 0, p i 1` and `f` full triples `g j 0, g j 1, g j 2` of rays (numbers of rays; `y` gives unit vectors).
`C i j`: the pairs `i`, `j` are in contact. -/
structure SignModel {V : Type} (y : V → E) (u : E) (b f : ℕ) (p : ℕ → ℕ → V) (g : Fin f → ℕ → V) (C : ℕ → ℕ → Prop) : Prop where
  rays : BowTies.IsRays y
  unit : ∀ a, ‖y a‖ = 1
  p_pos : ∀ i < b, ∀ s < 2, 0 < ⟪u, y (p i s)⟫_ℝ
  g_pos : ∀ j, ∀ s < 3, 0 < ⟪u, y (g j s)⟫_ℝ
  p_orth : ∀ i < b, ⟪y (p i 0), y (p i 1)⟫_ℝ = 0
  p_span : ∀ i < b, u = ⟪u, y (p i 0)⟫_ℝ • y (p i 0) + ⟪u, y (p i 1)⟫_ℝ • y (p i 1)
  g_orth : ∀ j, ∀ s < 3, ∀ t < 3, s ≠ t → ⟪y (g j s), y (g j t)⟫_ℝ = 0
  p_ne : ∀ i < b, ∀ s < 2, ∀ i' < b, ∀ s' < 2, p i s = p i' s' → i = i' ∧ s = s'
  g_ne : ∀ j, ∀ s < 3, ∀ j', ∀ s' < 3, g j s = g j' s' → j = j' ∧ s = s'
  pg_ne : ∀ i < b, ∀ s < 2, ∀ j, ∀ t < 3, p i s ≠ g j t
  pg_con : ∀ i < b, ∀ j, ∃ s < 2, ∃ t < 3, ⟪y (p i s), y (g j t)⟫_ℝ = 0
  gg_con : ∀ j k, j ≠ k → ∃ s < 3, ∃ t < 3, ⟪y (g j s), y (g k t)⟫_ℝ = 0
  pp_con : ∀ i < b, ∀ j < b, i ≠ j → C i j → ∃ s < 2, ∃ t < 2, ⟪y (p i s), y (p j t)⟫_ℝ = 0
  pp_non : ∀ i < b, ∀ j < b, i ≠ j → ¬C i j → ∀ s < 2, ∀ t < 2, ⟪y (p i s), y (p j t)⟫_ℝ ≠ 0

theorem expand {y₀ y₁ y₂ : E} (n₀ : ‖y₀‖ = 1) (n₁ : ‖y₁‖ = 1) (n₂ : ‖y₂‖ = 1) (h01 : ⟪y₀, y₁⟫_ℝ = 0) (h02 : ⟪y₀, y₂⟫_ℝ = 0)
    (h12 : ⟪y₁, y₂⟫_ℝ = 0) (a c : E) : ⟪a, c⟫_ℝ = ⟪a, y₀⟫_ℝ * ⟪c, y₀⟫_ℝ + ⟪a, y₁⟫_ℝ * ⟪c, y₁⟫_ℝ + ⟪a, y₂⟫_ℝ * ⟪c, y₂⟫_ℝ := by
  have ho : Orthonormal ℝ ![y₀, y₁, y₂] := by
    rw [orthonormal_iff_ite]
    have k : ∀ z : E, ‖z‖ = 1 → ⟪z, z⟫_ℝ = 1 := fun z hz => by rw [real_inner_self_eq_norm_sq, hz]; norm_num
    have h10 : ⟪y₁, y₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
    have h20 : ⟪y₂, y₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h02
    have h21 : ⟪y₂, y₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact h12
    intro i j
    fin_cases i <;> fin_cases j <;> simp [k, n₀, n₁, n₂, h01, h02, h12, h10, h20, h21]
  let B := basisOfOrthonormalOfCardEqFinrank ho (by simp)
  have hB : ⇑B = ![y₀, y₁, y₂] := coe_basisOfOrthonormalOfCardEqFinrank ho (by simp)
  let e := B.toOrthonormalBasis (by rw [hB]; exact ho)
  have he : ⇑e = ![y₀, y₁, y₂] := by simp only [e, Module.Basis.coe_toOrthonormalBasis, hB]
  have := e.sum_inner_mul_inner a c
  rw [Fin.sum_univ_three, he] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val] at this
  rw [← this, real_inner_comm c y₀, real_inner_comm c y₁, real_inner_comm c y₂]

/-- **Two pairs that span `u`: two nonpositive scalar products in a diagonal make two of the rays equal** (condition 3). -/
theorem two_pairs {a₁ a₂ b₁ b₂ u : E} (n2 : ‖a₂‖ = 1) (m1 : ‖b₁‖ = 1)
    (ha : u = ⟪u, a₁⟫_ℝ • a₁ + ⟪u, a₂⟫_ℝ • a₂) (hb : u = ⟪u, b₁⟫_ℝ • b₁ + ⟪u, b₂⟫_ℝ • b₂)
    (p1 : 0 < ⟪u, a₁⟫_ℝ) (p2 : 0 < ⟪u, a₂⟫_ℝ) (q1 : 0 < ⟪u, b₁⟫_ℝ) (q2 : 0 < ⟪u, b₂⟫_ℝ)
    (h1 : ⟪a₁, b₁⟫_ℝ ≤ 0) (h2 : ⟪a₂, b₂⟫_ℝ ≤ 0) : b₁ = a₂ := by
  have e1 : ⟪u, b₁⟫_ℝ = ⟪u, a₁⟫_ℝ * ⟪a₁, b₁⟫_ℝ + ⟪u, a₂⟫_ℝ * ⟪a₂, b₁⟫_ℝ := by
    conv_lhs => rw [ha]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e2 : ⟪u, a₂⟫_ℝ = ⟪u, b₁⟫_ℝ * ⟪a₂, b₁⟫_ℝ + ⟪u, b₂⟫_ℝ * ⟪a₂, b₂⟫_ℝ := by
    conv_lhs => rw [hb]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm a₂ b₁, real_inner_comm a₂ b₂]
  set m := ⟪a₂, b₁⟫_ℝ
  have i1 : ⟪u, b₁⟫_ℝ ≤ ⟪u, a₂⟫_ℝ * m := by nlinarith [mul_nonneg p1.le (neg_nonneg.2 h1)]
  have i2 : ⟪u, a₂⟫_ℝ ≤ ⟪u, b₁⟫_ℝ * m := by nlinarith [mul_nonneg q2.le (neg_nonneg.2 h2)]
  have m0 : 0 < m := by
    by_contra hcon
    nlinarith [mul_nonneg p2.le (neg_nonneg.2 (not_lt.1 hcon))]
  have m2 : 1 ≤ m := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos p2 (sub_pos.2 hcon), mul_pos q1 (sub_pos.2 hcon)]
  have hle : m ≤ 1 := by
    have := real_inner_le_norm a₂ b₁
    rwa [n2, m1, one_mul] at this
  have : ⟪a₂, b₁⟫_ℝ = 1 := le_antisymm hle m2
  exact ((inner_eq_one_iff_of_norm_eq_one n2 m1).1 this).symm

variable {V : Type} {y : V → E} {u : E} {b f : ℕ} {p : ℕ → ℕ → V} {g : Fin f → ℕ → V} {C : ℕ → ℕ → Prop}

/-- The sign between two rays. -/
noncomputable def ds (y : V → E) (a c : V) : ℕ := sg ⟪y a, y c⟫_ℝ

theorem ds_comm (a c : V) : ds y a c = ds y c a := by unfold ds; rw [real_inner_comm]
theorem ds_lt (a c : V) : ds y a c < 3 := sg_lt _
theorem ds_zero {a c : V} : ds y a c = 0 ↔ ⟪y a, y c⟫_ℝ = 0 := sg_zero

/-- The signs of a ray against a full triple. -/
noncomputable def rcd (y : V → E) (g : ℕ → V) (a : V) : ℕ := cd (ds y a (g 0)) (ds y a (g 1)) (ds y a (g 2))

theorem rcd_lt (g : ℕ → V) (a : V) : rcd y g a < 27 := cd_lt (ds_lt _ _) (ds_lt _ _) (ds_lt _ _)

theorem dgt_rcd (g : ℕ → V) (a : V) : ∀ t < 3, dgt (rcd y g a) t = ds y a (g t) := by
  intro t ht
  have h0 := ds_lt (y := y) a (g 0); have h1 := ds_lt (y := y) a (g 1); have h2 := ds_lt (y := y) a (g 2)
  unfold dgt rcd cd
  interval_cases t <;> norm_num <;> omega

set_option linter.unusedVariables false in
theorem third {s t : ℕ} (hs : s < 3) (ht : t < 3) (hst : s ≠ t) : ∃ r < 3, r ≠ s ∧ r ≠ t := by
  by_cases h0 : 0 ≠ s ∧ 0 ≠ t
  · exact ⟨0, by norm_num, h0⟩
  by_cases h1 : 1 ≠ s ∧ 1 ≠ t
  · exact ⟨1, by norm_num, h1⟩
  · exact ⟨2, by norm_num, by omega, by omega⟩

namespace SignModel
variable (M : SignModel y u b f p g C)
include M

theorem no_ring {a c e d : V} (ac : a ≠ e) (bd : c ≠ d) (h1 : ⟪y a, y c⟫_ℝ = 0) (h2 : ⟪y c, y e⟫_ℝ = 0) (h3 : ⟪y e, y d⟫_ℝ = 0)
    (h4 : ⟪y d, y a⟫_ℝ = 0) : False := BowTies.no_ring_of_four M.rays ac bd h1 h2 h3 h4

theorem bal_g (j : Fin f) (a c : V) : bal (ds y a c) (orD (rcd y (g j) a) (rcd y (g j) c)) = true := by
  have h := expand (M.unit (g j 0)) (M.unit (g j 1)) (M.unit (g j 2)) (M.g_orth j 0 (by norm_num) 1 (by norm_num) (by norm_num))
    (M.g_orth j 0 (by norm_num) 2 (by norm_num) (by norm_num)) (M.g_orth j 1 (by norm_num) 2 (by norm_num) (by norm_num)) (y a) (y c)
  have := bal_sum h
  rw [sg_mul, sg_mul, sg_mul] at this
  unfold orD rcd
  rw [cd_0 (ds_lt _ _), cd_0 (ds_lt _ _), cd_1 (ds_lt _ _) (ds_lt _ _), cd_1 (ds_lt _ _) (ds_lt _ _), cd_2 (ds_lt _ _) (ds_lt _ _),
    cd_2 (ds_lt _ _) (ds_lt _ _)]
  exact this

/-- A plus against every full triple. -/
theorem plus_g (j : Fin f) {a : V} (ha : 0 < ⟪u, y a⟫_ℝ) : ∃ t < 3, ds y a (g j t) = 1 := by
  by_contra hcon
  push Not at hcon
  have hn : ∀ t < 3, ⟪y a, y (g j t)⟫_ℝ ≤ 0 := fun t ht => not_lt.1 fun h => hcon t ht (sg_one.2 h)
  have h := expand (M.unit (g j 0)) (M.unit (g j 1)) (M.unit (g j 2)) (M.g_orth j 0 (by norm_num) 1 (by norm_num) (by norm_num))
    (M.g_orth j 0 (by norm_num) 2 (by norm_num) (by norm_num)) (M.g_orth j 1 (by norm_num) 2 (by norm_num) (by norm_num)) u (y a)
  have p0 := M.g_pos j 0 (by norm_num); have p1 := M.g_pos j 1 (by norm_num); have p2 := M.g_pos j 2 (by norm_num)
  nlinarith [mul_nonneg p0.le (neg_nonneg.2 (hn 0 (by norm_num))), mul_nonneg p1.le (neg_nonneg.2 (hn 1 (by norm_num))),
    mul_nonneg p2.le (neg_nonneg.2 (hn 2 (by norm_num)))]

/-- A plus against every pair. -/
theorem plus_p {i : ℕ} (hi : i < b) {a : V} (ha : 0 < ⟪u, y a⟫_ℝ) : ∃ s < 2, 0 < ⟪y (p i s), y a⟫_ℝ := by
  by_contra hcon
  push Not at hcon
  have h : ⟪u, y a⟫_ℝ = ⟪u, y (p i 0)⟫_ℝ * ⟪y (p i 0), y a⟫_ℝ + ⟪u, y (p i 1)⟫_ℝ * ⟪y (p i 1), y a⟫_ℝ := by
    conv_lhs => rw [M.p_span i hi]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have p0 := M.p_pos i hi 0 (by norm_num); have p1 := M.p_pos i hi 1 (by norm_num)
  nlinarith [mul_nonneg p0.le (neg_nonneg.2 (hcon 0 (by norm_num))), mul_nonneg p1.le (neg_nonneg.2 (hcon 1 (by norm_num)))]

/-- A ray outside a full triple is orthogonal to at most one of its rays. -/
theorem uniq_g {j : Fin f} {a : V} (ha : ∀ t < 3, a ≠ g j t) {s t : ℕ} (hs : s < 3) (ht : t < 3) (h1 : ⟪y a, y (g j s)⟫_ℝ = 0)
    (h2 : ⟪y a, y (g j t)⟫_ℝ = 0) : s = t := by
  by_contra hst
  obtain ⟨r, hr, h3, h4⟩ := third hs ht hst
  exact M.no_ring (ha r hr) (fun h => hst (M.g_ne j s hs j t ht h).2) h1 (M.g_orth j s hs r hr (Ne.symm h3))
    (M.g_orth j r hr t ht h4) (by rw [real_inner_comm]; exact h2)

/-- A ray with positive height is orthogonal to at most one ray of a pair. -/
theorem uniq_p {i : ℕ} (hi : i < b) {a : V} (ha : 0 < ⟪u, y a⟫_ℝ) {s t : ℕ} (hs : s < 2) (ht : t < 2) (h1 : ⟪y (p i s), y a⟫_ℝ = 0)
    (h2 : ⟪y (p i t), y a⟫_ℝ = 0) : s = t := by
  by_contra hst
  obtain ⟨r, hr, h⟩ := M.plus_p hi ha
  have : r = s ∨ r = t := by omega
  rcases this with rfl | rfl <;> linarith

/-- The code of the matrix between two pairs. -/
theorem pair_code {i j : ℕ} (hi : i < b) (hj : j < b) (hij : i ≠ j) : ∃ c < 9, (C i j → c < 4) ∧ (¬C i j → 4 ≤ c) ∧
    ∀ s < 2, ∀ t < 2, dig c s t = ds y (p i s) (p j t) := by
  -- at most one entry is nonpositive
  have key : ∀ s < 2, ∀ t < 2, ∀ s' < 2, ∀ t' < 2, ⟪y (p i s), y (p j t)⟫_ℝ ≤ 0 → ⟪y (p i s'), y (p j t')⟫_ℝ ≤ 0 → s = s' ∧ t = t' := by
    have col : ∀ t < 2, ∀ s < 2, ∀ s' < 2, ⟪y (p i s), y (p j t)⟫_ℝ ≤ 0 → ⟪y (p i s'), y (p j t)⟫_ℝ ≤ 0 → s = s' := by
      intro t ht s hs s' hs' h1 h2
      by_contra hne
      obtain ⟨r, hr, h⟩ := M.plus_p hi (M.p_pos j hj t ht)
      have : r = s ∨ r = s' := by omega
      rcases this with rfl | rfl <;> linarith
    have row : ∀ s < 2, ∀ t < 2, ∀ t' < 2, ⟪y (p i s), y (p j t)⟫_ℝ ≤ 0 → ⟪y (p i s), y (p j t')⟫_ℝ ≤ 0 → t = t' := by
      intro s hs t ht t' ht' h1 h2
      by_contra hne
      obtain ⟨r, hr, h⟩ := M.plus_p hj (M.p_pos i hi s hs)
      rw [real_inner_comm] at h
      have : r = t ∨ r = t' := by omega
      rcases this with rfl | rfl <;> linarith
    have sp : ∀ k < b, ∀ s < 2, ∀ s' < 2, s ≠ s' → u = ⟪u, y (p k s)⟫_ℝ • y (p k s) + ⟪u, y (p k s')⟫_ℝ • y (p k s') := by
      intro k hk s hs s' hs' hne
      have h := M.p_span k hk
      interval_cases s <;> interval_cases s' <;> first | exact absurd rfl hne | exact h | (rw [add_comm]; exact h)
    intro s hs t ht s' hs' t' ht' h1 h2
    by_cases hs1 : s = s'
    · subst hs1; exact ⟨rfl, row s hs t ht t' ht' h1 h2⟩
    · by_cases ht1 : t = t'
      · subst ht1; exact absurd (col t ht s hs s' hs' h1 h2) hs1
      · exfalso
        have e := two_pairs (M.unit _) (M.unit _) (sp i hi s hs s' hs' hs1) (sp j hj t ht t' ht' ht1) (M.p_pos i hi s hs)
          (M.p_pos i hi s' hs') (M.p_pos j hj t ht) (M.p_pos j hj t' ht') h1 h2
        have : p i s' ≠ p j t := fun h => hij (M.p_ne i hi s' hs' j hj t ht h).1
        exact M.rays.not_parallel _ _ this 1 (by rw [one_smul]; exact e)
  have dd : ∀ s < 2, ∀ t < 2, ∀ s' < 2, ∀ t' < 2, dig (s + 2 * t) s' t' = (if s' = s ∧ t' = t then 0 else 1) ∧
      dig (4 + (s + 2 * t)) s' t' = (if s' = s ∧ t' = t then 2 else 1) ∧ dig 8 s' t' = 1 := by decide
  by_cases hC : C i j
  · obtain ⟨s, hs, t, ht, h0⟩ := M.pp_con i hi j hj hij hC
    refine ⟨s + 2 * t, by omega, fun _ => by omega, fun h => absurd hC h, fun s' hs' t' ht' => ?_⟩
    rw [(dd s hs t ht s' hs' t' ht').1]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact (ds_zero.2 h0).symm
    · exact (sg_one.2 (not_le.1 fun h' => h (key s' hs' t' ht' s hs t ht h' h0.le))).symm
  · have hz := M.pp_non i hi j hj hij hC
    by_cases hneg : ∃ s < 2, ∃ t < 2, ⟪y (p i s), y (p j t)⟫_ℝ < 0
    · obtain ⟨s, hs, t, ht, h0⟩ := hneg
      refine ⟨4 + (s + 2 * t), by omega, fun h => absurd h hC, fun _ => by omega, fun s' hs' t' ht' => ?_⟩
      rw [(dd s hs t ht s' hs' t' ht').2.1]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; exact (sg_two.2 h0).symm
      · exact (sg_one.2 (not_le.1 fun h' => h (key s' hs' t' ht' s hs t ht h' h0.le))).symm
    · push Not at hneg
      refine ⟨8, by omega, fun h => absurd h hC, fun _ => by omega, fun s' hs' t' ht' => ?_⟩
      rw [(dd 0 (by norm_num) 0 (by norm_num) s' hs' t' ht').2.2]
      exact (sg_one.2 (lt_of_le_of_ne (hneg s' hs' t' ht') (Ne.symm (hz s' hs' t' ht')))).symm

/-- The matrix between two full triples is in the table. -/
theorem mat_gg {j k : Fin f} (hjk : j ≠ k) : ∃ n < 126, (∀ s < 3, row33 n s = rcd y (g k) (g j s)) ∧
    ∀ t < 3, col33 n t = rcd y (g j) (g k t) := by
  obtain ⟨s₀, hs₀, t₀, ht₀, h0⟩ := M.gg_con j k hjk
  have ne : ∀ s < 3, ∀ t < 3, g j s ≠ g k t := fun s hs t ht h => hjk (M.g_ne j s hs k t ht h).1
  have uni : ∀ s < 3, ∀ t < 3, ⟪y (g j s), y (g k t)⟫_ℝ = 0 → s = s₀ ∧ t = t₀ := by
    intro s hs t ht h
    by_cases h1 : s = s₀
    · subst h1; exact ⟨rfl, M.uniq_g (ne s hs) ht ht₀ h h0⟩
    · by_cases h2 : t = t₀
      · subst h2
        exact absurd (M.uniq_g (fun s hs => (ne s hs t ht).symm) hs hs₀ (by rw [real_inner_comm]; exact h)
          (by rw [real_inner_comm]; exact h0)) h1
      · exfalso
        exact M.no_ring (a := g j s) (c := g k t) (e := g k t₀) (d := g j s₀) (ne s hs t₀ ht₀) (ne s₀ hs₀ t ht).symm h
          (M.g_orth k t ht t₀ ht₀ h2) (by rw [real_inner_comm]; exact h0) (M.g_orth j s₀ hs₀ s hs (Ne.symm h1))
  have dz : ∀ s < 3, ∀ t < 3, (Nat.beq (ds y (g j s) (g k t)) 0) = (Nat.beq s s₀ && Nat.beq t t₀) := by
    intro s hs t ht
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, ds_zero]
    exact ⟨uni s hs t ht, fun ⟨h1, h2⟩ => by rw [h1, h2]; exact h0⟩
  have hfull : full33 (rcd y (g k) (g j 0)) (rcd y (g k) (g j 1)) (rcd y (g k) (g j 2)) = true := by
    have pr : ∀ s < 3, ∃ t < 3, ds y (g j s) (g k t) = 1 := fun s hs => M.plus_g k (M.g_pos j s hs)
    have pc : ∀ t < 3, ∃ s < 3, ds y (g j s) (g k t) = 1 := fun t ht => by
      obtain ⟨s, hs, h⟩ := M.plus_g j (M.g_pos k t ht)
      exact ⟨s, hs, by rw [ds_comm]; exact h⟩
    have b0 : ∀ s < 3, ∀ s' < 3, s ≠ s' → bal 0 (orD (rcd y (g k) (g j s)) (rcd y (g k) (g j s'))) = true := fun s hs s' hs' h => by
      have := M.bal_g k (g j s) (g j s')
      rwa [ds_zero.2 (M.g_orth j s hs s' hs' h)] at this
    unfold full33
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq, beq_iff_eq]
    have any' : ∀ s < 3, ∃ t, t < 3 ∧ dgt (rcd y (g k) (g j s)) t = 1 := fun s hs => by
      obtain ⟨t, ht, h⟩ := pr s hs
      exact ⟨t, ht, by rw [dgt_rcd _ _ t ht]; exact h⟩
    refine ⟨⟨s₀, hs₀, t₀, ht₀, fun s hs t ht => ?_⟩, ⟨b0 0 (by norm_num) 1 (by norm_num) (by norm_num), b0 0 (by norm_num) 2 (by norm_num)
      (by norm_num), b0 1 (by norm_num) 2 (by norm_num) (by norm_num)⟩, ⟨any' 0 (by norm_num), any' 1 (by norm_num), any' 2 (by norm_num)⟩,
      fun t ht => ?_⟩
    · rw [← dz s hs t ht]
      interval_cases s <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> rw [dgt_rcd _ _ t ht]
    · rw [dgt_rcd _ _ t ht, dgt_rcd _ _ t ht, dgt_rcd _ _ t ht]
      obtain ⟨s, hs, h⟩ := pc t ht
      interval_cases s
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  obtain ⟨n, hn, h1, h2, h3, h4⟩ := T33_complete (rcd_lt _ _) (rcd_lt _ _) (rcd_lt _ _) hfull
  refine ⟨n, hn, fun s hs => ?_, fun t ht => ?_⟩
  · interval_cases s
    · exact h1
    · exact h2
    · exact h3
  · rw [h4 t ht, dgt_rcd _ _ t ht, dgt_rcd _ _ t ht, dgt_rcd _ _ t ht]
    unfold rcd
    rw [ds_comm (g k t), ds_comm (g k t), ds_comm (g k t)]

/-- The matrix between a pair and a full triple is in the list. -/
theorem mat_pg {i : ℕ} (hi : i < b) (j : Fin f) : ∃ x ∈ L23, r0 x = rcd y (g j) (p i 0) ∧ r1 x = rcd y (g j) (p i 1) ∧ slot x < 2 ∧
    colm x < 3 ∧ ⟪y (p i (slot x)), y (g j (colm x))⟫_ℝ = 0 := by
  obtain ⟨s₀, hs₀, t₀, ht₀, h0⟩ := M.pg_con i hi j
  have uni : ∀ s < 2, ∀ t < 3, ⟪y (p i s), y (g j t)⟫_ℝ = 0 → s = s₀ ∧ t = t₀ := by
    intro s hs t ht h
    by_cases h1 : s = s₀
    · subst h1; exact ⟨rfl, M.uniq_g (M.pg_ne i hi s hs j) ht ht₀ h h0⟩
    · by_cases h2 : t = t₀
      · subst h2
        exact absurd (M.uniq_p hi (M.g_pos j t ht) hs hs₀ h h0) h1
      · exfalso
        have hp : ⟪y (p i s₀), y (p i s)⟫_ℝ = 0 := by
          have := M.p_orth i hi
          have : (s₀ = 0 ∧ s = 1) ∨ (s₀ = 1 ∧ s = 0) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · assumption
          · rw [real_inner_comm]; assumption
        exact M.no_ring (a := p i s) (c := g j t) (e := g j t₀) (d := p i s₀) (M.pg_ne i hi s hs j t₀ ht₀)
          (M.pg_ne i hi s₀ hs₀ j t ht).symm h (M.g_orth j t ht t₀ ht₀ h2) (by rw [real_inner_comm]; exact h0) hp
  have dz : ∀ s < 2, ∀ t < 3, (Nat.beq (ds y (p i s) (g j t)) 0) = (Nat.beq s s₀ && Nat.beq t t₀) := by
    intro s hs t ht
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, ds_zero]
    exact ⟨uni s hs t ht, fun ⟨h1, h2⟩ => by rw [h1, h2]; exact h0⟩
  have hfull : full23 (rcd y (g j) (p i 0)) (rcd y (g j) (p i 1)) s₀ t₀ = true := by
    have any' : ∀ s < 2, ∃ t, t < 3 ∧ dgt (rcd y (g j) (p i s)) t = 1 := fun s hs => by
      obtain ⟨t, ht, h⟩ := M.plus_g j (M.p_pos i hi s hs)
      exact ⟨t, ht, by rw [dgt_rcd _ _ t ht]; exact h⟩
    unfold full23
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq, beq_iff_eq]
    refine ⟨fun s hs t ht => ?_, ?_, ⟨any' 0 (by norm_num), any' 1 (by norm_num)⟩, fun t ht => ?_⟩
    · rw [← dz s hs t ht]
      interval_cases s <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> rw [dgt_rcd _ _ t ht]
    · have := M.bal_g j (p i 0) (p i 1)
      rwa [ds_zero.2 (M.p_orth i hi)] at this
    · rw [dgt_rcd _ _ t ht, dgt_rcd _ _ t ht]
      obtain ⟨s, hs, h⟩ := M.plus_p hi (M.g_pos j t ht)
      interval_cases s
      · exact Or.inl (sg_one.2 h)
      · exact Or.inr (sg_one.2 h)
  obtain ⟨x, hx, h1, h2, h3, h4⟩ := L23_complete (rcd_lt _ _) (rcd_lt _ _) hs₀ ht₀ hfull
  exact ⟨x, hx, h1, h2, by omega, by omega, by rw [h3, h4]; exact h0⟩

/-- The set of matrices that fit a ray contains the true one. -/
theorem bit_ray {j k : Fin f} {n : ℕ} (hn : n < 126) (hr : ∀ s < 3, row33 n s = rcd y (g k) (g j s))
    (hc : ∀ t < 3, col33 n t = rcd y (g j) (g k t)) (a : V) : (TRm (rcd y (g j) a) (rcd y (g k) a)).testBit n = true := by
  refine TR_complete _ (rcd_lt _ _) _ (rcd_lt _ _) n hn ?_
  unfold rowOK
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_range] at ht
  rw [Bool.and_eq_true, dgt_rcd _ _ t ht, dgt_rcd _ _ t ht, hr t ht, hc t ht]
  exact ⟨M.bal_g j a (g k t), M.bal_g k a (g j t)⟩

/-- `arr` holds the matrices between the pairs. -/
def Good (_ : SignModel y u b f p g C) (arr : List (List ℕ)) : Prop := ∀ i < b, ∀ j < b, i ≠ j → ent arr i j < 9 ∧
  ∀ s < 2, ∀ t < 2, dig (ent arr i j) s t = ds y (p i s) (p j t)

theorem adjE_sound {arr : List (List ℕ)} (hG : M.Good arr) {i j s t : ℕ} (hi : i < b) (hj : j < b) (hs : s < 2) (ht : t < 2)
    (h : adjE arr i s j t = true) : ⟪y (p i s), y (p j t)⟫_ℝ = 0 := by
  unfold adjE at h
  by_cases hij : i = j
  · subst hij
    rw [show Nat.beq i i = true from Nat.beq_refl i, Bool.cond_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at h
    have := M.p_orth i hi
    have : (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · assumption
    · rw [real_inner_comm]; assumption
  · have hb : Nat.beq i j = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hij
    rw [hb, Bool.cond_false] at h
    refine ds_zero.1 ?_
    rw [← (hG i hi j hj hij).2 s hs t ht]
    unfold dig
    rw [h, Bool.cond_true]

/-- **The search finds every model** (with the columns of the full triples numbered in the order of first contact). -/
theorem refute_sound {arr : List (List ℕ)} (hG : M.Good arr)
    (hcanon : ∀ j, ∀ i < b, ∀ s < 2, ∀ t < 3, ⟪y (p i s), y (g j t)⟫_ℝ = 0 → t = 0 ∨
      ∃ i' < i, ∃ s' < 2, ∃ t' < 3, ⟪y (p i' s'), y (g j t')⟫_ℝ = 0 ∧ t ≤ t' + 1)
    (h : refute b f arr = true) : False := by
  classical
  have hx' := fun (j : Fin f) (i : ℕ) (hi : i < b) => M.mat_pg hi j
  choose! x xL x0 x1 xs xc xz using hx'
  have hK := fun (j k : Fin f) (hjk : j ≠ k) => M.mat_gg hjk
  choose! K Kn Kr Kc using hK
  have uniP : ∀ j, ∀ i < b, ∀ s < 2, ∀ t < 3, ⟪y (p i s), y (g j t)⟫_ℝ = 0 → t = colm (x j i) := by
    intro j i hi s hs t ht h0
    by_contra hne
    by_cases h1 : s = slot (x j i)
    · subst h1; exact hne (M.uniq_g (M.pg_ne i hi _ hs j) ht (xc j i hi) h0 (xz j i hi))
    · have hp : ⟪y (p i (slot (x j i))), y (p i s)⟫_ℝ = 0 := by
        have h2 := M.p_orth i hi
        have h3 := xs j i hi
        generalize slot (x j i) = s₀ at h1 h3
        have : (s₀ = 0 ∧ s = 1) ∨ (s₀ = 1 ∧ s = 0) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · assumption
        · rw [real_inner_comm]; assumption
      exact M.no_ring (a := p i s) (c := g j t) (e := g j (colm (x j i))) (d := p i (slot (x j i))) (M.pg_ne i hi s hs j _ (xc j i hi))
        (M.pg_ne i hi _ (xs j i hi) j t ht).symm h0 (M.g_orth j t ht _ (xc j i hi) hne) (by rw [real_inner_comm]; exact xz j i hi) hp
  let X : Fin f → List ℕ := fun j => (List.range b).map (x j)
  have Xget : ∀ j i, i < b → (X j).getD i 0 = x j i := by
    intro j i hi
    rw [List.getD_eq_getElem _ _ (by simp [X, hi])]; simp [X]
  -- profiles are found
  have hprof : ∀ j, X j ∈ profs arr b b 0 [] := by
    intro j
    have key : ∀ n i, i + n = b → X j ∈ profs arr b n i ((List.range i).map (x j)) := by
      intro n
      induction n with
      | zero => intro i hi; simp only [profs, List.mem_singleton, X]; rw [← hi, add_zero]
      | succ n ih =>
        intro i hi
        simp only [profs, List.mem_flatMap, List.mem_filter]
        have hib : i < b := by omega
        have gx : ∀ k < i, ((List.range i).map (x j)).getD k 0 = x j k := by
          intro k hk
          rw [List.getD_eq_getElem _ _ (by simp [hk])]; simp
        refine ⟨x j i, ⟨xL j i hib, ?_⟩, ?_⟩
        · unfold stepOK
          rw [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Nat.beq_eq, List.any_eq_true]
          constructor
          · rcases hcanon j i hib _ (xs j i hib) _ (xc j i hib) (xz j i hib) with h | ⟨i', hi', s', hs', t', ht', h1, h2⟩
            · exact Or.inl h
            · right
              refine ⟨x j i', List.mem_map.2 ⟨i', List.mem_range.2 hi', rfl⟩, ?_⟩
              rw [Nat.ble_eq, ← uniP j i' (by omega) s' hs' t' ht' h1]; exact h2
          · intro k hk
            rw [List.mem_range] at hk
            have hkb : k < b := by omega
            rw [gx k hk, Bool.and_eq_true]
            have G := hG k hkb i hib hk.ne
            constructor
            · refine TP_complete _ G.1 _ (xL j k hkb) _ (xL j i hib) ?_ ?_ ?_ ?_ <;>
                (rw [G.2 _ (by norm_num) _ (by norm_num)]; simp only [x0 j k hkb, x1 j k hkb, x0 j i hib, x1 j i hib]; exact M.bal_g j _ _)
            · rw [Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true', ← Bool.not_eq_true, ← Bool.not_eq_true, Nat.beq_eq,
                ← not_and_or]
              rintro ⟨hcol, hcom⟩
              unfold common at hcom
              rw [List.any_eq_true] at hcom
              obtain ⟨m, hm, hcom⟩ := hcom
              rw [List.mem_range] at hm
              have fin : ∀ r < 2, adjE arr k (slot (x j k)) m r = true → adjE arr i (slot (x j i)) m r = true → False := by
                intro r hr h1 h2
                have a1 := M.adjE_sound hG hkb hm (xs j k hkb) hr h1
                have a2 := M.adjE_sound hG hib hm (xs j i hib) hr h2
                have z1 := xz j k hkb
                have z2 := xz j i hib
                rw [← hcol] at z2
                exact M.no_ring (a := p k (slot (x j k))) (c := p m r) (e := p i (slot (x j i))) (d := g j (colm (x j k)))
                  (fun h => hk.ne (M.p_ne k hkb _ (xs j k hkb) i hib _ (xs j i hib) h).1) (M.pg_ne m hm r hr j _ (xc j k hkb)) a1
                  (by rw [real_inner_comm]; exact a2) z2 (by rw [real_inner_comm]; exact z1)
              simp only [Bool.or_eq_true, Bool.and_eq_true] at hcom
              rcases hcom with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact fin 0 (by norm_num) h1 h2
              · exact fin 1 (by norm_num) h1 h2
        · have := ih (i + 1) (by omega)
          rwa [List.range_succ, List.map_append, List.map_singleton] at this
    simpa using key b 0 (by omega)
  -- two full triples
  have H2 : ∀ j k, j ≠ k → (opt arr b (X j) (X k)).testBit (K j k) = true := by
    intro j k hjk
    have n126 := Kn j k hjk
    have hA : ∀ (l : List ℕ) (m : ℕ), (∀ i ∈ l, i < b) → m.testBit (K j k) = true →
        (optA (l.map (x j)) (l.map (x k)) m).testBit (K j k) = true := by
      intro l
      induction l with
      | nil => intro m _ h; simpa [optA] using h
      | cons i l ih =>
        intro m hl hm
        have hib := hl i (by simp)
        have m0 : Nat.beq m 0 = false := by
          rw [← Bool.not_eq_true, Nat.beq_eq]; rintro rfl; simp at hm
        simp only [List.map_cons, optA, m0, Bool.cond_false]
        refine ih _ (fun i' h' => hl i' (by simp [h'])) ?_
        change ((m &&& _) &&& _).testBit _ = true
        rw [Nat.testBit_and, Nat.testBit_and, hm, x0 j i hib, x0 k i hib, x1 j i hib, x1 k i hib,
          M.bit_ray n126 (Kr j k hjk) (Kc j k hjk), M.bit_ray n126 (Kr j k hjk) (Kc j k hjk)]
        rfl
    have hB : ∀ (l : List ℕ) (m : ℕ), (∀ e ∈ l, e < b * b) → m.testBit (K j k) = true →
        (optB arr b (X j) (X k) l m).testBit (K j k) = true := by
      intro l
      induction l with
      | nil => intro m _ h; simpa [optB] using h
      | cons e l ih =>
        intro m hl hm
        have he := hl e (by simp)
        have hb0 : 0 < b := by rcases Nat.eq_zero_or_pos b with h | h; · simp [h] at he
                               · exact h
        have e1 : e / b < b := Nat.div_lt_of_lt_mul he
        have e2 : e % b < b := Nat.mod_lt _ hb0
        simp only [optB]
        refine ih _ (fun i' h' => hl i' (by simp [h'])) ?_
        rw [Xget j _ e1, Xget k _ e2]
        cases hadj : adjE arr (e / b) (slot (x j (e / b))) (e % b) (slot (x k (e % b))) with
        | false => exact hm
        | true =>
          rw [Bool.cond_true]
          change (m &&& _).testBit _ = true
          rw [Nat.testBit_and, hm, Bool.true_and]
          refine TZ_complete _ (xc j _ e1) _ (xc k _ e2) _ n126 ?_
          rw [Kr j k hjk _ (xc j _ e1), dgt_rcd _ _ _ (xc k _ e2)]
          intro h0
          have a1 := M.adjE_sound hG e1 e2 (xs j _ e1) (xs k _ e2) hadj
          have z1 := xz j _ e1
          have z2 := xz k _ e2
          exact M.no_ring (a := p (e / b) (slot (x j (e / b)))) (c := p (e % b) (slot (x k (e % b)))) (e := g k (colm (x k (e % b))))
            (d := g j (colm (x j (e / b)))) (M.pg_ne _ e1 _ (xs j _ e1) k _ (xc k _ e2)) (M.pg_ne _ e2 _ (xs k _ e2) j _ (xc j _ e1))
            a1 z2 (by rw [real_inner_comm]; exact ds_zero.1 h0) (by rw [real_inner_comm]; exact z1)
    have hQ : noQuad b (X j) (X k) = true := by
      unfold noQuad
      rw [List.all_eq_true]
      intro i hi
      rw [List.all_eq_true]
      intro i' hi'
      rw [List.mem_range] at hi hi'
      have hb' : i' < b := by omega
      rw [Xget j i hi, Xget k i hi, Xget j i' hb', Xget k i' hb', Bool.not_eq_true', ← Bool.not_eq_true]
      simp only [Bool.and_eq_true, Nat.beq_eq]
      rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have z1 := xz j i hi; have z2 := xz k i hi; have z3 := xz j i' hb'; have z4 := xz k i' hb'
      rw [← h1] at z2; rw [← h2, ← h4] at z4; rw [← h3] at z3
      exact M.no_ring (a := p i (slot (x j i))) (c := g j (colm (x j i))) (e := p i' (slot (x j i'))) (d := g k (colm (x k i)))
        (fun h => hi'.ne' (M.p_ne i hi _ (xs j i hi) i' hb' _ (xs j i' hb') h).1)
        (fun h => hjk (M.g_ne j _ (xc j i hi) k _ (xc k i hi) h).1) z1 (by rw [real_inner_comm]; exact z3) z4
        (by rw [real_inner_comm]; exact z2)
    unfold opt optC
    have a := hA (List.range b) (2 ^ 128 - 1) (fun i hi => List.mem_range.1 hi) (by
      rw [Nat.testBit_two_pow_sub_one]; simp; omega)
    have m0 : Nat.beq (optA (X j) (X k) (2 ^ 128 - 1)) 0 = false := by
      rw [← Bool.not_eq_true, Nat.beq_eq]; intro h; simp only [X] at h; rw [h] at a; simp at a
    rw [m0, hQ, Bool.cond_false, Bool.cond_true]
    exact hB _ _ (fun e he => List.mem_range.1 he) a
  -- three full triples
  have H3 : ∀ j k l, j ≠ k → j ≠ l → k ≠ l → tri3 (K j k) (K j l) (K k l) = true := by
    intro j k l hjk hjl hkl
    unfold tri3
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    constructor <;> intro s hs <;> rw [List.mem_range] at hs
    · rw [Kr j k hjk s hs, Kr j l hjl s hs]
      exact M.bit_ray (Kn k l hkl) (Kr k l hkl) (Kc k l hkl) _
    · rw [Kc j k hjk s hs, Kr k l hkl s hs]
      exact M.bit_ray (Kn j l hjl) (Kr j l hjl) (Kc j l hjl) _
  exact srch_sound (X := X) (K := K) H2 H3 f [] _ Finset.univ List.nodup_nil (by simp) (by simp) (fun j _ => hprof j) h

end SignModel

end NineRequired
