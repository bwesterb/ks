import TwoGrams.Far
import ThreeContacts.Main

/-! # Small relative rotations: section 3 of 078b -/

open scoped InnerProductSpace Topology
open Filter TriangleRules ThreeSquares RamseyTest

namespace TwoGrams

/-- `R` moves no unit vector by more than `ε`. -/
def Small (ε : ℝ) (R : E ≃ₗᵢ[ℝ] E) : Prop := ∀ p, ‖R p - p‖ ≤ ε * ‖p‖

theorem Small.symm {ε : ℝ} {R : E ≃ₗᵢ[ℝ] E} (h : Small ε R) : Small ε R.symm := fun p => by
  have := h (R.symm p)
  rwa [R.apply_symm_apply, R.symm.norm_map, norm_sub_rev] at this

theorem Rot.symm {R : E ≃ₗᵢ[ℝ] E} (h : Rot R) : Rot R.symm := fun p q => by
  apply R.injective
  rw [R.apply_symm_apply, h, R.apply_symm_apply, R.apply_symm_apply]

/-- A rotation about `h`. -/
theorem about {R : E ≃ₗᵢ[ℝ] E} (r : Rot R) {h u : E} (uh : ⟪h, h⟫_ℝ = 1) (uu : ⟪u, u⟫_ℝ = 1) (o : ⟪h, u⟫_ℝ = 0) (fix : R h = h) :
    ∃ c s : ℝ, c = ⟪R u, u⟫_ℝ ∧ s = ⟪R u, cr h u⟫_ℝ ∧ c ^ 2 + s ^ 2 = 1 ∧ ∀ p, R p = ⟪h, p⟫_ℝ • h + c • (p - ⟪h, p⟫_ℝ • h) + s • cr h p := by
  have fr := frame_cr uh uu o
  have o1 : ⟪h, R u⟫_ℝ = 0 := by
    have := R.inner_map_map h u
    rwa [fix, o] at this
  have e := fr.expand (R u)
  rw [o1, zero_smul, zero_add, real_inner_comm (R u) u, real_inner_comm (R u) (cr h u)] at e
  refine ⟨_, _, rfl, rfl, ?_, fun p => ?_⟩
  · have := fr.inner (R u) (R u)
    rw [R.inner_map_map, uu, o1, real_inner_comm (R u) u, real_inner_comm (R u) (cr h u)] at this; linarith
  generalize ⟪R u, u⟫_ℝ = c at *; generalize ⟪R u, cr h u⟫_ℝ = s at *
  have e2 : R (cr h u) = c • cr h u - s • u := by
    rw [r, fix, e, cr_add_right, cr_smul_right, cr_smul_right, cr_self_cr, o, uh]; module
  have ex := fr.expand p
  generalize ⟪h, p⟫_ℝ = p0 at *; generalize ⟪u, p⟫_ℝ = p1 at *; generalize ⟪cr h u, p⟫_ℝ = p2 at *
  rw [ex]
  simp only [map_add, map_smul, fix, e, e2, cr_add_right, cr_smul_right, cr_self, cr_self_cr, o, uh]
  module

/-- **One right angle that survives small turns about `h`**: only the identity. -/
theorem axis_edge {h v w : E} (uh : ⟪h, h⟫_ℝ = 1) (uv : ⟪v, v⟫_ℝ = 1) (uw : ⟪w, w⟫_ℝ = 1) (o : ⟪v, w⟫_ℝ = 0) (nv : ∀ s : ℝ, h ≠ s • v) (nw : ∀ s : ℝ, h ≠ s • w) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R : E ≃ₗᵢ[ℝ] E, Rot R → Small ε R → R h = h → ⟪R v, w⟫_ℝ = 0 → ∀ p, R p = p := by
  have fr := frame_cr uv uw o
  -- a unit vector `u` at a right angle to `h`
  obtain ⟨u, uu, hu⟩ : ∃ u : E, ⟪u, u⟫_ℝ = 1 ∧ ⟪h, u⟫_ℝ = 0 := by
    have w0 : v - ⟪h, v⟫_ℝ • h ≠ 0 := fun e => by
      have e := sub_eq_zero.1 e
      have z : ⟪h, v⟫_ℝ ≠ 0 := fun z => by rw [z, zero_smul] at e; rw [e, inner_zero_left] at uv; exact zero_ne_one uv
      have e' : (⟪h, v⟫_ℝ)⁻¹ • v = (⟪h, v⟫_ℝ)⁻¹ • ⟪h, v⟫_ℝ • h := congrArg _ e
      exact nv (⟪h, v⟫_ℝ)⁻¹ (by rw [e', smul_smul, inv_mul_cancel₀ z, one_smul])
    refine ⟨‖v - ⟪h, v⟫_ℝ • h‖⁻¹ • (v - ⟪h, v⟫_ℝ • h), ?_, ?_⟩
    · refine unit_inner ?_
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 w0)]
    · rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, uh]; ring
  set A := ⟪cr h v, w⟫_ℝ with hA
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 ∧ (A ≠ 0 → ε < |A|) := by
    have t : ∀ a : ℝ, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun a ha => (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds
    refine (t 1 one_pos).and ?_
    by_cases A0 : A = 0
    · exact Eventually.of_forall fun _ n => absurd A0 n
    · filter_upwards [t _ (abs_pos.2 A0)] with ε h _ using h
  filter_upwards [small] with ε ⟨ε1, εA⟩ R r sm fix k p
  obtain ⟨c, s, hc, hs, cs, all⟩ := about r uh uu hu fix
  have nu : ‖u‖ = 1 := RamseyTest.norm_one_of uu
  have mv : ‖R u - u‖ ≤ ε := by have := sm u; rwa [nu, mul_one] at this
  have c1 : 1 - c ≤ ε := by
    have e : 1 - c = -⟪R u - u, u⟫_ℝ := by rw [inner_sub_left, uu, hc]; ring
    rw [e]; refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_); rwa [nu, mul_one]
  have s1 : |s| ≤ ε := by
    have n : ‖cr h u‖ = 1 := RamseyTest.norm_one_of (frame_cr uh uu hu).unit.2.2
    have e : s = ⟪R u - u, cr h u⟫_ℝ := by rw [inner_sub_left, inner_cr_right, hs]; ring
    rw [e]; refine (abs_real_inner_le_norm _ _).trans ?_; rwa [n, mul_one]
  have c0 : 0 ≤ c := by linarith
  have c2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  rw [all v, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left, o] at k
  have k : (1 - c) * (⟪h, v⟫_ℝ * ⟪h, w⟫_ℝ) + s * A = 0 := by rw [hA]; linarith
  have fin : c = 1 ∧ s = 0 := by
    by_cases A0 : A = 0
    · have β0 : ⟪h, v⟫_ℝ * ⟪h, w⟫_ℝ ≠ 0 := fun β0 => by
        have ex := fr.expand h
        have d : ⟪cr v w, h⟫_ℝ = 0 := by rw [← A0, hA]; simp only [inner_eq]; simp [cr]; ring
        rw [d, zero_smul, add_zero, real_inner_comm h v, real_inner_comm h w] at ex
        rcases mul_eq_zero.1 β0 with z | z
        · rw [z, zero_smul, zero_add] at ex; exact nw _ ex
        · rw [z, zero_smul, add_zero] at ex; exact nv _ ex
      rw [A0, mul_zero, add_zero] at k
      have : c = 1 := by have := (mul_eq_zero.1 k).resolve_right β0; linarith
      refine ⟨this, ?_⟩
      rw [this] at cs; exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
    · have s0 : s = 0 := by
        by_contra s0
        have b : |⟪h, v⟫_ℝ * ⟪h, w⟫_ℝ| ≤ 1 := by
          rw [abs_mul]
          have n1 := abs_real_inner_le_norm h v; have n2 := abs_real_inner_le_norm h w
          rw [RamseyTest.norm_one_of uh, RamseyTest.norm_one_of uv, mul_one] at n1
          rw [RamseyTest.norm_one_of uh, RamseyTest.norm_one_of uw, mul_one] at n2
          exact mul_le_one₀ n1 (abs_nonneg _) n2
        have e : |s| * |A| = (1 - c) * |⟪h, v⟫_ℝ * ⟪h, w⟫_ℝ| := by
          rw [← abs_mul, show s * A = -((1 - c) * (⟪h, v⟫_ℝ * ⟪h, w⟫_ℝ)) by linarith, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - c)]
        have le : |s| * |A| ≤ |s| * |s| := by
          rw [e, abs_mul_abs_self]
          calc (1 - c) * |⟪h, v⟫_ℝ * ⟪h, w⟫_ℝ| ≤ (1 - c) * 1 := by gcongr
            _ ≤ s * s := by nlinarith
        have := le_of_mul_le_mul_left le (abs_pos.2 s0)
        linarith [εA A0]
      refine ⟨?_, s0⟩
      rw [s0] at cs; nlinarith
  rw [all p, fin.1, fin.2]; module

/-- **Three right angles between two pieces** (072): only the identity among the small rotations. -/
theorem three_edges {v w : Fin 3 → E} (hv : ∀ i j, i ≠ j → v i ≠ 0 ∧ v j ≠ 0 ∧ ∀ r : ℝ, v j ≠ r • v i) (hw : ∀ i j, i ≠ j → w i ≠ 0 ∧ w j ≠ 0 ∧ ∀ r : ℝ, w j ≠ r • w i) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R : E ≃ₗᵢ[ℝ] E, Rot R → Small ε R → (∀ i, ⟪R (v i), w i⟫_ℝ = 0) → ∀ p, R p = p := by
  have dif : ∀ {v : Fin 3 → E}, (∀ i j, i ≠ j → v i ≠ 0 ∧ v j ≠ 0 ∧ ∀ r : ℝ, v j ≠ r • v i) → ∀ i j, i ≠ j → ThreeContacts.Different (fun k => v i k) fun k => v j k := fun {v} h i j ij => by
    obtain ⟨h1, h2, h3⟩ := h i j ij
    exact ⟨fun e => h1 (by ext k; exact congrFun e k), fun e => h2 (by ext k; exact congrFun e k), fun r e => h3 r (by ext k; exact congrFun e k)⟩
  have fin : (ThreeContacts.Contacts (fun i k => w i k) fun i k => v i k).Finite := Set.finite_of_encard_le_coe (k := 8) (ThreeContacts.eight (dif hw) (dif hv))
  let g : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun M => ∑ i, ∑ j, |M i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j|
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ M ∈ ThreeContacts.Contacts (fun i k => w i k) fun i k => v i k, M ≠ 1 → 9 * ε < g M := by
    refine (eventually_all_finite fin).2 fun M _ => ?_
    by_cases M1 : M = 1
    · exact Eventually.of_forall fun _ n => absurd M1 n
    have pos : 0 < g M := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun e => M1 ?_
      ext i j
      have z := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _).1 e.symm i (Finset.mem_univ _)
      have z := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg _).1 z j (Finset.mem_univ _)
      exact sub_eq_zero.1 (abs_eq_zero.1 z)
    have := (eventually_lt_nhds (show (0 : ℝ) < g M / 9 by positivity)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [this] with ε h _
    linarith
  filter_upwards [ev] with ε h R r sm k
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => R (EuclideanSpace.single j 1) i
  have app : ∀ (p : E) i, R p i = ∑ j, M i j * p j := fun p i => by
    have e : p = ∑ j, p j • EuclideanSpace.single j (1 : ℝ) := by ext i; fin_cases i <;> simp [Fin.sum_univ_three]
    conv_lhs => rw [e]
    rw [map_sum]
    simp [M, mul_comm]
  have col : ∀ i j, ∑ k, M k i * M k j = if i = j then 1 else 0 := fun i j => by
    have := R.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [inner_eq] at this
    rw [Fin.sum_univ_three]
    change R _ 0 * R _ 0 + R _ 1 * R _ 1 + R _ 2 * R _ 2 = _
    rw [this, inner_eq]; fin_cases i <;> fin_cases j <;> simp
  have orth : M * M.transpose = 1 := by
    rw [mul_eq_one_comm]
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; exact col i j
  have det : M.det = 1 := by
    have c := r (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
    have e : cr (EuclideanSpace.single 1 1 : E) (EuclideanSpace.single 2 1) = EuclideanSpace.single 0 1 := by ext i; fin_cases i <;> simp [cr]
    rw [e] at c
    have c0 : M 0 0 = M 1 1 * M 2 2 - M 2 1 * M 1 2 := congrArg (fun p : E => p 0) c
    have c1 : M 1 0 = M 2 1 * M 0 2 - M 0 1 * M 2 2 := congrArg (fun p : E => p 1) c
    have c2 : M 2 0 = M 0 1 * M 1 2 - M 1 1 * M 0 2 := congrArg (fun p : E => p 2) c
    have n := col 0 0
    rw [Fin.sum_univ_three, ite_eq_left rfl] at n
    rw [Matrix.det_fin_three]
    linear_combination n - M 0 0 * c0 - M 1 0 * c1 - M 2 0 * c2
  have M1 : M = 1 := by
    by_contra M1
    refine absurd (h M ⟨⟨orth, det⟩, fun i => ?_⟩ M1) (not_lt.2 ?_)
    · have := k i
      rw [inner_eq] at this
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at *
      simp only [app, Fin.sum_univ_three] at this
      linarith
    · have ent : ∀ i j, |M i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ ε := fun i j => by
        have b := sm (EuclideanSpace.single j 1)
        have n1 : ‖(EuclideanSpace.single j 1 : E)‖ = 1 := by simp
        rw [n1, mul_one] at b
        have c := PiLp.norm_apply_le (R (EuclideanSpace.single j 1) - EuclideanSpace.single j 1 : E) i
        refine le_trans (le_of_eq ?_) (c.trans b)
        rw [Real.norm_eq_abs, PiLp.sub_apply, PiLp.single_apply, Matrix.one_apply]; rfl
      have : g M ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ε := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ent i j
      refine this.trans (le_of_eq ?_)
      simp; ring
  intro p
  ext i
  rw [app, M1]; simp [Matrix.one_apply]

/-! ### The partition of the rays -/

section
variable {V : Type} {x : V → E}

/-- A connected graph has an edge out of every proper part. -/
theorem crossing {W : Type*} {G : SimpleGraph W} (h : G.Preconnected) (S : Set W) {a b : W} (ha : a ∈ S) (hb : b ∉ S) : ∃ c d, G.Adj c d ∧ c ∈ S ∧ d ∉ S := by
  obtain ⟨p⟩ := h a b
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart S ha hb
  exact ⟨_, _, d.adj, h1, h2⟩

/-- What section 3 uses of 051: deleting one ray and one edge leaves a connected graph. -/
def Tough (x : V → E) : Prop := ∀ v (e : Sym2 {w // w ≠ v}), ((OneCut.without x v).deleteEdges {e}).Preconnected

/-- **A right-angle partition admits no small turn** of one part, except when one part does not move at all. -/
theorem isolated (hx : IsKS x) (unit : ∀ v, ‖x v‖ = 1) (deg : ∀ v p, ∃ q r, (orthGraph x).Adj v q ∧ (orthGraph x).Adj v r ∧ q ≠ r ∧ q ≠ p ∧ r ≠ p) (tough : Tough x) (P : Set V) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R : E ≃ₗᵢ[ℝ] E, Rot R → Small ε R → (∀ v ∈ P, ∀ w ∉ P, (orthGraph x).Adj v w → ⟪R (x v), x w⟫_ℝ = 0) →
      (∀ v ∈ P, R (x v) = x v) ∨ ∀ w ∉ P, R (x w) = x w := by
  have u := fun v => unit_inner (unit v)
  have wo : ∀ v, (OneCut.without x v).Preconnected := fun v => (tough v s(⟨(deg v v).choose, (deg v v).choose_spec.choose_spec.2.2.2.1⟩, ⟨(deg v v).choose, (deg v v).choose_spec.choose_spec.2.2.2.1⟩)).mono (SimpleGraph.deleteEdges_le _)
  have np : ∀ v w, v ≠ w → ∀ s : ℝ, x w ≠ s • x v := hx.not_parallel
  by_cases P1 : ∃ v, v ∈ P
  swap
  · exact Eventually.of_forall fun _ _ _ _ _ => Or.inl fun v hv => absurd ⟨v, hv⟩ P1
  by_cases P2 : ∃ w, w ∉ P
  swap
  · exact Eventually.of_forall fun _ _ _ _ _ => Or.inr fun v hv => absurd ⟨v, hv⟩ P2
  obtain ⟨v₀, hv₀⟩ := P1
  obtain ⟨w₀, hw₀⟩ := P2
  -- an end with two neighbours on the other side
  have star : ∀ (P : Set V), (∃ w, w ∉ P) → ∀ h ∈ P, ∀ w₁ w₂, w₁ ∉ P → w₂ ∉ P → w₁ ≠ w₂ → (orthGraph x).Adj h w₁ → (orthGraph x).Adj h w₂ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R : E ≃ₗᵢ[ℝ] E, Rot R → Small ε R →
      (∀ v ∈ P, ∀ w ∉ P, (orthGraph x).Adj v w → ⟪R (x v), x w⟫_ℝ = 0) → ∀ v ∈ P, R (x v) = x v := fun P ⟨w₀, hw₀⟩ h hP w₁ w₂ h1 h2 w12 a1 a2 => by
    -- the ray `h` is fixed
    have fixh : ∀ ε < 1, ∀ R : E ≃ₗᵢ[ℝ] E, Small ε R → (∀ v ∈ P, ∀ w ∉ P, (orthGraph x).Adj v w → ⟪R (x v), x w⟫_ℝ = 0) → R (x h) = x h := fun ε ε1 R sm k => by
      have k1 := k h hP w₁ h1 a1; have k2 := k h hP w₂ h2 a2
      have o1 := a1.2; have o2 := a2.2
      -- both `x h` and `R (x h)` are at right angles to two different rays
      have fr := frame_cr (u h) (u w₁) o1
      have e2 := fr.expand (x w₂)
      rw [o2, zero_smul, zero_add] at e2
      have n : ⟪cr (x h) (x w₁), x w₂⟫_ℝ ≠ 0 := fun z => by rw [z, zero_smul, add_zero] at e2; exact np _ _ w12 _ e2
      have k3 : ⟪R (x h), cr (x h) (x w₁)⟫_ℝ = 0 := by
        rw [e2, inner_add_right, real_inner_smul_right, real_inner_smul_right, k1, mul_zero, zero_add] at k2
        exact (mul_eq_zero.1 k2).resolve_left n
      have e := fr.expand (R (x h))
      rw [real_inner_comm (R (x h)) (x w₁), real_inner_comm (R (x h)) (cr _ _), k1, k3, zero_smul, zero_smul, add_zero, add_zero] at e
      set r := ⟪x h, R (x h)⟫_ℝ with hr
      have r2 : r * r = 1 := by
        have := R.inner_map_map (x h) (x h)
        rw [e, real_inner_smul_left, real_inner_smul_right, u] at this; linarith
      have r1 : 0 < r := by
        have := sm (x h)
        rw [unit h, mul_one] at this
        have a : -⟪x h, R (x h) - x h⟫_ℝ ≤ ε := (neg_le_abs _).trans ((abs_real_inner_le_norm (x h) (R (x h) - x h)).trans (by rw [unit h, one_mul]; exact this))
        rw [inner_sub_right, u, ← hr] at a; linarith
      rw [e, show r = 1 by nlinarith, one_smul]
    have one : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 := (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
    by_cases alone : ∃ v ∈ P, v ≠ h
    · obtain ⟨v, vP, vh⟩ := alone
      have wh : w₀ ≠ h := by rintro rfl; exact hw₀ hP
      obtain ⟨c, d, cd, cP, dP⟩ := crossing (wo h) {p | (p : V) ∈ P} (a := ⟨v, vh⟩) (b := ⟨w₀, wh⟩) vP hw₀
      filter_upwards [one, axis_edge (u h) (u c) (u d) cd.2 (np _ _ c.2) (np _ _ d.2)] with ε ε1 ax R r sm k v _
      exact ax R r sm (fixh ε ε1 R sm k) (k _ cP _ dP cd) _
    · filter_upwards [one] with ε ε1 R r sm k v hv
      have : v = h := by by_contra n; exact alone ⟨v, hv, n⟩
      rw [this]; exact fixh ε ε1 R sm k
  by_cases A : ∃ h ∈ P, ∃ w₁ w₂, w₁ ∉ P ∧ w₂ ∉ P ∧ w₁ ≠ w₂ ∧ (orthGraph x).Adj h w₁ ∧ (orthGraph x).Adj h w₂
  · obtain ⟨h, hP, w₁, w₂, h1, h2, w12, a1, a2⟩ := A
    filter_upwards [star P ⟨w₀, hw₀⟩ h hP w₁ w₂ h1 h2 w12 a1 a2] with ε s R r sm k using Or.inl (s R r sm k)
  by_cases A' : ∃ h ∉ P, ∃ v₁ v₂, v₁ ∈ P ∧ v₂ ∈ P ∧ v₁ ≠ v₂ ∧ (orthGraph x).Adj h v₁ ∧ (orthGraph x).Adj h v₂
  · obtain ⟨h, hP, v₁, v₂, h1, h2, v12, a1, a2⟩ := A'
    filter_upwards [star Pᶜ ⟨v₀, not_not.2 hv₀⟩ h hP v₁ v₂ (not_not.2 h1) (not_not.2 h2) v12 a1 a2] with ε s R r sm k
    refine Or.inr fun w hw => ?_
    have := s R.symm r.symm sm.symm (fun w hw v hv e => by
      have := k v (not_not.1 hv) w hw e.symm
      rwa [← R.inner_map_map, R.apply_symm_apply, real_inner_comm]) w hw
    conv_lhs => rw [← this]
    exact R.apply_symm_apply _
  -- a matching: three edges
  push Not at A A'
  have ml : ∀ {v w w'}, v ∈ P → w ∉ P → w' ∉ P → (orthGraph x).Adj v w → (orthGraph x).Adj v w' → w = w' := fun {v w w'} hv h1 h2 a1 a2 => by
    by_contra n; exact A v hv w w' h1 h2 n a1 a2
  have mr : ∀ {v v' w}, v ∈ P → v' ∈ P → w ∉ P → (orthGraph x).Adj v w → (orthGraph x).Adj v' w → v = v' := fun {v v' w} h1 h2 hw a1 a2 => by
    by_contra n; exact A' w hw v v' h1 h2 n a1.symm a2.symm
  obtain ⟨v₁, w₁, e1, vP1, wP1⟩ : ∃ v w, (orthGraph x).Adj v w ∧ v ∈ P ∧ w ∉ P := by
    obtain ⟨q, r, a, a', qr, -, -⟩ := deg v₀ v₀
    obtain ⟨h, h1, h2⟩ : ∃ h, v₀ ≠ h ∧ w₀ ≠ h := by
      by_cases c : w₀ = q
      · exact ⟨r, a'.ne, by rw [c]; exact qr⟩
      · exact ⟨q, a.ne, c⟩
    obtain ⟨c, d, cd, cP, dP⟩ := crossing (wo h) {p | (p : V) ∈ P} (a := ⟨v₀, h1⟩) (b := ⟨w₀, h2⟩) hv₀ hw₀
    exact ⟨c, d, cd, cP, dP⟩
  obtain ⟨v', hv', vP'⟩ : ∃ v', v' ≠ v₁ ∧ v' ∈ P := by
    obtain ⟨q, r, a, -, -, qw, -⟩ := deg v₁ w₁
    exact ⟨q, a.ne', by by_contra n; exact qw (ml vP1 n wP1 a e1)⟩
  have w1v : w₁ ≠ v₁ := e1.ne'
  obtain ⟨v₂, w₂, e2, vP2, wP2⟩ := crossing (wo v₁) {p | (p : V) ∈ P} (a := ⟨v', hv'⟩) (b := ⟨w₁, w1v⟩) vP' wP1
  obtain ⟨v₃, w₃, e3, vP3, wP3⟩ := crossing (tough v₁ s(v₂, w₂)) {p | (p : V) ∈ P} (a := ⟨v', hv'⟩) (b := ⟨w₁, w1v⟩) vP' wP1
  rw [SimpleGraph.deleteEdges_adj] at e3
  obtain ⟨e3, n3⟩ := e3
  have v12 : v₁ ≠ v₂ := v₂.2.symm
  have v13 : v₁ ≠ v₃ := v₃.2.symm
  have v23 : (v₂ : V) ≠ v₃ := fun e => by
    have e' : v₂ = v₃ := Subtype.ext e
    have : w₂ = w₃ := Subtype.ext (ml vP2 wP2 wP3 e2 (by rw [e']; exact e3))
    exact n3 (by rw [e', this]; exact Set.mem_singleton _)
  have w12 : w₁ ≠ w₂ := fun e => v12 (mr vP1 vP2 wP2 (e ▸ e1) e2)
  have w13 : w₁ ≠ w₃ := fun e => v13 (mr vP1 vP3 wP3 (e ▸ e1) e3)
  have w23 : (w₂ : V) ≠ w₃ := fun e => v23 (mr vP2 vP3 wP3 (e ▸ e2) e3)
  have key : ∀ f : Fin 3 → V, f 0 ≠ f 1 → f 0 ≠ f 2 → f 1 ≠ f 2 → ∀ i j, i ≠ j → x (f i) ≠ 0 ∧ x (f j) ≠ 0 ∧ ∀ r : ℝ, x (f j) ≠ r • x (f i) := fun f h1 h2 h3 i j ij => by
    refine ⟨hx.ne_zero _, hx.ne_zero _, np _ _ ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | assumption | (exact Ne.symm (by assumption))
  filter_upwards [three_edges (v := fun i => x ((![v₁, v₂, v₃] : Fin 3 → V) i)) (w := fun i => x ((![w₁, w₂, w₃] : Fin 3 → V) i)) (key _ v12 v13 v23) (key _ w12 w13 w23)] with ε t R r sm k
  refine Or.inl fun v _ => t R r sm (fun i => ?_) _
  fin_cases i
  exacts [k _ vP1 _ wP1 e1, k _ vP2 _ wP2 e2, k _ vP3 _ wP3 e3]

end

end TwoGrams
