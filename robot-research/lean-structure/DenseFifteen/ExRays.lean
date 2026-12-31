import DenseFifteen.Checks
import FlatFits.Generic

/-!
# The eighteen rays exist, and loose bases next to any finite set of rays
-/

open scoped InnerProductSpace

set_option maxRecDepth 100000

namespace DenseFifteen.Examples

open TriangleRules FourLoose
open FlatBudget (Flat numShared sharedIn)

/-! ### 1. The eighteen rays -/

/-- The coordinates in which the inner product is `form u`. -/
theorem coords {u : ℝ} (h1 : 1 < u) (h2 : u ^ 2 < 1 + u) : ∃ L : E ≃ₗ[ℝ] V3, ∀ p q, ⟪p, q⟫_ℝ = form u (L p) (L q) := by
  have T0 : 0 < u ^ 2 - 1 := by nlinarith
  have V0 : 0 < 1 + u - u ^ 2 := by linarith
  have a := Real.mul_self_sqrt T0.le
  have b := Real.mul_self_sqrt V0.le
  have a0 := (Real.sqrt_pos.2 T0).ne'
  have b0 := (Real.sqrt_pos.2 V0).ne'
  let f : E →ₗ[ℝ] V3 :=
    { toFun := fun p => ((√(u ^ 2 - 1))⁻¹ * p 0, p 1, (√(1 + u - u ^ 2))⁻¹ * p 2)
      map_add' := fun p q => by simp [mul_add]
      map_smul' := fun r p => by simp [mul_left_comm] }
  have fv : ∀ p, f p = ((√(u ^ 2 - 1))⁻¹ * p 0, p 1, (√(1 + u - u ^ 2))⁻¹ * p 2) := fun _ => rfl
  refine ⟨⟨f, fun p => !₂[√(u ^ 2 - 1) * p.1, p.2.1, √(1 + u - u ^ 2) * p.2.2], fun p => ?_, fun p => ?_⟩, fun p q => ?_⟩
  · change !₂[√(u ^ 2 - 1) * (f p).1, (f p).2.1, √(1 + u - u ^ 2) * (f p).2.2] = p
    rw [fv]; ext i; fin_cases i <;> simp [a0, b0]
  · change f _ = p
    rw [fv]; simp [a0, b0]
  · change ⟪p, q⟫_ℝ = form u (f p) (f q)
    rw [fv, fv, FlatFits.inner_eq]
    simp only [form]
    have i1 : (√(u ^ 2 - 1))⁻¹ * (√(u ^ 2 - 1))⁻¹ * (u ^ 2 - 1) = 1 := by rw [← mul_inv, a]; exact inv_mul_cancel₀ T0.ne'
    have i2 : (√(1 + u - u ^ 2))⁻¹ * (√(1 + u - u ^ 2))⁻¹ * (1 + u - u ^ 2) = 1 := by rw [← mul_inv, b]; exact inv_mul_cancel₀ V0.ne'
    linear_combination -(p 0 * q 0) * i1 - (p 2 * q 2) * i2

lemma ten_right (u : ℝ) : ∀ b ∈ tenBases, form u (ray u b.1) (ray u b.2.1) = 0 ∧ form u (ray u b.1) (ray u b.2.2) = 0 ∧ form u (ray u b.2.1) (ray u b.2.2) = 0 := by
  intro b hb
  simp only [tenBases, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (refine ⟨?_, ?_, ?_⟩ <;> simp only [form, ray] <;> simp <;> ring)

/-- The Gram determinant of two of the rays is not near 0. -/
lemma gram_ok : ((List.range 18).all fun i => (List.range 18).all fun j => Nat.beq i j ||
    Nat.blt (2 ^ 46) (en dt0.P i i * en dt0.P j j - en dt0.P i j * en dt0.P i j).natAbs) = true := by decide +kernel

/-- **The eighteen rays exist.** -/
theorem eleven_exist : ∃ z : Fin 18 → E, (∀ i, z i ≠ 0) ∧ (∀ i j, i ≠ j → ∀ r : ℝ, z j ≠ r • z i) ∧
    ∀ b ∈ elevenBases, ⟪z b.1, z b.2.1⟫_ℝ = 0 ∧ ⟪z b.1, z b.2.2⟫_ℝ = 0 ∧ ⟪z b.2.1, z b.2.2⟫_ℝ = 0 := by
  obtain ⟨u, ⟨u1, u2⟩, hu⟩ : ∃ u ∈ Set.Icc (1 : ℝ) 2, u ^ 3 - u - 1 = 0 := by
    have := intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num) (f := fun u : ℝ => u ^ 3 - u - 1) (by fun_prop)
    obtain ⟨u, h, e⟩ := this (show (0 : ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num)
    exact ⟨u, h, e⟩
  have h1 : 1 < u := lt_of_le_of_ne u1 (by rintro rfl; norm_num at hu)
  have h2 : u ^ 2 < 1 + u := by nlinarith
  obtain ⟨L, hL⟩ := coords h1 h2
  have ok := ok0
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨ap, eA⟩, dg⟩ := ok
  obtain ⟨r1, r2⟩ := near_root h1 h2 hu
  let z : Fin 18 → E := fun i => L.symm (zd dt0 u i)
  have Lz : ∀ i, L (z i) = zd dt0 u i := fun i => L.apply_symm_apply _
  have nr : ∀ i j : Fin 18, Nr ⟪z i, z j⟫_ℝ (en dt0.P i j) := fun i j => by
    rw [hL, Lz, Lz]; exact approx ap (by linarith) u2 (by rw [eA]; exact r1) (by rw [eA]; exact r2) i (by omega) j (by omega)
  have z0 : ∀ i, z i ≠ 0 := fun i e => by
    have d := List.all_eq_true.1 dg i.1 (List.mem_range.2 (by omega))
    exact (nr i i).ne (by simpa using d) (by rw [e, inner_zero_left])
  refine ⟨z, z0, fun i j ij r e => ?_, fun b hb => ?_⟩
  · have g := List.all_eq_true.1 (List.all_eq_true.1 gram_ok i.1 (List.mem_range.2 i.2)) j.1 (List.mem_range.2 j.2)
    simp only [Bool.or_eq_true, beqT, Nat.blt_eq] at g
    have g := g.resolve_left fun h => ij (Fin.ext h)
    have c : ⟪z i, z i⟫_ℝ * ⟪z j, z j⟫_ℝ - ⟪z i, z j⟫_ℝ * ⟪z i, z j⟫_ℝ = 0 := by
      rw [e]; simp only [inner_smul_left, inner_smul_right]; simp; ring
    obtain ⟨a1, a2⟩ := nr i i; obtain ⟨b1, b2⟩ := nr j j; obtain ⟨c1, c2⟩ := nr i j
    generalize ⟪z i, z i⟫_ℝ = A at *; generalize ⟪z j, z j⟫_ℝ = B at *; generalize ⟪z i, z j⟫_ℝ = C at *
    generalize en dt0.P i i = a at *; generalize en dt0.P j j = b at *; generalize en dt0.P i j = d at *
    have g' : (2 : ℝ) ^ 46 < |(a : ℝ) * b - d * d| := by
      have : ((2 ^ 46 : ℕ) : ℝ) < (((a * b - d * d).natAbs : ℕ) : ℝ) := by exact_mod_cast g
      rw [Nat.cast_natAbs] at this; push_cast at this; norm_num at this ⊢; exact this
    have s : (a : ℝ) * b - d * d = 2 ^ 80 * ((a / 2 ^ 40) * (b / 2 ^ 40) - (d / 2 ^ 40) * (d / 2 ^ 40)) := by ring
    rw [s, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)] at g'
    generalize (a : ℝ) / 2 ^ 40 = a at *; generalize (b : ℝ) / 2 ^ 40 = b at *; generalize (d : ℝ) / 2 ^ 40 = d at *
    have k : |a * b - d * d| ≤ 20 * (1 / 2 ^ 39) := by
      have e1 : a * b - d * d = -((A - a) * b) - (B - b) * a - (A - a) * (B - b) + 2 * ((C - d) * d) + (C - d) * (C - d) := by linear_combination c
      have p1 : |(A - a) * b| ≤ 1 / 2 ^ 39 * 2 := by rw [abs_mul]; gcongr
      have p2 : |(B - b) * a| ≤ 1 / 2 ^ 39 * 2 := by rw [abs_mul]; gcongr
      have p3 : |(A - a) * (B - b)| ≤ 1 / 2 ^ 39 * 1 := by rw [abs_mul]; gcongr; exact b1.trans (by norm_num)
      have p4 : |(C - d) * d| ≤ 1 / 2 ^ 39 * 2 := by rw [abs_mul]; gcongr
      have p5 : |(C - d) * (C - d)| ≤ 1 / 2 ^ 39 * 1 := by rw [abs_mul]; gcongr; exact c1.trans (by norm_num)
      rw [e1]
      rw [abs_le] at *
      constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2]
    norm_num at g' k ⊢
    linarith
  · have sc : ∀ i : Fin 17, ∃ c : ℝ, zd dt0 u i = c • ray u i := fun i =>
      ⟨(dt0.n.getD i 0 : ℝ) / 2 ^ 20, by rw [ray_rv]; simp only [zd, i.2, if_true]⟩
    have old : ∀ i j : Fin 17, form u (ray u i) (ray u j) = 0 → ⟪z i.castSucc, z j.castSucc⟫_ℝ = 0 := fun i j h => by
      obtain ⟨c, hc⟩ := sc i; obtain ⟨d, hd⟩ := sc j
      rw [hL, Lz, Lz, Fin.val_castSucc, Fin.val_castSucc, hc, hd]
      have : form u (c • ray u i) (d • ray u j) = c * d * form u (ray u i) (ray u j) := by
        simp only [form, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [this, h, mul_zero]
    rcases eleven_cases b hb with rfl | ⟨b', hb', rfl⟩
    · have z17 : zd dt0 u 17 = ((dt0.k0 : ℝ) / 2 ^ 20) • nor u (zd dt0 u 15) (zd dt0 u 16) := by simp only [zd]; norm_num
      have o : ⟪z 17, z 15⟫_ℝ = 0 ∧ ⟪z 17, z 16⟫_ℝ = 0 := by
        rw [hL, hL, Lz, Lz, Lz]
        change form u (zd dt0 u 17) (zd dt0 u 15) = 0 ∧ form u (zd dt0 u 17) (zd dt0 u 16) = 0
        rw [z17, form_smul, form_smul, (form_nor u _ _).1, (form_nor u _ _).2]; simp
      refine ⟨old 15 16 ?_, by rw [real_inner_comm]; exact o.1, by rw [real_inner_comm]; exact o.2⟩
      have : form u (ray u 15) (ray u 16) = (u ^ 2 - 1) * (u ^ 3 - u - 1) := by simp only [form, ray]; simp; ring
      rw [this, hu, mul_zero]
    · obtain ⟨o1, o2, o3⟩ := ten_right u b' hb'
      exact ⟨old _ _ o1, old _ _ o2, old _ _ o3⟩

/-! ### 2. Loose bases next to any finite set of rays -/

/-- **One more base**, its rays different from finitely many given ones. -/
theorem one_base (S : Set E) (hS : S.Finite) (h0 : ∀ v ∈ S, v ≠ 0) : ∃ y : Fin 3 → E, (∀ j, y j ≠ 0) ∧ (∀ j k, j ≠ k → ⟪y j, y k⟫_ℝ = 0) ∧
    ∀ v ∈ S, ∀ j, ∀ r : ℝ, y j ≠ r • v := by
  obtain ⟨a, a0, ha⟩ := FlatFits.exists_generic S hS h0
  obtain ⟨p, q, p0, q0, pa, qa, pq, -⟩ := FlatFits.exists_base a a0 S hS fun u hu => (ha u hu).2
  have sy : ∀ {v w : E}, ⟪v, w⟫_ℝ = 0 → ⟪w, v⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  have np : ∀ {w : E}, w ≠ 0 → ⟪w, a⟫_ℝ = 0 → ∀ v ∈ S, ∀ r : ℝ, w ≠ r • v := fun {w} w0 wa v hv r e => by
    rw [e, inner_smul_left] at wa
    rcases mul_eq_zero.1 wa with h | h
    · exact w0 (by rw [e, show r = 0 by simpa using h, zero_smul])
    · exact (ha v hv).1 (sy h)
  refine ⟨![a, p, q], fun j => ?_, fun j k jk => ?_, fun v hv j => ?_⟩
  · fin_cases j <;> assumption
  · fin_cases j <;> fin_cases k <;> first | exact absurd rfl jk | exact pa | exact qa | exact pq | exact sy pa | exact sy qa | exact sy pq
  · fin_cases j
    · exact FlatFits.par_symm a0 (ha v hv).2
    · exact np p0 pa v hv
    · exact np q0 qa v hv

/-- **Any number of loose bases.** -/
theorem more_bases : ∀ (n : ℕ) (S : Set E), S.Finite → (∀ v ∈ S, v ≠ 0) → ∃ y : Fin n → Fin 3 → E, (∀ a j, y a j ≠ 0) ∧
    (∀ a j k, j ≠ k → ⟪y a j, y a k⟫_ℝ = 0) ∧ (∀ v ∈ S, ∀ a j, ∀ r : ℝ, y a j ≠ r • v) ∧ ∀ a j b k, (a, j) ≠ (b, k) → ∀ r : ℝ, y b k ≠ r • y a j
  | 0, S, _, _ => ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun _ _ a => a.elim0, fun a => a.elim0⟩
  | n + 1, S, hS, h0 => by
    obtain ⟨y, y0, yo, ys⟩ := one_base S hS h0
    obtain ⟨w, w0, wo, ws, wp⟩ := more_bases n (S ∪ Set.range y) (hS.union (Set.finite_range y)) (by
      rintro v (h | ⟨j, rfl⟩)
      · exact h0 v h
      · exact y0 j)
    have yy : ∀ j k, j ≠ k → ∀ r : ℝ, y k ≠ r • y j := fun j k jk r e => by
      have o := yo j k jk
      rw [e, inner_smul_right] at o
      rcases mul_eq_zero.1 o with h | h
      · exact y0 k (by rw [e, h, zero_smul])
      · exact y0 j (inner_self_eq_zero.1 h)
    refine ⟨Fin.cons y w, fun a j => ?_, fun a j k jk => ?_, fun v hv a j => ?_, fun a j b k h => ?_⟩
    · refine Fin.cases ?_ (fun a => ?_) a
      · exact y0 j
      · exact w0 a j
    · refine Fin.cases ?_ (fun a => ?_) a
      · exact yo j k jk
      · exact wo a j k jk
    · refine Fin.cases ?_ (fun a => ?_) a
      · exact ys v hv j
      · exact ws v (Or.inl hv) a j
    · revert h
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;> intro h
      · exact yy j k fun e => h (by rw [e])
      · exact ws _ (Or.inr ⟨j, rfl⟩) b k
      · exact FlatFits.par_symm (y0 k) (ws _ (Or.inr ⟨k, rfl⟩) a j)
      · exact wp a j b k fun e => h (by simp only [Prod.mk.injEq] at e ⊢; exact ⟨by rw [e.1], e.2⟩)

end DenseFifteen.Examples
