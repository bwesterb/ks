import CubicSelections.Potential
import CubicCurve.Closest

/-!
# A diagonal cubic: a selection for every axis with a nonzero coefficient (067j, sections 2 to 5)

With `φ c s = (log |c s - 1| + c s) / c²`, and `-s²/2` for `c = 0`, the inequality is
`s t ≥ φ c s + φ c t` when `c s - 1` and `c t - 1` have the same sign.  All zero frames are treated
directly, without limits.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open FrameCubics

namespace CubicSelections

/-- The potential of one coordinate. -/
noncomputable def phi (c s : ℝ) : ℝ := if c = 0 then -(s ^ 2 / 2) else (Real.log |c * s - 1| + c * s) / c ^ 2

theorem phi_add {c s t : ℝ} (h : c ≠ 0 → 0 < (c * s - 1) * (c * t - 1)) :
    phi c s + phi c t ≤ s * t ∧ (phi c s + phi c t = s * t → c * (s * t) = s + t) := by
  by_cases hc : c = 0
  · subst hc
    simp only [phi, ite_true]
    refine ⟨by nlinarith [sq_nonneg (s + t)], fun e => ?_⟩
    have : (s + t) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  · have h := h hc
    have c2 : 0 < c ^ 2 := by positivity
    have h1 : c * s - 1 ≠ 0 := left_ne_zero_of_mul h.ne'
    have h2 : c * t - 1 ≠ 0 := right_ne_zero_of_mul h.ne'
    have e : phi c s + phi c t = (Real.log ((c * s - 1) * (c * t - 1)) + c * s + c * t) / c ^ 2 := by
      simp only [phi, hc, ite_false]
      rw [Real.log_mul h1 h2, Real.log_abs, Real.log_abs]; ring
    rw [e]
    constructor
    · rw [div_le_iff₀ c2]
      have := Real.log_le_sub_one_of_pos h
      nlinarith
    · intro k
      rw [div_eq_iff c2.ne'] at k
      by_contra hn
      have : (c * s - 1) * (c * t - 1) ≠ 1 := by
        intro q
        apply hn
        have : c * (c * (s * t) - (s + t)) = 0 := by linear_combination q
        linarith [(mul_eq_zero.1 this).resolve_left hc]
      have := Real.log_lt_sub_one_of_pos h this
      nlinarith

theorem phi_partner {c s t : ℝ} (h : c * (s * t) = s + t) : phi c s + phi c t = s * t := by
  by_cases hc : c = 0
  · subst hc
    simp only [phi, ite_true]
    have : t = -s := by linarith
    subst this; ring
  · have k : (c * s - 1) * (c * t - 1) = 1 := by linear_combination c * h
    have h1 : c * s - 1 ≠ 0 := left_ne_zero_of_mul (by rw [k]; exact one_ne_zero)
    have h2 : c * t - 1 ≠ 0 := right_ne_zero_of_mul (by rw [k]; exact one_ne_zero)
    have l := congrArg Real.log k
    rw [Real.log_mul h1 h2, Real.log_one] at l
    simp only [phi, hc, ite_false, Real.log_abs]
    field_simp
    linear_combination l - c * h

/-- Admissible representatives at the axis `o`. -/
def DiagN (u : OrthonormalBasis (Fin 3) ℝ E) (c : Fin 3 → ℝ) (o : Fin 3) (a : E) (φ : ℝ) : Prop :=
  1 < c o * ⟪u o, a⟫_ℝ ∧ (∀ i, i ≠ o → c i * ⟪u i, a⟫_ℝ < 1) ∧ φ = ∑ i, phi (c i) ⟪u i, a⟫_ℝ

theorem ip_sum (u : OrthonormalBasis (Fin 3) ℝ E) (x y : E) : ⟪x, y⟫_ℝ = ∑ i, ⟪u i, x⟫_ℝ * ⟪u i, y⟫_ℝ := by
  rw [Fin.sum_univ_three, ip3 u]

variable {u : OrthonormalBasis (Fin 3) ℝ E} {c : Fin 3 → ℝ} {o : Fin 3} {C : E → E → E → ℝ}

theorem diag_potential : IsPotential (DiagN u c o) := by
  have same : ∀ {a b φ ψ}, DiagN u c o a φ → DiagN u c o b ψ → ∀ i,
      0 < (c i * ⟪u i, a⟫_ℝ - 1) * (c i * ⟪u i, b⟫_ℝ - 1) := by
    intro a b φ ψ h k i
    by_cases hi : i = o
    · subst hi; exact mul_pos (by linarith [h.1]) (by linarith [k.1])
    · exact mul_pos_of_neg_of_neg (by linarith [h.2.1 i hi]) (by linarith [k.2.1 i hi])
  have le : ∀ {a b φ ψ}, DiagN u c o a φ → DiagN u c o b ψ → φ + ψ ≤ ⟪a, b⟫_ℝ := by
    intro a b φ ψ h k
    rw [h.2.2, k.2.2, ip_sum u, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (phi_add fun _ => same h k i).1
  have eq : ∀ {a b φ ψ}, DiagN u c o a φ → DiagN u c o b ψ → φ + ψ = ⟪a, b⟫_ℝ → ∀ i,
      c i * (⟪u i, a⟫_ℝ * ⟪u i, b⟫_ℝ) = ⟪u i, a⟫_ℝ + ⟪u i, b⟫_ℝ := by
    intro a b φ ψ h k e i
    rw [h.2.2, k.2.2, ip_sum u, ← Finset.sum_add_distrib] at e
    exact (phi_add fun _ => same h k i).2
      ((Finset.sum_eq_sum_iff_of_le fun i _ => (phi_add fun _ => same h k i).1).1 e i (Finset.mem_univ i))
  refine ⟨fun a b φ ψ h k h0 => ⟨h0.trans (le h k), fun e => le_antisymm (e ▸ le h k) h0⟩, fun a b b' h k k' e e' => ?_⟩
  have q := eq h k (by rw [e, add_zero])
  have q' := eq h k' (by rw [e', add_zero])
  rw [exp3 u b, exp3 u b']
  have t : ∀ i, ⟪u i, b⟫_ℝ = ⟪u i, b'⟫_ℝ := by
    intro i
    have n : c i * ⟪u i, a⟫_ℝ - 1 ≠ 0 := left_ne_zero_of_mul (same h k i).ne'
    apply mul_left_cancel₀ n
    linear_combination q i - q' i
  rw [t 0, t 1, t 2]

/-- A matrix form of the statement that the frame `v` is a zero frame. -/
theorem diag_product (v : OrthonormalBasis (Fin 3) ℝ E)
    (h0 : ∑ i, c i * (⟪u i, v 0⟫_ℝ * ⟪u i, v 1⟫_ℝ * ⟪u i, v 2⟫_ℝ) = 0) {a b : Fin 3} (ab : a ≠ b) (i : Fin 3) :
    c i * (⟪u i, v a⟫_ℝ * ⟪u i, v b⟫_ℝ) =
      (∑ j, c j * (⟪u j, v b⟫_ℝ * ⟪u j, v a⟫_ℝ ^ 2)) * ⟪u i, v a⟫_ℝ +
      (∑ j, c j * (⟪u j, v a⟫_ℝ * ⟪u j, v b⟫_ℝ ^ 2)) * ⟪u i, v b⟫_ℝ := by
  -- expand `∑ j (c j a_j b_j) u_j` in the basis `v`
  have q : ∀ j, ∑ d, ⟪u j, v d⟫_ℝ * ⟪u i, v d⟫_ℝ = if j = i then 1 else 0 := by
    intro j
    have := ip_sum v (u j) (u i)
    rw [u.inner_eq_ite] at this
    rw [this]
    exact Finset.sum_congr rfl fun d _ => by rw [real_inner_comm (v d), real_inner_comm (v d)]
  have w : c i * (⟪u i, v a⟫_ℝ * ⟪u i, v b⟫_ℝ) =
      ∑ d, (∑ j, c j * (⟪u j, v a⟫_ℝ * ⟪u j, v b⟫_ℝ) * ⟪u j, v d⟫_ℝ) * ⟪u i, v d⟫_ℝ := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ j, ∑ d, c j * (⟪u j, v a⟫_ℝ * ⟪u j, v b⟫_ℝ) * ⟪u j, v d⟫_ℝ * ⟪u i, v d⟫_ℝ =
        c j * (⟪u j, v a⟫_ℝ * ⟪u j, v b⟫_ℝ) * if j = i then 1 else 0 := fun j => by
      rw [← q j, Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
    simp only [this]
    simp
  rw [w]
  simp only [Fin.sum_univ_three] at h0 ⊢
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl ab
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linear_combination ⟪u i, v 2⟫_ℝ * h0)
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linear_combination ⟪u i, v 1⟫_ℝ * h0)
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linear_combination ⟪u i, v 0⟫_ℝ * h0)

/-- **Every zero frame is hit.**  The rows `m a` of an orthogonal matrix. -/
theorem diag_hit (ho : c o ≠ 0) (v : OrthonormalBasis (Fin 3) ℝ E)
    (h0 : ∑ i, c i * (⟪u i, v 0⟫_ℝ * ⟪u i, v 1⟫_ℝ * ⟪u i, v 2⟫_ℝ) = 0) : Hit (DiagN u c o) v := by
  classical
  set m : Fin 3 → Fin 3 → ℝ := fun a i => ⟪u i, v a⟫_ℝ with hm
  set K : Fin 3 → Fin 3 → ℝ := fun a b => ∑ j, c j * (m a j * m b j ^ 2) with hK
  have pr : ∀ a b, a ≠ b → ∀ i, c i * (m a i * m b i) = K b a * m a i + K a b * m b i :=
    fun a b ab i => diag_product v h0 ab i
  have col : ∀ i j, ∑ a, m a i * m a j = if i = j then 1 else 0 := by
    intro i j
    have := ip_sum v (u i) (u j)
    rw [u.inner_eq_ite] at this
    rw [this]
    exact Finset.sum_congr rfl fun d _ => by
      change ⟪u i, v d⟫_ℝ * ⟪u j, v d⟫_ℝ = _
      rw [real_inner_comm (v d), real_inner_comm (v d)]
  have row : ∀ a b, a ≠ b → ∑ i, m a i * m b i = 0 := fun a b ab => by
    rw [← onb_ne v ab, ip_sum u]
  have row1 : ∀ a, ∑ i, m a i * m a i = 1 := fun a => by rw [← onb_self v a, ip_sum u]
  -- associativity
  have ass : ∀ a b d, a ≠ b → a ≠ d → b ≠ d → K b a * K d a = K d b * K b a + K b d * K d a := by
    intro a b d ab ad bd
    have e1 : ∑ i, (c i * (m a i * m b i)) * (c i * (m a i * m d i)) = K b a * K d a := by
      calc _ = ∑ i, (K b a * K d a * (m a i * m a i) + K b a * K a d * (m a i * m d i) +
            K a b * K d a * (m a i * m b i) + K a b * K a d * (m b i * m d i)) :=
            Finset.sum_congr rfl fun i _ => by rw [pr a b ab, pr a d ad]; ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [row1, row a d ad, row a b ab, row b d bd]; ring
    have e2 : ∑ i, (c i * (m a i * m b i)) * (c i * (m a i * m d i)) = K d b * K b a + K b d * K d a := by
      calc _ = ∑ i, (K d b * (c i * (m b i * m a i ^ 2)) + K b d * (c i * (m d i * m a i ^ 2))) :=
            Finset.sum_congr rfl fun i _ => by linear_combination (c i * m a i ^ 2) * pr b d bd i
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    rw [← e1, e2]
  set S : Finset (Fin 3) := Finset.univ.filter fun a => m a o ≠ 0 with hSd
  have hS : ∀ a ∈ S, m a o ≠ 0 := fun a ha => (Finset.mem_filter.1 ha).2
  -- the members scaled to `c o * Y a o = 1`
  set Y : Fin 3 → Fin 3 → ℝ := fun a i => (c o * m a o)⁻¹ * m a i with hY
  set D : Fin 3 → Fin 3 → ℝ := fun a b => (c o * m a o)⁻¹ * K a b with hD
  have nz : ∀ a ∈ S, c o * m a o ≠ 0 := fun a ha => mul_ne_zero ho (hS a ha)
  have Yo : ∀ a ∈ S, c o * Y a o = 1 := fun a ha => by
    have := nz a ha
    have := hS a ha
    simp only [hY]; field_simp
  have mY : ∀ a ∈ S, ∀ i, m a i = c o * m a o * Y a i := fun a ha i => by
    have := nz a ha
    have := hS a ha
    simp only [hY]; field_simp
  have flip : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → D a b + D b a = 1 := by
    intro a ha b hb ab
    have n1 := hS a ha
    have n2 := hS b hb
    have := pr a b ab o
    simp only [hD]
    field_simp
    linear_combination -this
  have coh : CubicCurve.Coherent S D := by
    refine ⟨flip, fun a ha b hb d hd ab ad bd => ?_⟩
    have f1 := flip a ha b hb ab
    have f2 := flip b hb d hd bd
    have as : D b a * D d a = D d b * D b a + D b d * D d a := by
      simp only [hD]
      linear_combination (c o * m b o)⁻¹ * (c o * m d o)⁻¹ * ass a b d ab ad bd
    have e1 : D b a = 1 - D a b := by linarith
    have e2 : D d b = 1 - D b d := by linarith
    rw [e1, e2] at as
    linarith
  have prY : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ i, c i * (Y a i * Y b i) = (1 - D a b) * Y a i + D a b * Y b i := by
    intro a ha b hb ab i
    have e : 1 - D a b = D b a := by linarith [flip a ha b hb ab]
    rw [e]
    simp only [hY, hD]
    linear_combination (c o * m a o)⁻¹ * (c o * m b o)⁻¹ * pr a b ab i
  -- weighted sums over `S`
  have sumS : ∀ i, i ≠ o → ∑ a ∈ S, m a o ^ 2 * Y a i = 0 := by
    intro i hi
    have k := col o i
    rw [ite_eq_right (Ne.symm hi)] at k
    have : c o * ∑ a ∈ S, m a o ^ 2 * Y a i = ∑ a, m a o * m a i := by
      rw [Finset.mul_sum, hSd, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h
      · rw [mY a (by simp [hSd, h]) i]; ring
      · rw [not_not.1 h]; ring
    rw [k] at this
    exact (mul_eq_zero.1 this).resolve_left ho
  have sq : ∀ a ∈ S, 0 < m a o ^ 2 := fun a ha => pow_pos (lt_of_le_of_ne (abs_nonneg _) (abs_pos.2 (hS a ha)).ne) 2 |> fun h => by rwa [sq_abs] at h
  have noPos : ∀ i, i ≠ o → ∀ r : ℝ, ∀ a ∈ S, 0 < r * Y a i → ∃ b ∈ S, r * Y b i < 0 := by
    intro i hi r a ha hpos
    by_contra hn
    push Not at hn
    have : 0 < ∑ a ∈ S, m a o ^ 2 * (r * Y a i) :=
      Finset.sum_pos' (fun b hb => mul_nonneg (sq b hb).le (hn b hb)) ⟨a, ha, mul_pos (sq a ha) hpos⟩
    have e : ∑ a ∈ S, m a o ^ 2 * (r * Y a i) = r * ∑ a ∈ S, m a o ^ 2 * Y a i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [e, sumS i hi, mul_zero] at this
    exact lt_irrefl _ this
  have ne : S.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty, hSd, Finset.filter_eq_empty_iff] at hn
    have k := col o o
    rw [ite_eq_left rfl, Finset.sum_eq_zero fun a _ => by rw [not_not.1 (hn (Finset.mem_univ a))]; ring] at k
    exact zero_ne_one k
  have spread : ∀ a ∈ S, ∀ b ∈ S, b ≠ a → D a b ≤ 0 → ∀ i, 0 < c i * Y a i → 0 ≤ c i * Y b i := by
    intro a ha b hb ba hd i hp
    have e := prY a ha b hb ba.symm i
    by_contra hn
    push Not at hn
    have e' : (c i * Y a i) * (c i * Y b i) = (1 - D a b) * (c i * Y a i) + D a b * (c i * Y b i) := by
      linear_combination c i * e
    nlinarith [mul_pos (show 0 < 1 - D a b by linarith) hp, mul_pos hp (neg_pos.2 hn),
      mul_nonneg (neg_nonneg.2 hd) (neg_nonneg.2 hn.le)]
  have scale : ∀ (a : Fin 3) (r : ℝ) i, ⟪u i, (r * (c o * m a o)⁻¹) • v a⟫_ℝ = r * Y a i := fun a r i => by
    rw [inner_smul_right]; simp only [hY, hm]; ring
  rcases coh.closest ne with ⟨a, ha, hmin⟩ | ⟨a, ha, b, hb, ab, d0, d1, hmin⟩
  · -- one member alone: it lies in the simplex, and is inside
    have le : ∀ i, i ≠ o → c i * Y a i ≤ 0 := by
      intro i hi
      by_contra hn
      push Not at hn
      obtain ⟨b, hb, hb'⟩ := noPos i hi (c i) a ha hn
      by_cases ba : b = a
      · rw [ba] at hb'; linarith
      · linarith [spread a ha b hb ba (hmin b hb ba) i hn]
    have tz : ∀ i, c i = 0 → Y a i = 0 := by
      intro i ci
      have hi : i ≠ o := by rintro rfl; exact ho ci
      by_contra hn
      obtain ⟨b, hb, hb'⟩ := noPos i hi (Y a i) a ha (mul_self_pos.2 hn)
      by_cases ba : b = a
      · rw [ba] at hb'; linarith [mul_self_nonneg (Y a i)]
      have e := prY a ha b hb (Ne.symm ba) i
      rw [ci, zero_mul] at e
      have hd := hmin b hb ba
      have : D a b * (Y a i * Y b i) = -((1 - D a b) * (Y a i * Y a i)) := by linear_combination -(Y a i) * e
      nlinarith [mul_pos (show 0 < 1 - D a b by linarith) (mul_self_pos.2 hn), mul_nonneg (neg_nonneg.2 hd) (neg_nonneg.2 hb'.le)]
    set g : Fin 3 → ℝ := fun b => ∑ i, (c i)⁻¹ * Y b i with hg
    have ga : 0 ≤ g a := by
      by_contra hn
      push Not at hn
      have all : ∀ b ∈ S, g b ≤ 0 := by
        intro b hb
        by_cases ba : b = a
        · rw [ba]; exact hn.le
        have hd := hmin b hb ba
        have e : (1 - D a b) * g a + D a b * g b = 0 := by
          have o1 := row a b (Ne.symm ba)
          have : ∑ i, Y a i * Y b i = 0 := by
            have : ∑ i, Y a i * Y b i = (c o * m a o)⁻¹ * (c o * m b o)⁻¹ * ∑ i, m a i * m b i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [hY]; ring
            rw [this, o1, mul_zero]
          rw [← this]
          simp only [hg, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases ci : c i = 0
          · rw [ci, tz i ci]; simp
          · have := prY a ha b hb (Ne.symm ba) i
            field_simp
            linear_combination -this
        by_contra hp
        push Not at hp
        nlinarith [mul_pos (show 0 < 1 - D a b by linarith) (neg_pos.2 hn), mul_nonneg (neg_nonneg.2 hd) hp.le]
      have tot : ∑ b ∈ S, m b o ^ 2 * g b = (c o)⁻¹ * (c o)⁻¹ := by
        have : ∀ b ∈ S, m b o ^ 2 * g b = ∑ i, (c i)⁻¹ * (m b o ^ 2 * Y b i) := fun b _ => by
          simp only [hg, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [Finset.sum_congr rfl this, Finset.sum_comm]
        simp only [← Finset.mul_sum]
        rw [Finset.sum_eq_single o]
        · congr 1
          have k := col o o
          rw [ite_eq_left rfl] at k
          have : ∑ b ∈ S, m b o ^ 2 * Y b o = (c o)⁻¹ * ∑ b, m b o * m b o := by
            rw [Finset.mul_sum, hSd, Finset.sum_filter]
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs with h
            · simp only [hY]; field_simp
            · rw [not_not.1 h]; ring
          rw [this, k, mul_one]
        · intro i _ hi; rw [sumS i hi, mul_zero]
        · exact fun h => absurd (Finset.mem_univ o) h
      have : 0 < (c o)⁻¹ * (c o)⁻¹ := mul_self_pos.2 (inv_ne_zero ho)
      linarith [Finset.sum_nonpos fun b hb => mul_nonpos_of_nonneg_of_nonpos (sq b hb).le (all b hb)]
    refine Or.inl ⟨a, 3 * (c o * m a o)⁻¹, _, mul_ne_zero (by norm_num) (inv_ne_zero (nz a ha)), ?_, ?_, ?_, rfl⟩
    · simp only [scale]
      have e : ∑ i, phi (c i) (3 * Y a i) = ∑ i, ((c i ^ 2)⁻¹ * Real.log |3 * (c i * Y a i) - 1|) + 3 * g a := by
        simp only [hg, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases ci : c i = 0
        · simp [phi, ci, tz i ci]
        · simp only [phi, ci, ite_false]
          rw [show c i * (3 * Y a i) = 3 * (c i * Y a i) by ring]
          field_simp
      rw [e]
      refine add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun i _ => ?_) ⟨o, Finset.mem_univ o, ?_⟩) (by linarith)
      · refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
        by_cases hi : i = o
        · rw [hi, Yo a ha]; norm_num
        · rw [abs_of_neg (by linarith [le i hi])]; linarith [le i hi]
      · refine mul_pos (by positivity) (Real.log_pos ?_)
        rw [Yo a ha]; norm_num
    · rw [scale, show c o * (3 * Y a o) = 3 * (c o * Y a o) by ring, Yo a ha]; norm_num
    · intro i hi
      rw [scale, show c i * (3 * Y a i) = 3 * (c i * Y a i) by ring]; linarith [le i hi]
  · -- two partners
    set d := D a b with hd
    have d1' : 0 < 1 - d := by linarith
    have p : ∀ i, (c i * Y a i - d) * (c i * Y b i - (1 - d)) = d * (1 - d) := fun i => by
      linear_combination c i * prY a ha b hb ab i
    have hdd := mul_pos d0 d1'
    have lt : ∀ i, i ≠ o → c i * Y a i < d := by
      intro i hi
      by_contra hn
      push Not at hn
      have k1 : 0 < c i * Y a i - d := by
        rcases hn.eq_or_lt with q | q
        · have := p i; rw [← q, sub_self, zero_mul] at this; linarith
        · linarith
      have k2 : 0 < c i * Y b i - (1 - d) := by
        have := p i
        by_contra hle
        push Not at hle
        nlinarith [mul_nonneg k1.le (neg_nonneg.2 hle)]
      obtain ⟨e, he, he'⟩ := noPos i hi (c i) a ha (by linarith)
      by_cases ea : e = a
      · rw [ea] at he'; linarith
      by_cases eb : e = b
      · rw [eb] at he'; linarith
      rcases hmin e he ea eb with q | q
      · linarith [spread a ha e he ea q i (by linarith)]
      · linarith [spread b hb e he eb q i (by linarith)]
    have lt' : ∀ i, i ≠ o → c i * Y b i < 1 - d := by
      intro i hi
      have := p i
      have := lt i hi
      by_contra hn
      push Not at hn
      nlinarith [mul_nonneg (sub_nonneg.2 this.le) (sub_nonneg.2 hn)]
    refine Or.inr ⟨a, b, ab, d⁻¹ * (c o * m a o)⁻¹, (1 - d)⁻¹ * (c o * m b o)⁻¹, _, _,
      mul_ne_zero (inv_ne_zero d0.ne') (inv_ne_zero (nz a ha)), mul_ne_zero (inv_ne_zero d1'.ne') (inv_ne_zero (nz b hb)),
      ⟨?_, ?_, rfl⟩, ⟨?_, ?_, rfl⟩, ?_⟩
    · rw [scale, show c o * (d⁻¹ * Y a o) = d⁻¹ * (c o * Y a o) by ring, Yo a ha, mul_one]
      exact (one_lt_inv₀ d0).2 d1
    · intro i hi
      rw [scale, show c i * (d⁻¹ * Y a i) = d⁻¹ * (c i * Y a i) by ring, inv_mul_lt_iff₀ d0, mul_one]
      exact lt i hi
    · rw [scale, show c o * ((1 - d)⁻¹ * Y b o) = (1 - d)⁻¹ * (c o * Y b o) by ring, Yo b hb, mul_one]
      exact (one_lt_inv₀ d1').2 (by linarith)
    · intro i hi
      rw [scale, show c i * ((1 - d)⁻¹ * Y b i) = (1 - d)⁻¹ * (c i * Y b i) by ring, inv_mul_lt_iff₀ d1', mul_one]
      exact lt' i hi
    · simp only [scale, ← Finset.sum_add_distrib]
      have : ∀ i, phi (c i) (d⁻¹ * Y a i) + phi (c i) ((1 - d)⁻¹ * Y b i) =
          (d⁻¹ * (c o * m a o)⁻¹ * ((1 - d)⁻¹ * (c o * m b o)⁻¹)) * (m a i * m b i) := fun i => by
        rw [phi_partner]
        · simp only [hY]; ring
        · have := prY a ha b hb ab i
          field_simp
          linear_combination this
      simp only [this, ← Finset.mul_sum]
      rw [row a b ab, mul_zero]

/-- A selection for every axis with a nonzero coefficient. -/
theorem diag_selection (hC : IsCubic C) (h : Diagonal C u c) (ho : c o ≠ 0) :
    IsSelection C (Sel (DiagN u c o)) ∧ Coherent (Sel (DiagN u c o)) :=
  diag_potential.selection hC fun v e => diag_hit ho v (by rw [← h _ _ _ (onb_frame v), e])

end CubicSelections
