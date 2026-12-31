import ExceptionalProducts.Basic
/-!
# Linear algebra over `ℚ`, and the image with all splits 1/2

The unknown logarithms are elements `L v i` of a vector space `U` over `ℚ`, the right sides are among the elements `g c`, `c : κ`
(finitely many).  `U = ℝ` for one system, `U = ℝ³` for three systems with the same pattern at the same time.
A `ℚ`-linear functional `f : U → ℚ` turns the equations into equations over `ℚ`: with `f = 0` on all right sides `f ∘ L` solves
the homogeneous system, with `f = -1` on all right sides it solves the system of the uniform split.
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

/-! ### Functionals with given values -/

theorem clear_den {κ : Type*} [Fintype κ] (m : κ → ℚ) : ∃ (N : ℤ) (z : κ → ℤ), N ≠ 0 ∧ ∀ i, (z i : ℚ) = N * m i := by
  classical
  refine ⟨∏ i, ((m i).den : ℤ), fun i => (∏ j ∈ Finset.univ.erase i, ((m j).den : ℤ)) * (m i).num, ?_, fun i => ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (m i).den_ne_zero
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have := Rat.mul_den_eq_num (m i)
    push_cast; rw [← this]; ring

/-- **Either there is an integer relation between the `g i` that the `c i` do not satisfy, or a linear functional takes the values `c i`.** -/
theorem exists_functional {U κ : Type*} [AddCommGroup U] [Module ℚ U] [Fintype κ] (g : κ → U) (c : κ → ℚ)
    (h : ∀ z : κ → ℤ, ∑ i, (z i : ℚ) • g i = 0 → ∑ i, (z i : ℚ) * c i = 0) : ∃ f : U →ₗ[ℚ] ℚ, ∀ i, f (g i) = c i := by
  classical
  let G := Fintype.linearCombination ℚ g
  let C := Fintype.linearCombination ℚ c
  have hk : LinearMap.ker G ≤ LinearMap.ker C := by
    intro m hm
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hm ⊢
    obtain ⟨N, z, hN, hz⟩ := clear_den m
    have hN : (N : ℚ) ≠ 0 := by exact_mod_cast hN
    have := h z (by simp only [hz, mul_smul, ← Finset.smul_sum]; rw [hm, smul_zero])
    simp only [hz, mul_assoc, ← Finset.mul_sum] at this
    simpa [hN] using this
  obtain ⟨s, hs⟩ := LinearMap.exists_leftInverse_of_injective ((LinearMap.ker G).liftQ G le_rfl) (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  refine ⟨((LinearMap.ker G).liftQ C hk).comp s, fun i => ?_⟩
  have e : g i = (LinearMap.ker G).liftQ G le_rfl (Submodule.Quotient.mk (Pi.single i 1)) := by
    rw [Submodule.liftQ_apply, Fintype.linearCombination_apply_single, one_smul]
  rw [e, LinearMap.comp_apply, ← LinearMap.comp_apply s, hs, LinearMap.id_apply, Submodule.liftQ_apply, Fintype.linearCombination_apply_single, one_smul]

/-! ### Logarithmic solutions -/

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

/-- `L` solves the equations (3) with right sides among the `g c`: for orthogonal `v`, `w` with exactly two nonzero products these are
equal; with three nonzero products, the largest at `k`, the logarithm at `i ≠ k` minus the one at `k` is some `g c`. -/
structure LogSol {U κ : Type*} [AddCommGroup U] (x : V → E) (L : V → Fin 3 → U) (g : κ → U) : Prop where
  two : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → ∀ i j k, D i j k → co b (x v) k * co b (x w) k = 0 → co b (x v) i * co b (x w) i ≠ 0 →
    L v i + L w i = L v j + L w j
  three : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → Interior b (x v) → Interior b (x w) → ∀ i j k, D i j k →
    absProd b (x v) (x w) i + absProd b (x v) (x w) j = absProd b (x v) (x w) k → ∃ c, L v i + L w i = L v k + L w k + g c

theorem sum3 {i j k : Fin 3} (_ : D i j k) (P : Fin 3 → ℝ) (h : P i + P j + P k = 0) :
    |P i| + |P j| = |P k| ∨ |P i| + |P k| = |P j| ∨ |P j| + |P k| = |P i| := by
  rcases abs_cases (P i) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (P j) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (P k) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h1, h2, h3] <;>
    first | (left; linarith) | (right; left; linarith) | (right; right; linarith)

theorem interior_of {p q : E} {i j k : Fin 3} (d : D i j k) (hi : co b p i * co b q i ≠ 0) (hj : co b p j * co b q j ≠ 0)
    (hk : co b p k * co b q k ≠ 0) : Interior b p ∧ Interior b q :=
  ⟨fun l => by rcases d.cov l with rfl | rfl | rfl <;> exact left_ne_zero_of_mul ‹_›,
    fun l => by rcases d.cov l with rfl | rfl | rfl <;> exact right_ne_zero_of_mul ‹_›⟩

variable {U κ : Type*} [AddCommGroup U] [Module ℚ U] {L : V → Fin 3 → U} {g : κ → U}

/-- A functional that kills all right sides gives a solution of the homogeneous system. -/
theorem LogSol.homog (h : LogSol b x L g) (f : U →ₗ[ℚ] ℚ) (hf : ∀ c, f (g c) = 0) : Homog b x fun v i => (f (L v i) : ℝ) := by
  intro v w h0 i j pi pj
  by_cases ij : i = j
  · rw [ij]
  obtain ⟨k, d⟩ := ex_D2 ij
  have main : f (L v i) + f (L w i) = f (L v j) + f (L w j) := by
    rw [← map_add, ← map_add]
    by_cases pk : co b (x v) k * co b (x w) k = 0
    · rw [h.two v w h0 i j k d pk pi]
    · obtain ⟨hv, hw⟩ := interior_of b d pi pj pk
      have t := fun i j k d e => h.three v w h0 hv hw i j k d e
      rcases sum3 d (fun i => co b (x v) i * co b (x w) i) (orth_D b d h0) with e | e | e
      · obtain ⟨c, e1⟩ := t i j k d e
        obtain ⟨c', e2⟩ := t j i k ⟨d.1.symm, d.2.2, d.2.1⟩ (by rw [add_comm]; exact e)
        rw [e1, e2, map_add, map_add _ _ (g c'), hf, hf]
      · obtain ⟨c, e1⟩ := t i k j d.s e
        rw [e1, map_add _ _ (g c), hf, add_zero]
      · obtain ⟨c, e1⟩ := t j k i d.r1 e
        rw [e1, map_add _ _ (g c), hf, add_zero]
  show (f (L v i) : ℝ) + f (L w i) = f (L v j) + f (L w j)
  exact_mod_cast main

/-! ### The image with all splits 1/2 -/

/-- Sign times a power of 2. -/
noncomputable def pw (r k : ℝ) : ℝ := r / |r| * 2 ^ k

theorem pw_zero {k : ℝ} : pw 0 k = 0 := by simp [pw]
theorem pw_ne {r k : ℝ} (h : r ≠ 0) : pw r k ≠ 0 :=
  mul_ne_zero (div_ne_zero h (abs_ne_zero.2 h)) (Real.rpow_pos_of_pos two_pos _).ne'
theorem pw_mul {r s k l : ℝ} : pw r k * pw s l = r * s / |r * s| * 2 ^ (k + l) := by
  unfold pw; rw [Real.rpow_add two_pos, abs_mul]; ring
theorem abs_pw {r k : ℝ} (h : r ≠ 0) : |pw r k| = 2 ^ k := by
  unfold pw
  rw [abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.2 h), one_mul, abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
theorem sign_pw {r k : ℝ} : SignType.sign (pw r k) = SignType.sign r := by
  have p := Real.rpow_pos_of_pos (two_pos (α := ℝ)) k
  unfold pw
  rcases lt_trichotomy r 0 with h | h | h
  · rw [sign_neg h, sign_neg (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h (abs_pos.2 h.ne)) p)]
  · simp [h]
  · rw [sign_pos h, sign_pos (by positivity)]

theorem unit_neg {r s : ℝ} (h : r + s = 0) : r / |r| = -(s / |s|) := by
  have : r = -s := by linarith
  rw [this, abs_neg, neg_div]

theorem unit3 {r s t : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (h : r + s + t = 0) (a : |r| + |s| = |t|) :
    r / |r| = -(t / |t|) ∧ s / |s| = -(t / |t|) := by
  rcases lt_or_gt_of_ne hr with r0 | r0 <;> rcases lt_or_gt_of_ne hs with s0 | s0
  · have t0 : 0 < t := by linarith
    rw [abs_of_neg r0, abs_of_neg s0, abs_of_pos t0, div_neg, div_neg, div_self hr, div_self hs, div_self t0.ne']; simp
  · rw [abs_of_neg r0, abs_of_pos s0] at a
    rcases abs_cases t with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at a <;> exfalso <;> linarith
  · rw [abs_of_pos r0, abs_of_neg s0] at a
    rcases abs_cases t with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at a <;> exfalso <;> linarith
  · have t0 : t < 0 := by linarith
    rw [abs_of_pos r0, abs_of_pos s0, abs_of_neg t0, div_neg, div_self hr, div_self hs, div_self t0.ne]; simp

/-- **The uniform image** (section 2): a functional with value `-1` on all right sides gives vectors with the same signs and zeros of the
coordinates, absolute values rational powers of 2, that keep all right angles. -/
theorem LogSol.image (h : LogSol b x L g) (f : U →ₗ[ℚ] ℚ) (hf : ∀ c, f (g c) = -1) (h0 : ∀ v, x v ≠ 0) :
    ∃ y : V → E, (∀ v, y v ≠ 0) ∧ (∀ v w, ⟪x v, x w⟫_ℝ = 0 → ⟪y v, y w⟫_ℝ = 0) ∧
      (∀ v i, SignType.sign (co b (y v) i) = SignType.sign (co b (x v) i)) ∧
      (∀ v i, co b (x v) i ≠ 0 → |co b (y v) i| = 2 ^ ((f (L v i) : ℚ) : ℝ)) := by
  let y : V → E := fun v => vec b fun i => pw (co b (x v) i) (f (L v i))
  have cy : ∀ v i, co b (y v) i = pw (co b (x v) i) (f (L v i)) := fun v i => by simp only [y, co_vec]
  have pr : ∀ v w i, co b (y v) i * co b (y w) i =
      co b (x v) i * co b (x w) i / |co b (x v) i * co b (x w) i| * 2 ^ (((f (L v i + L w i) : ℚ)) : ℝ) := by
    intro v w i; rw [cy, cy, pw_mul, map_add]; push_cast; rfl
  -- the three products of an orthogonal pair
  have tri : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → Interior b (x v) → Interior b (x w) → ∀ i j k, D i j k →
      |co b (x v) i * co b (x w) i| + |co b (x v) j * co b (x w) j| = |co b (x v) k * co b (x w) k| →
      co b (y v) i * co b (y w) i = co b (y v) j * co b (y w) j ∧
        co b (y v) i * co b (y w) i + co b (y v) j * co b (y w) j + co b (y v) k * co b (y w) k = 0 := by
    intro v w o hv hw i j k d e
    obtain ⟨u1, u2⟩ := unit3 (r := co b (x v) i * co b (x w) i) (s := co b (x v) j * co b (x w) j) (mul_ne_zero (hv i) (hw i))
      (mul_ne_zero (hv j) (hw j)) (orth_D b d o) e
    obtain ⟨c, e1⟩ := h.three v w o hv hw i j k d e
    obtain ⟨c', e2⟩ := h.three v w o hv hw j i k ⟨d.1.symm, d.2.2, d.2.1⟩ (by rw [add_comm]; exact e)
    have half : ∀ q : ℚ, (2 : ℝ) ^ ((q + -1 : ℚ) : ℝ) = 2 ^ (q : ℝ) / 2 := by
      intro q; push_cast; rw [← sub_eq_add_neg, Real.rpow_sub_one two_ne_zero]
    rw [pr, pr, pr, e1, e2, map_add _ _ (g c), map_add _ _ (g c'), hf, hf, half, u1, u2]
    exact ⟨rfl, by ring⟩
  have nz : ∀ v, y v ≠ 0 := by
    intro v e
    apply co_ne b (h0 v); ext i
    by_contra n
    have := pw_ne (k := (f (L v i) : ℚ)) n
    rw [← cy, e] at this; simp [co] at this
  refine ⟨y, nz, ?_, fun v i => by rw [cy, sign_pw], fun v i hi => by rw [cy, abs_pw hi]⟩
  · intro v w o
    have base : ∀ i j k, D i j k → co b (x v) k * co b (x w) k = 0 → ⟪y v, y w⟫_ℝ = 0 := by
      intro i j k d pk
      have s := orth_D b d o
      rw [pk, add_zero] at s
      rw [orth_iff b, d.dot, pr v w k, pk, zero_div, zero_mul, add_zero, pr, pr]
      by_cases pi : co b (x v) i * co b (x w) i = 0
      · rw [pi] at s ⊢; rw [zero_add] at s; rw [s]; simp
      · rw [h.two v w o i j k d pk pi, unit_neg s]; ring
    by_cases p0 : co b (x v) 0 * co b (x w) 0 = 0
    · exact base 1 2 0 (by unfold D; decide) p0
    by_cases p1 : co b (x v) 1 * co b (x w) 1 = 0
    · exact base 0 2 1 (by unfold D; decide) p1
    by_cases p2 : co b (x v) 2 * co b (x w) 2 = 0
    · exact base 0 1 2 (by unfold D; decide) p2
    have d : D 0 1 2 := by unfold D; decide
    obtain ⟨hv, hw⟩ := interior_of b d p0 p1 p2
    rw [orth_iff b, d.dot]
    rcases sum3 d (fun i => co b (x v) i * co b (x w) i) (orth_D b d o) with e | e | e
    · exact (tri v w o hv hw _ _ _ d e).2
    · have := (tri v w o hv hw _ _ _ d.s e).2; linarith
    · have := (tri v w o hv hw _ _ _ d.r1 e).2; linarith

end ExceptionalProducts
