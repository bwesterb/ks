import CubicCurve.Petersen
import CubicCurve.Frames

/-!
# Models: every choice of weights occurs, and its special directions are exactly the ten
-/

open scoped InnerProductSpace
open TriangleRules (E)

namespace CubicCurve

variable {p : Fin 4 → ℝ} {Φ : E →ₗ[ℝ] (Fin 4 → ℝ)}

theorem IsModel.inj (h : IsModel p Φ) {x : E} (hx : x ≠ 0) : Φ x ≠ 0 := by
  intro e
  have := h.isometry x x
  rw [e] at this
  exact hx (inner_self_eq_zero.1 (by rw [← this]; simp [mean]))

/-- An orthogonal basis of ℝ³ becomes an orthogonal basis of `H`. -/
theorem IsModel.isBase (h : IsModel p Φ) {x y z : E} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (xy : ⟪x, y⟫_ℝ = 0) (xz : ⟪x, z⟫_ℝ = 0) (yz : ⟪y, z⟫_ℝ = 0) : IsBase p (Φ x) (Φ y) (Φ z) :=
  ⟨⟨h.inj hx, h.inj hy, h.inj hz⟩, ⟨h.mean_zero x, h.mean_zero y, h.mean_zero z⟩,
    by rw [h.isometry, xy], by rw [h.isometry, xz], by rw [h.isometry, yz]⟩

/-- A nonzero function on four points satisfying three linear equations. -/
theorem exists_solution (a b c : Fin 4 → ℝ) : ∃ g : Fin 4 → ℝ, g ≠ 0 ∧ ∑ i, a i * g i = 0 ∧
    ∑ i, b i * g i = 0 ∧ ∑ i, c i * g i = 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![a, b, c, 0]
  have hM : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 3 (fun j => by simp [M])
  obtain ⟨g, hg, hne⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hM
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · simpa [M, Matrix.mulVec, dotProduct] using congrFun hne 0
  · simpa [M, Matrix.mulVec, dotProduct] using congrFun hne 1
  · simpa [M, Matrix.mulVec, dotProduct] using congrFun hne 2

/-- **Every choice of positive weights has a model.** -/
theorem exists_model (hp : IsWeight p) : ∃ Φ : E →ₗ[ℝ] (Fin 4 → ℝ), IsModel p Φ := by
  let q : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i => Real.sqrt (p i)
  have sq : ∀ i, Real.sqrt (p i) * Real.sqrt (p i) = p i := fun i => Real.mul_self_sqrt (hp.pos i).le
  have s0 : ∀ i, Real.sqrt (p i) ≠ 0 := fun i => (Real.sqrt_pos.2 (hp.pos i)).ne'
  have q0 : q ≠ 0 := fun e => s0 0 (congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) e)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let b := (stdOrthonormalBasis ℝ (Submodule.span ℝ {q})ᗮ).reindex
    (finCongr (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 4)) (n := 3) (v := q) q0))
  let T : E ≃ₗᵢ[ℝ] (Submodule.span ℝ {q})ᗮ := b.repr.symm
  have inn : ∀ y z : EuclideanSpace ℝ (Fin 4), ⟪y, z⟫_ℝ = ∑ i, y i * z i := by
    intro y z
    simp [PiLp.inner_apply, mul_comm]
  let Φ : E →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun x i => (T x : EuclideanSpace ℝ (Fin 4)) i / Real.sqrt (p i)
      map_add' := fun x y => by funext i; simp [add_div]
      map_smul' := fun t x => by funext i; simp [mul_div_assoc] }
  have Φa : ∀ x i, Φ x i = (T x : EuclideanSpace ℝ (Fin 4)) i / Real.sqrt (p i) := fun _ _ => rfl
  refine ⟨Φ, hp, fun x => ?_, fun x y => ?_, fun f hf => ?_⟩
  · have := Submodule.mem_orthogonal_singleton_iff_inner_right.1 (T x).2
    rw [inn] at this
    rw [mean, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    change p i * _ = Real.sqrt (p i) * _
    rw [Φa]
    nth_rw 1 [← sq i]
    have := s0 i
    field_simp
  · rw [← T.inner_map_map x y, Submodule.coe_inner, inn, mean]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.mul_apply, Φa, Φa]
    nth_rw 1 [← sq i]
    have := s0 i
    field_simp
  · let g : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i => Real.sqrt (p i) * f i
    have hg : g ∈ (Submodule.span ℝ {q})ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inn, ← hf, mean]
      refine Finset.sum_congr rfl fun i _ => ?_
      change Real.sqrt (p i) * (Real.sqrt (p i) * f i) = _
      rw [← mul_assoc, sq]
    refine ⟨T.symm ⟨g, hg⟩, ?_⟩
    funext i
    rw [Φa, T.apply_symm_apply]
    change Real.sqrt (p i) * f i / Real.sqrt (p i) = f i
    have := s0 i
    field_simp

theorem single_mean (hp : IsWeight p) (i : Fin 4) (g : Fin 4 → ℝ) :
    mean p (Pi.single i (1 / p i) * g) = g i := by
  have := (hp.pos i).ne'
  simp only [mean, Pi.mul_apply, Pi.single_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

theorem sub_mean (p f g : Fin 4 → ℝ) : mean p (f - g) = mean p f - mean p g := by
  simp [mean, mul_sub]

theorem rayA_mul (hp : IsWeight p) (i : Fin 4) (g : Fin 4 → ℝ) :
    mean p (rayA p i * g) = g i - mean p g := by
  rw [rayA, sub_mul, sub_mean, single_mean hp, one_mul]

theorem rayB_mul (hp : IsWeight p) (i j : Fin 4) (g : Fin 4 → ℝ) :
    mean p (rayB p i j * g) = g i - g j := by
  rw [rayB, sub_mul, sub_mean, single_mean hp, single_mean hp]

/-- The rays `A` and `B` are special. -/
theorem IsModel.special_of (h : IsModel p Φ) {x : E} {r : ℝ}
    (hx : (∃ i, Φ x = r • rayA p i) ∨ ∃ i j, Φ x = r • rayB p i j) : Special (mc p Φ) x := by
  intro y z xy xz yz
  rw [← h.isometry] at xy xz yz
  have hp := h.weight
  rw [mc, mul_assoc]
  by_cases r0 : r = 0
  · rcases hx with ⟨i, hx⟩ | ⟨i, j, hx⟩ <;> rw [hx, r0] <;> simp [mean]
  rcases hx with ⟨i, hx⟩ | ⟨i, j, hx⟩
  · rw [hx, mean_smul_mul, rayA_mul hp] at xy xz ⊢
    rw [h.mean_zero, sub_zero] at xy
    rw [yz, Pi.mul_apply, (mul_eq_zero.1 xy).resolve_left r0]; ring
  · rw [hx, mean_smul_mul, rayB_mul hp] at xy xz ⊢
    have e1 := (mul_eq_zero.1 xy).resolve_left r0
    have e2 := (mul_eq_zero.1 xz).resolve_left r0
    rw [Pi.mul_apply, Pi.mul_apply, sub_eq_zero.1 e1, sub_eq_zero.1 e2]; ring

/-- Two different points in the support of a function of mean zero. -/
theorem two_support (hp : IsWeight p) {g : Fin 4 → ℝ} (hg : g ≠ 0) (h0 : mean p g = 0) (k : Fin 4) :
    ∃ i, i ≠ k ∧ g i ≠ 0 := by
  by_contra hn
  push Not at hn
  have : mean p g = p k * g k := by
    rw [mean, Finset.sum_eq_single k (fun i _ hi => by rw [hn i hi, mul_zero])
      fun hk => absurd (Finset.mem_univ k) hk]
  rw [h0] at this
  have gk := (mul_eq_zero.1 this.symm).resolve_left (hp.pos k).ne'
  exact hg (funext fun i => by by_cases e : i = k; rw [e, gk]; rfl; exact hn i e)

theorem fin4 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ ∀ m, m = i ∨ m = j ∨ m = k ∨ m = l := by decide

theorem sum4 {i j k l : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (li : l ≠ i) (lj : l ≠ j)
    (lk : l ≠ k) (f : Fin 4 → ℝ) : ∑ m, f m = f i + f j + f k + f l := by
  have : (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
    revert i j k l; decide
  rw [this, Finset.sum_insert (by simp [ij, ik, li.symm]), Finset.sum_insert (by simp [jk, lj.symm]),
    Finset.sum_insert (by simp [lk.symm]), Finset.sum_singleton]
  ring

/-- **The special directions of a four-point model are exactly the ten rays `A`, `B`.** -/
theorem IsModel.special_iff (h : IsModel p Φ) {x : E} (hx : x ≠ 0) :
    Special (mc p Φ) x ↔
      (∃ i, ∃ r : ℝ, r ≠ 0 ∧ Φ x = r • rayA p i) ∨ ∃ i j, i ≠ j ∧ ∃ r : ℝ, r ≠ 0 ∧ Φ x = r • rayB p i j := by
  have hp := h.weight
  constructor
  swap
  · rintro (⟨i, r, -, e⟩ | ⟨i, j, -, r, -, e⟩)
    · exact h.special_of (Or.inl ⟨i, e⟩)
    · exact h.special_of (Or.inr ⟨i, j, e⟩)
  intro hs
  obtain ⟨β, hβ⟩ := hs.scalar (mc_cubic p Φ) hx
  have f0 := h.inj hx
  have fm := h.mean_zero x
  set f := Φ x with hf
  have ff := mean_sq_pos hp f0
  -- `(f - β) g` is a multiple of `f` for `g` orthogonal to `f`
  have key : ∀ g, mean p g = 0 → mean p (f * g) = 0 → ∃ b, ∀ i, (f i - β) * g i = b * f i := by
    intro g g0 fg
    obtain ⟨y, rfl⟩ := h.onto g g0
    have xy : ⟪x, y⟫_ℝ = 0 := by rw [← h.isometry]; exact fg
    set b := mean p (f * Φ y * f) / mean p (f * f) with hb
    set k := f * Φ y - β • Φ y - b • f with hk
    have k0 : mean p k = 0 := by
      rw [hk, sub_mean, sub_mean, mean_smul, mean_smul, fg, g0, fm]; ring
    obtain ⟨z, hz⟩ := h.onto k k0
    have kf : mean p (k * f) = 0 := by
      rw [hk, sub_mul, sub_mul, sub_mean, sub_mean, mean_smul_mul, mean_smul_mul,
        mul_comm (Φ y) f, fg, hb, div_mul_cancel₀ _ ff.ne']; ring
    have xz : ⟪x, z⟫_ℝ = 0 := by rw [← h.isometry, hz, mul_comm]; exact kf
    have e := hβ y z xy xz
    rw [mc, ← h.isometry, hz] at e
    have kk : mean p (k * k) = 0 := by
      nth_rw 1 [hk]
      rw [sub_mul, sub_mul, sub_mean, sub_mean, mean_smul_mul, mean_smul_mul, mul_comm f k, kf, e]
      ring
    have kz : k = 0 := by
      by_contra hne
      exact (mean_sq_pos hp hne).ne' kk
    refine ⟨b, fun i => ?_⟩
    have := congrFun kz i
    simp only [hk, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linarith
  -- a nonzero such `g` that vanishes at a given point
  have ex : ∀ l, ∃ g, g ≠ 0 ∧ mean p g = 0 ∧ g l = 0 ∧ ∃ b, ∀ i, (f i - β) * g i = b * f i := by
    intro l
    obtain ⟨g, g0, g1, g2, g3⟩ := exists_solution p (fun i => p i * f i) (Pi.single l 1)
    refine ⟨g, g0, g1, by simpa [Pi.single_apply] using g3, key g g1 ?_⟩
    rw [mean, ← g2]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.mul_apply]; ring
  obtain ⟨i, -, fi⟩ := two_support hp f0 fm 0
  obtain ⟨j, ji, fj⟩ := two_support hp f0 fm i
  by_cases β0 : β = 0
  · -- at most two values are not zero
    right
    have z : ∀ k, k ≠ i → k ≠ j → f k = 0 := by
      intro k ki kj
      by_contra fk
      obtain ⟨l, li, lj, lk, -⟩ := fin4 i j k ji.symm ki.symm kj.symm
      obtain ⟨g, g0, g1, gl, b, hb⟩ := ex l
      have c : ∀ m, f m ≠ 0 → g m = b := by
        intro m fm'
        have := hb m
        rw [β0, sub_zero, mul_comm] at this
        exact mul_right_cancel₀ fm' this
      rw [mean, sum4 ji.symm ki.symm kj.symm li lj lk, c i fi, c j fj, c k fk, gl] at g1
      have b0 : b = 0 := by
        have : (p i + p j + p k) * b = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left
          (by have := hp.pos i; have := hp.pos j; have := hp.pos k; positivity)
      apply g0
      funext m
      have all : ∀ i j k l m : Fin 4, i ≠ j → i ≠ k → j ≠ k → l ≠ i → l ≠ j → l ≠ k →
          m = i ∨ m = j ∨ m = k ∨ m = l := by decide
      rcases all i j k l m ji.symm ki.symm kj.symm li lj lk with e | e | e | e <;> rw [e]
      · rw [c i fi, b0]; rfl
      · rw [c j fj, b0]; rfl
      · rw [c k fk, b0]; rfl
      · exact gl
    have pi0 := (hp.pos i).ne'
    have pj0 := (hp.pos j).ne'
    refine ⟨i, j, ji.symm, p i * f i, mul_ne_zero pi0 fi, ?_⟩
    have s : p i * f i + p j * f j = 0 := by
      have := fm
      rw [mean, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single j] at this
      · exact this
      · intro k hk kj
        rw [z k (Finset.ne_of_mem_erase hk) kj, mul_zero]
      · exact fun hj => absurd (Finset.mem_erase.2 ⟨ji, Finset.mem_univ j⟩) hj
    funext m
    simp only [rayB, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
    by_cases mi : m = i
    · subst mi; simp [ji.symm]; field_simp
    by_cases mj : m = j
    · subst mj; simp [ji]; field_simp; linarith
    · simp [mi, mj, z m mi mj]
  · -- three values are equal to `β`
    left
    have step : ∀ l, f l ≠ 0 → ∃ a c, a ≠ c ∧ a ≠ l ∧ c ≠ l ∧ f a = β ∧ f c = β := by
      intro l fl
      obtain ⟨g, g0, g1, gl, b, hb⟩ := ex l
      have b0 : b = 0 := by
        have := hb l
        rw [gl, mul_zero] at this
        exact (mul_eq_zero.1 this.symm).resolve_right fl
      have s : ∀ m, g m ≠ 0 → f m = β := by
        intro m gm
        have := hb m
        rw [b0, zero_mul] at this
        linarith [(mul_eq_zero.1 this).resolve_right gm]
      obtain ⟨a, al, ga⟩ := two_support hp g0 g1 l
      obtain ⟨c, ca, gc⟩ := two_support hp g0 g1 a
      exact ⟨a, c, ca.symm, al, fun e => gc (by rw [e, gl]), s a ga, s c gc⟩
    obtain ⟨a, -, -, -, -, fa, -⟩ := step i fi
    obtain ⟨c, d, cd, ca, da, fc, fd⟩ := step a (by rw [fa]; exact β0)
    obtain ⟨l, la, lc, ld, all⟩ := fin4 a c d ca.symm da.symm cd
    refine ⟨l, -β, neg_ne_zero.2 β0, ?_⟩
    have s := fm
    have t := hp.sum_one
    rw [mean, sum4 ca.symm da.symm cd la lc ld, fa, fc, fd] at s
    rw [sum4 ca.symm da.symm cd la lc ld] at t
    have pl := (hp.pos l).ne'
    funext m
    simp only [rayA, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply, Pi.one_apply]
    rcases all m with e | e | e | e <;> rw [e]
    · rw [fa, ite_eq_right la.symm]; ring
    · rw [fc, ite_eq_right lc.symm]; ring
    · rw [fd, ite_eq_right ld.symm]; ring
    · rw [ite_eq_left rfl]
      field_simp
      linear_combination s - β * t

end CubicCurve
