import RaySign.Slope
import LinearRelations.Main

/-!
# Wings (math-model 072f): main theorems

`B` is an orthonormal basis (the fixed frame) and `K` a subfield of the real numbers.

* `two_wings`: result 1, a ray with two different wings is algebraic over `K`;
* `wing_algebraic`: a base `x, y, z` with a wing at each axis: if a fixed ray `a` of the wing at `x` is not a fixed ray of the two other wings, then
  `x` is algebraic over `K`;
* `three_wings`: **all nine rays are algebraic over `K`** as soon as the six fixed rays are different.  This is stronger than result 2 of the text: its
  second case (nine rational functions of one transcendental slope) does not occur;
* `three_wings_one`: the same if only one of the six fixed rays is different from the other five;
* `no_three_wings`: over a field `K` that contains all real numbers algebraic over it there are no such nine rays outside `K`, in any set of rays.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations

namespace RaySign

variable {K : Subfield ℝ} {B : OrthonormalBasis (Fin 3) ℝ E} {x y z u v u' v' a b a' b' c d e f p q : E}

/-- The coordinates in the frame. -/
noncomputable def co (B : OrthonormalBasis (Fin 3) ℝ E) (p : E) : Fin 3 → ℝ := fun i => B.toBasis.repr p i

theorem inner_co (p q : E) : ⟪p, q⟫_ℝ = dt (co B p) (co B q) := by
  rw [← B.repr.inner_map_map, PiLp.inner_apply, Fin.sum_univ_three]
  simp [co, dt, mul_comm]

theorem co_inj (h : co B p = co B q) : p = q := B.toBasis.repr.injective (Finsupp.ext fun i => congrFun h i)

theorem co_smul (r : ℝ) (p : E) : co B (r • p) = fun i => r * co B p i := by funext i; simp [co]

theorem co_ne (h : p ≠ 0) : co B p ≠ 0 := fun h0 => h (co_inj (B := B) (by rw [h0]; funext i; simp [co]))

theorem co_apart (h : Apart p q) : Dif (co B p) (co B q) := fun r hr => h r (co_inj (B := B) (by rw [hr, co_smul]))

/-- The coordinates of a `K`-ray. -/
theorem kray_co (h : IsKRay K B.toBasis p) : ∃ (k : Fin 3 → K) (r : ℝ), r ≠ 0 ∧ co B p = fun i => r * rl k i := by
  obtain ⟨-, r, hr, h⟩ := h
  refine ⟨fun i => ⟨_, h i⟩, r⁻¹, inv_ne_zero hr, funext fun i => ?_⟩
  simp only [rl, co]; rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]

theorem kray_of_co (h0 : p ≠ 0) {k : Fin 3 → ℝ} (hk : ∀ i, k i ∈ K) {r : ℝ} (h : co B p = fun i => r * k i) : IsKRay K B.toBasis p := by
  have r0 : r ≠ 0 := by rintro rfl; exact co_ne (B := B) h0 (by rw [h]; funext i; simp)
  refine ⟨h0, r⁻¹, inv_ne_zero r0, fun i => ?_⟩
  have := congrFun h i
  simp only [co] at this
  rw [this, ← mul_assoc, inv_mul_cancel₀ r0, one_mul]; exact hk i

theorem le_algField (K : Subfield ℝ) : K ≤ algField K := fun r hr =>
  (mem_algebraicClosure_iff (F := K) (E := ℝ)).2 (isAlgebraic_algebraMap (⟨r, hr⟩ : K))

theorem mem_algField {r : ℝ} : r ∈ algField K ↔ IsAlgebraic K r := mem_algebraicClosure_iff

theorem kray_mono {F : Subfield ℝ} (hF : K ≤ F) {β : Module.Basis (Fin 3) ℝ E} (h : IsKRay K β p) : IsKRay F β p := by
  obtain ⟨h0, r, hr, h⟩ := h; exact ⟨h0, r, hr, fun i => hF (h i)⟩

/-- `algField K` is algebraically closed in the real numbers. -/
theorem algField_closed {r : ℝ} (h : IsAlgebraic (algField K) r) : r ∈ algField K := by
  have h1 : IsAlgebraic (algebraicClosure K ℝ) r := h
  exact mem_algField.2 (h1.restrictScalars K)

theorem apart_symm (hp : p ≠ 0) (h : Apart p q) : Apart q p := fun r hr => by
  have r0 : r ≠ 0 := by rintro rfl; exact hp (by rw [hr, zero_smul])
  exact h r⁻¹ (by rw [hr, smul_smul, inv_mul_cancel₀ r0, one_smul])

/-- A `K`-ray and a ray that is no `K`-ray are different. -/
theorem apart_kray (h0 : q ≠ 0) (hp : IsKRay K B.toBasis p) (hq : ¬IsKRay K B.toBasis q) : Apart p q := fun r hr => by
  obtain ⟨k, c, -, h⟩ := kray_co hp
  exact hq (kray_of_co (B := B) (k := rl k) (r := r * c) h0 (fun i => (k i).2) (by rw [hr, co_smul, h]; funext i; ring))

/-! ### One wing -/

theorem Wing.symm (h : Wing K B x u v a b) : Wing K B x v u b a :=
  ⟨h.x0, h.v0, h.u0, h.xv, h.xu, by rw [real_inner_comm]; exact h.uv, h.vb, h.ua, h.kb, h.ka, h.xK, h.vK, h.uK, apart_symm h.ka.1 h.ab⟩

/-- A ray at right angles to two different rays is determined. -/
theorem same (p0 : p ≠ 0) (pq : Apart p q) (u0 : u ≠ 0) (h1 : ⟪p, u⟫_ℝ = 0) (h2 : ⟪q, u⟫_ℝ = 0) (h3 : ⟪p, v⟫_ℝ = 0) (h4 : ⟪q, v⟫_ℝ = 0) :
    ∃ r : ℝ, v = r • u :=
  parallel p0 pq u0 (by rwa [real_inner_comm]) (by rwa [real_inner_comm]) (by rwa [real_inner_comm]) (by rwa [real_inner_comm])

/-- **The two fixed rays of a wing are not at a right angle** (the ring `a, u, v, b`). -/
theorem Wing.dot_ne (h : Wing K B x u v a b) : ⟪a, b⟫_ℝ ≠ 0 := fun h0 => by
  obtain ⟨r, hr⟩ := same h.ka.1 (apart_kray h.v0 h.ka h.vK) h.kb.1 h0 h.vb (by rw [real_inner_comm]; exact h.ua) (by rw [real_inner_comm]; exact h.uv)
  exact apart_kray h.u0 h.kb h.uK r hr

/-- When `x` is algebraic so are its leaves. -/
theorem Wing.leaf (h : Wing K B x u v a b) (hx : AlgRay K B x) : AlgRay K B u ∧ AlgRay K B v := by
  have hG := gramIn_orthonormal (algField K) B
  have ax := apart_kray h.x0 h.ka h.xK
  have bx := apart_kray h.x0 h.kb h.xK
  exact ⟨kray_of_two hG h.u0 (kray_mono (le_algField K) h.ka) hx ax h.ua (by rw [real_inner_comm]; exact h.xu),
    kray_of_two hG h.v0 (kray_mono (le_algField K) h.kb) hx bx h.vb (by rw [real_inner_comm]; exact h.xv)⟩

/-- The coordinates of a wing. -/
theorem Wing.param (h : Wing K B x u v a b) {ka kb : Fin 3 → K} {ra rb : ℝ} (ra0 : ra ≠ 0) (rb0 : rb ≠ 0) (ea : co B a = fun i => ra * rl ka i)
    (eb : co B b = fun i => rb * rl kb i) : ∃ p s, Param ka kb p s (co B u) (co B v) (co B x) := by
  have d1 : ∀ {q k : Fin 3 → ℝ} {r : ℝ}, r ≠ 0 → dt q (fun i => r * k i) = 0 → dt q k = 0 := fun {q k r} hr h => by
    rw [show dt q (fun i => r * k i) = r * dt q k by simp only [dt]; ring] at h; exact (mul_eq_zero.1 h).resolve_left hr
  refine exists_param (fun h0 => co_ne (B := B) h.ka.1 (by rw [ea, h0]; funext i; simp)) (fun h0 => co_ne (B := B) h.kb.1 (by rw [eb, h0]; funext i; simp))
    (fun r hr => ?_) (co_ne h.u0) (co_ne h.v0) (co_ne h.x0) (by rw [← inner_co]; exact h.xu) (by rw [← inner_co]; exact h.xv)
    (by rw [← inner_co]; exact h.uv) (d1 ra0 (by rw [← ea, ← inner_co]; exact h.ua)) (d1 rb0 (by rw [← eb, ← inner_co]; exact h.vb))
    fun k c hk => h.uK (kray_of_co h.u0 (k := rl k) (fun i => (k i).2) hk)
  refine co_apart (B := B) h.ab (rb * r / ra) ?_
  rw [eb, hr, ea]; funext i; field_simp

/-- Fixed rays that are different have different representatives. -/
theorem dif_rep {ka kb : Fin 3 → K} {ra rb : ℝ} (ra0 : ra ≠ 0) (rb0 : rb ≠ 0) (ea : co B a = fun i => ra * rl ka i)
    (eb : co B b = fun i => rb * rl kb i) (ab : Apart a b) : Dif (rl ka) (rl kb) := fun r hr => by
  refine co_apart (B := B) ab (rb * r / ra) ?_
  rw [eb, hr, ea]; funext i; field_simp

/-- An algebraic slope: `x` is algebraic. -/
theorem alg_of_slope {ka kb kp : Fin 3 → K} {s : ℝ} {u v : Fin 3 → ℝ} (h0 : x ≠ 0) (h : Param ka kb kp s u v (co B x)) (hs : IsAlgebraic K s) :
    AlgRay K B x := by
  obtain ⟨m, -, hm⟩ := h.hx
  have S : s ∈ algField K := mem_algField.2 hs
  have k : ∀ (k : Fin 3 → K) i, rl k i ∈ algField K := fun k i => le_algField K (k i).2
  have w : ∀ i, rl kp i + s * rl (cr ka kp) i ∈ algField K := fun i => add_mem (k _ i) (mul_mem S (k _ i))
  have D : ∀ {p q : Fin 3 → ℝ}, (∀ i, p i ∈ algField K) → (∀ i, q i ∈ algField K) → dt p q ∈ algField K := fun hp hq =>
    add_mem (add_mem (mul_mem (hp 0) (hq 0)) (mul_mem (hp 1) (hq 1))) (mul_mem (hp 2) (hq 2))
  exact kray_of_co h0 (fun i => sub_mem (mul_mem (k _ i) (D w w)) (mul_mem (w i) (D (k _) w))) hm

/-! ### Result 1 -/

/-- **A ray with two different wings is algebraic over `K`.**  "Different": the leaf `u` of the first wing is no leaf of the second one. -/
theorem two_wings (h : Wing K B x u v a b) (h' : Wing K B x u' v' a' b') (h1 : Apart u u') (h2 : Apart u v') :
    AlgRay K B x ∧ AlgRay K B u ∧ AlgRay K B v ∧ AlgRay K B u' ∧ AlgRay K B v' := by
  suffices hx : AlgRay K B x from ⟨hx, (h.leaf hx).1, (h.leaf hx).2, (h'.leaf hx).1, (h'.leaf hx).2⟩
  have ax := apart_kray h.x0 h.ka h.xK
  have aa : Apart a a' := fun r hr => by
    have r0 : r ≠ 0 := by rintro rfl; exact h'.ka.1 (by rw [hr, zero_smul])
    have : ⟪a, u'⟫_ℝ = 0 := by
      have := h'.ua; rw [hr, real_inner_smul_right, real_inner_comm] at this; exact (mul_eq_zero.1 this).resolve_left r0
    obtain ⟨m, hm⟩ := same h.ka.1 ax h.u0 (by rw [real_inner_comm]; exact h.ua) h.xu this h'.xu
    exact h1 m hm
  have ab : Apart a b' := fun r hr => by
    have r0 : r ≠ 0 := by rintro rfl; exact h'.kb.1 (by rw [hr, zero_smul])
    have : ⟪a, v'⟫_ℝ = 0 := by
      have := h'.vb; rw [hr, real_inner_smul_right, real_inner_comm] at this; exact (mul_eq_zero.1 this).resolve_left r0
    obtain ⟨m, hm⟩ := same h.ka.1 ax h.u0 (by rw [real_inner_comm]; exact h.ua) h.xu this h'.xv
    exact h2 m hm
  obtain ⟨ka, ra, ra0, ea⟩ := kray_co h.ka
  obtain ⟨kb, rb, rb0, eb⟩ := kray_co h.kb
  obtain ⟨kc, rc, rc0, ec⟩ := kray_co h'.ka
  obtain ⟨kd, rd, rd0, ed⟩ := kray_co h'.kb
  obtain ⟨p, s, P⟩ := h.param ra0 rb0 ea eb
  obtain ⟨p', s', P'⟩ := h'.param rc0 rd0 ec ed
  exact alg_of_slope h.x0 P (P.alg_of_con (dif_rep ra0 rc0 ea ec aa) (dif_rep ra0 rd0 ea ed ab) P'.con)

/-! ### A base with three wings -/

/-- **A base `x, y, z` with a wing at each axis.**  If the fixed ray `a` of the wing at `x` is different from the four fixed rays of the two other wings,
`x` is algebraic over `K`. -/
theorem wing_algebraic {u₁ v₁ u₂ v₂ u₃ v₃ : E} (xy : ⟪x, y⟫_ℝ = 0) (xz : ⟪x, z⟫_ℝ = 0) (yz : ⟪y, z⟫_ℝ = 0) (h₁ : Wing K B x u₁ v₁ a b)
    (h₂ : Wing K B y u₂ v₂ c d) (h₃ : Wing K B z u₃ v₃ e f) (ac : Apart a c) (ad : Apart a d) (ae : Apart a e) (af : Apart a f) : AlgRay K B x := by
  obtain ⟨ka, ra, ra0, ea⟩ := kray_co h₁.ka
  obtain ⟨kb, rb, rb0, eb⟩ := kray_co h₁.kb
  obtain ⟨kc, rc, rc0, ec⟩ := kray_co h₂.ka
  obtain ⟨kd, rd, rd0, ed⟩ := kray_co h₂.kb
  obtain ⟨ke, re, re0, ee⟩ := kray_co h₃.ka
  obtain ⟨kf, rf, rf0, ef⟩ := kray_co h₃.kb
  obtain ⟨p, s, P⟩ := h₁.param ra0 rb0 ea eb
  obtain ⟨_, _, P₂⟩ := h₂.param rc0 rd0 ec ed
  obtain ⟨_, _, P₃⟩ := h₃.param re0 rf0 ee ef
  have xy' : dt (co B x) (co B y) = 0 := by rw [← inner_co]; exact xy
  have dif : Dif (co B x) (co B y) := fun r hr => by
    rw [hr, show dt (co B x) (fun i => r * co B x i) = r * dt (co B x) (co B x) by simp only [dt]; ring] at xy'
    have : r = 0 := (mul_eq_zero.1 xy').resolve_right (dt_pos (co_ne h₁.x0)).ne'
    exact co_ne (B := B) h₂.x0 (by rw [hr, this]; funext i; simp)
  obtain ⟨r, hr⟩ := eq_cr (w := co B z) (co_ne h₁.x0) dif (by rw [← inner_co]; exact xz) (by rw [← inner_co]; exact yz)
  have r0 : r ≠ 0 := by rintro rfl; exact co_ne (B := B) h₃.x0 (by rw [hr]; funext i; simp)
  have C₃ := P₃.con
  rw [hr, con_smul] at C₃
  exact alg_of_slope h₁.x0 P (P.alg_of_base (co_ne h₁.x0) (dif_rep ra0 rc0 ea ec ac) (dif_rep ra0 rd0 ea ed ad) (dif_rep ra0 re0 ea ee ae)
    (dif_rep ra0 rf0 ea ef af) (co_ne h₂.x0) xy' P₂.con ((mul_eq_zero.1 C₃).resolve_left (by positivity)))

/-- `y ⊥ x` with a wing at `y`: when `x` is algebraic, so is `y`. -/
theorem Wing.next (h : Wing K B y u v c d) (hx : AlgRay K B x) (cx : Apart c x) (xy : ⟪x, y⟫_ℝ = 0) : AlgRay K B y := by
  obtain ⟨kc, rc, rc0, ec⟩ := kray_co h.ka
  obtain ⟨kd, rd, rd0, ed⟩ := kray_co h.kb
  obtain ⟨_, _, P⟩ := h.param rc0 rd0 ec ed
  have C := P.con
  obtain ⟨kx, rx, rx0, ex⟩ := kray_co hx
  have kx0 : rl kx ≠ 0 := fun h0 => co_ne (B := B) hx.1 (by rw [ex, h0]; funext i; simp)
  obtain ⟨g, g0, xg⟩ := exists_perp kx
  obtain ⟨α, β, hy⟩ := in_plane (w := co B y) kx0 g0 xg (by
    have : dt (co B x) (co B y) = 0 := by rw [← inner_co]; exact xy
    rw [ex, show dt (fun i => rx * rl kx i) (co B y) = rx * dt (rl kx) (co B y) by simp only [dt]; ring] at this
    exact (mul_eq_zero.1 this).resolve_left rx0)
  have kF : ∀ (k : Fin 3 → algField K) i, rl k i ∈ algField K := fun k i => (k i).2
  have kK : ∀ (k : Fin 3 → K) i, rl k i ∈ algField K := fun k i => le_algField K (k i).2
  rw [← rl_cr] at hy
  by_cases b0 : β = 0
  · exact kray_of_co h.x0 (kF g) (r := α) (by rw [hy, b0]; funext i; simp)
  have D : ∀ {p q : Fin 3 → ℝ}, (∀ i, p i ∈ algField K) → (∀ i, q i ∈ algField K) → dt p q ∈ algField K := fun hp hq =>
    add_mem (add_mem (mul_mem (hp 0) (hq 0)) (mul_mem (hp 1) (hq 1))) (mul_mem (hp 2) (hq 2))
  rw [hy, con_comb] at C
  have m1 : con (rl kc) (rl kd) (rl g) ∈ algField K := sub_mem (mul_mem (D (kK _) (kF _)) (D (kK _) (kF _))) (mul_mem (D (kK _) (kK _)) (D (kF _) (kF _)))
  have m2 : pol (rl kc) (rl kd) (rl g) (rl (cr kx g)) ∈ algField K := sub_mem (add_mem (mul_mem (D (kK _) (kF _)) (D (kK _) (kF _)))
    (mul_mem (D (kK _) (kF _)) (D (kK _) (kF _)))) (mul_mem (mul_mem (ofNat_mem _ 2) (D (kK _) (kK _))) (D (kF _) (kF _)))
  have m3 : con (rl kc) (rl kd) (rl (cr kx g)) ∈ algField K :=
    sub_mem (mul_mem (D (kK _) (kF _)) (D (kK _) (kF _))) (mul_mem (D (kK _) (kK _)) (D (kF _) (kF _)))
  have S : α / β ∈ algField K := by
    refine algField_closed ⟨Polynomial.C ⟨_, m1⟩ * Polynomial.X ^ 2 + Polynomial.C ⟨_, m2⟩ * Polynomial.X + Polynomial.C ⟨_, m3⟩, fun h0 => ?_, ?_⟩
    · -- the conic would contain a whole plane
      have z0 := congrArg (fun p => ((p.coeff 0 : algField K) : ℝ)) h0
      have z1 := congrArg (fun p => ((p.coeff 1 : algField K) : ℝ)) h0
      have z2 := congrArg (fun p => ((p.coeff 2 : algField K) : ℝ)) h0
      simp [Polynomial.coeff_X, Polynomial.coeff_C] at z0 z1 z2
      have dx : Dif (rl kc) (rl kx) := fun r hr => co_apart (B := B) cx (rx * r / rc) (by rw [ex, hr, ec]; funext i; field_simp)
      have c0 : rl kc ≠ 0 := P.a0
      have n0 := cr_ne c0 dx
      obtain ⟨s, t, hw⟩ := in_plane (w := cr (rl kc) (rl kx)) kx0 g0 xg (by simp [dt, cr]; ring)
      have : con (rl kc) (rl kd) (cr (rl kc) (rl kx)) = 0 := by rw [hw, ← rl_cr, con_comb, z0, z1, z2]; ring
      rw [con, show dt (rl kc) (cr (rl kc) (rl kx)) = 0 by simp [dt, cr]; ring, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero,
        or_iff_left (dt_pos n0).ne'] at this
      refine h.dot_ne ?_
      rw [inner_co (B := B), ec, ed, show dt (fun i => rc * rl kc i) (fun i => rd * rl kd i) = rc * rd * dt (rl kc) (rl kd) by simp only [dt]; ring,
        this, mul_zero]
    · simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      show con (rl kc) (rl kd) (rl g) * (α / β) ^ 2 + pol (rl kc) (rl kd) (rl g) (rl (cr kx g)) * (α / β) + con (rl kc) (rl kd) (rl (cr kx g)) = 0
      field_simp; linear_combination C
  exact kray_of_co h.x0 (r := β) (k := fun i => α / β * rl g i + rl (cr kx g) i) (fun i => add_mem (mul_mem S (kF _ i)) (kF _ i))
    (by rw [hy]; funext i; field_simp)

/-- The base `x, y, z` with the wings `u i, v i` at its axes; the six fixed rays are `r 0, …, r 5`. -/
structure ThreeWings (K : Subfield ℝ) (B : OrthonormalBasis (Fin 3) ℝ E) (x y z u₁ v₁ u₂ v₂ u₃ v₃ : E) (r : Fin 6 → E) : Prop where
  xy : ⟪x, y⟫_ℝ = 0
  xz : ⟪x, z⟫_ℝ = 0
  yz : ⟪y, z⟫_ℝ = 0
  w₁ : Wing K B x u₁ v₁ (r 0) (r 1)
  w₂ : Wing K B y u₂ v₂ (r 2) (r 3)
  w₃ : Wing K B z u₃ v₃ (r 4) (r 5)

variable {u₁ v₁ u₂ v₂ u₃ v₃ : E} {r : Fin 6 → E}

/-- **Three wings, sharper**: it is enough that one fixed ray (here `r 0`) differs from the four fixed rays of the other wings; all nine rays are algebraic. -/
theorem three_wings_one (h : ThreeWings K B x y z u₁ v₁ u₂ v₂ u₃ v₃ r) (h0 : ∀ i, 2 ≤ i → Apart (r 0) (r i)) :
    AlgRay K B x ∧ AlgRay K B y ∧ AlgRay K B z ∧ (AlgRay K B u₁ ∧ AlgRay K B v₁) ∧ (AlgRay K B u₂ ∧ AlgRay K B v₂) ∧ (AlgRay K B u₃ ∧ AlgRay K B v₃) := by
  have hx := wing_algebraic h.xy h.xz h.yz h.w₁ h.w₂ h.w₃ (h0 2 (by decide)) (h0 3 (by decide)) (h0 4 (by decide)) (h0 5 (by decide))
  have ne : ∀ {q : E}, IsKRay K B.toBasis q → Apart q x := fun hq => apart_kray h.w₁.x0 hq h.w₁.xK
  have hy := h.w₂.next hx (ne h.w₂.ka) h.xy
  have hz := h.w₃.next hx (ne h.w₃.ka) h.xz
  exact ⟨hx, hy, hz, h.w₁.leaf hx, h.w₂.leaf hy, h.w₃.leaf hz⟩

/-- **Three wings**: when the six fixed rays are different, all nine rays are algebraic over `K`. -/
theorem three_wings (h : ThreeWings K B x y z u₁ v₁ u₂ v₂ u₃ v₃ r) (hr : ∀ i j, i ≠ j → Apart (r i) (r j)) :
    AlgRay K B x ∧ AlgRay K B y ∧ AlgRay K B z ∧ (AlgRay K B u₁ ∧ AlgRay K B v₁) ∧ (AlgRay K B u₂ ∧ AlgRay K B v₂) ∧ (AlgRay K B u₃ ∧ AlgRay K B v₃) :=
  three_wings_one h fun i hi => hr 0 i (by rintro rfl; exact absurd hi (by decide))

/-- **Over a field that contains all real numbers algebraic over it there are no such nine rays**: neither as a component of a smallest system nor anywhere
else. -/
theorem no_three_wings (hK : ∀ t : ℝ, IsAlgebraic K t → t ∈ K) (h : ThreeWings K B x y z u₁ v₁ u₂ v₂ u₃ v₃ r)
    (h0 : ∀ i, 2 ≤ i → Apart (r 0) (r i)) : False := by
  have hx := (three_wings_one h h0).1
  exact h.w₁.xK (kray_mono (fun t ht => hK t (mem_algField.1 ht)) hx)

/-- The same for a ray with two different wings. -/
theorem no_two_wings (hK : ∀ t : ℝ, IsAlgebraic K t → t ∈ K) (h : Wing K B x u v a b) (h' : Wing K B x u' v' a' b') (h1 : Apart u u')
    (h2 : Apart u v') : False :=
  h.xK (kray_mono (fun t ht => hK t (mem_algField.1 ht)) (two_wings h h' h1 h2).1)

end RaySign
