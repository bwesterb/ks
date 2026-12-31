import RaySign.Germs
import RaySign.Sign
import RaySign.Conic
import LinearRelations.KRay

/-! # The parity theorem for a placement over an extension of `K(t)` (072e, section 2)

`M` is any field extension of `K(t)` (`F` is the field of fractions of the polynomial ring `K[t]`); it need not lie in the real numbers.  A placement with
coordinates in `M` in which one ray is a polynomial vector in `t` of odd degree without a real projective zero does not exist when `[M : F]` is odd.

The bounds (1) of the text come from compactness of the space of all placements; here a limit is taken along the ultrafilter directly. -/

open Polynomial Filter Topology TriangleRules LinearRelations
open scoped InnerProductSpace

namespace RaySign

variable {V : Type} {b : Module.Basis (Fin 3) ℝ E}

/-- The bilinear form with the matrix `g`. -/
def qf {R : Type*} [CommRing R] (g : Fin 3 → Fin 3 → R) (p q : Fin 3 → R) : R := ∑ i, ∑ j, p i * q j * g i j

theorem qf_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (g : Fin 3 → Fin 3 → R) (p q : Fin 3 → R) :
    φ (qf g p q) = qf (fun i j => φ (g i j)) (φ ∘ p) (φ ∘ q) := by simp [qf]

/-- The vector with given coordinates. -/
noncomputable def vec (b : Module.Basis (Fin 3) ℝ E) (p : Fin 3 → ℝ) : E := ∑ i, p i • b i

theorem repr_vec (p : Fin 3 → ℝ) (i : Fin 3) : b.repr (vec b p) i = p i := by rw [vec, b.repr_sum_self]

theorem vec_repr (p : E) : vec b (fun i => b.repr p i) = p := b.sum_repr p

theorem inner_vec (p q : Fin 3 → ℝ) : ⟪vec b p, vec b q⟫_ℝ = qf (fun i j => ⟪b i, b j⟫_ℝ) p q := by
  rw [inner_repr (b := b)]; simp only [repr_vec, qf]

theorem vec_ne {p : Fin 3 → ℝ} (h : p ≠ 0) : vec b p ≠ 0 := fun h0 => h (funext fun i => by rw [← repr_vec (b := b) p i, h0]; simp)

theorem vec_continuous : Continuous (vec b) := by unfold vec; fun_prop

theorem det_vec (p q r : Fin 3 → ℝ) : b.det ![vec b p, vec b q, vec b r] = dt p (cr q r) := by
  simp only [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, repr_vec, dt, cr]; ring

/-- `H` in coordinates, over any field. -/
def hh {R : Type*} [CommRing R] [Div R] (g : Fin 3 → Fin 3 → R) (x y z w : Fin 3 → R) : R :=
  dt x (cr y z) * dt x (cr z w) * dt x (cr w y) / (qf g y y * qf g z z * qf g w w)

theorem signForm_vec (x y z w : Fin 3 → ℝ) : signForm b (vec b x) (vec b y) (vec b z) (vec b w) = hh (fun i j => ⟪b i, b j⟫_ℝ) x y z w := by
  simp only [signForm, det_vec, hh, ← real_inner_self_eq_norm_sq, inner_vec]

/-- Along an ultrafilter every sequence of nonzero vectors converges after scaling. -/
theorem exists_limit (φ : Ultrafilter ℕ) {p : ℕ → E} (hp : ∀ᶠ k in φ, p k ≠ 0) :
    ∃ μ : ℕ → ℝ, (∀ᶠ k in φ, μ k ≠ 0) ∧ ∃ Q, Q ≠ 0 ∧ Tendsto (fun k => μ k • p k) φ (𝓝 Q) := by
  have : ∀ᶠ k in φ, ‖p k‖⁻¹ • p k ∈ Metric.sphere (0 : E) 1 := by
    filter_upwards [hp] with k hk
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hk)]
  obtain ⟨Q, hQ, h⟩ := (isCompact_sphere (0 : E) 1).ultrafilter_le_nhds' (φ.map fun k => ‖p k‖⁻¹ • p k) this
  refine ⟨fun k => ‖p k‖⁻¹, ?_, Q, fun h0 => ?_, h⟩
  · filter_upwards [hp] with k hk using inv_ne_zero (norm_ne_zero_iff.2 hk)
  · rw [h0] at hQ; simp at hQ

/-- **`H` stays away from 0 and from infinity along placements** (the bound (1) of the text). -/
theorem limit_signForm {x : V → E} (nc : NoCollision x) {v p q r : V} (vp : (orthGraph x).Adj v p) (vq : (orthGraph x).Adj v q)
    (vr : (orthGraph x).Adj v r) (pq : p ≠ q) (qr : q ≠ r) (rp : r ≠ p) (φ : Ultrafilter ℕ) {Y : ℕ → V → E} (ne : ∀ w, ∀ᶠ k in φ, Y k w ≠ 0)
    (orth : ∀ w w', (orthGraph x).Adj w w' → ∀ᶠ k in φ, ⟪Y k w, Y k w'⟫_ℝ = 0) {l : ℕ → ℝ} (l0 : ∀ᶠ k in φ, l k ≠ 0) {Q : E} (Q0 : Q ≠ 0)
    (hQ : Tendsto (fun k => (l k)⁻¹ • Y k v) φ (𝓝 Q)) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun k => signForm b (Y k v) (Y k p) (Y k q) (Y k r) / l k ^ 3) φ (𝓝 c) := by
  classical
  have ex : ∀ w, ∃ μ : ℕ → ℝ, (∀ᶠ k in φ, μ k ≠ 0) ∧ ∃ Q', Q' ≠ 0 ∧ (w = v → μ = fun k => (l k)⁻¹) ∧ Tendsto (fun k => μ k • Y k w) φ (𝓝 Q') := fun w => by
    by_cases h : w = v
    · subst h
      exact ⟨fun k => (l k)⁻¹, l0.mono fun k => inv_ne_zero, Q, Q0, fun _ => rfl, hQ⟩
    · obtain ⟨μ, h1, Q', h2, h3⟩ := exists_limit φ (ne w)
      exact ⟨μ, h1, Q', h2, fun h' => absurd h' h, h3⟩
  choose μ m0 Z Z0 mv hZ using ex
  have hz : RealEmbeddings.Assignment x Z := ⟨Z0, fun w w' hne o => by
    have t := (hZ w).inner (𝕜 := ℝ) (hZ w')
    refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
    filter_upwards [orth w w' ⟨hne, o⟩] with k hk
    rw [real_inner_smul_left, real_inner_smul_right, hk, mul_zero, mul_zero]⟩
  have T := threeNeighbours_of hz (nc Z hz) vp vq vr pq qr rp
  refine ⟨signForm b (Z v) (Z p) (Z q) (Z r), signForm_ne T, ?_⟩
  have fan : ∀ᶠ k in φ, (μ v k • Y k v, μ p k • Y k p, μ q k • Y k q, μ r k • Y k r) ∈ (Set.univ : Set (E × E × E × E)) := by simp
  -- the form is continuous at the limit
  have D := det_continuous (b := b)
  have cont : ContinuousAt (fun q : E × E × E × E => signForm b q.1 q.2.1 q.2.2.1 q.2.2.2) (Z v, Z p, Z q, Z r) := by
    unfold signForm
    have h1 := D.comp (show Continuous fun q : E × E × E × E => (q.1, q.2.1, q.2.2.1) by fun_prop)
    have h2 := D.comp (show Continuous fun q : E × E × E × E => (q.1, q.2.2.1, q.2.2.2) by fun_prop)
    have h3 := D.comp (show Continuous fun q : E × E × E × E => (q.1, q.2.2.2, q.2.1) by fun_prop)
    refine ContinuousAt.div ((h1.mul h2).mul h3).continuousAt (by fun_prop) ?_
    have := norm_ne_zero_iff.2 (Z0 p); have := norm_ne_zero_iff.2 (Z0 q); have := norm_ne_zero_iff.2 (Z0 r)
    positivity
  have t := cont.tendsto.comp ((hZ v).prodMk_nhds ((hZ p).prodMk_nhds ((hZ q).prodMk_nhds (hZ r))))
  refine t.congr' ?_
  filter_upwards [m0 p, m0 q, m0 r] with k h1 h2 h3
  simp only [Function.comp]
  rw [signForm_smul _ h1 h2 h3, mv v rfl]
  simp only []
  rw [inv_pow, div_eq_inv_mul]

variable {K : Type*} [Field K] [Algebra K ℝ]

/-- The polynomial vector `X` at the real parameter `s`. -/
noncomputable def polyAt (X : Fin 3 → K[X]) (s : ℝ) : Fin 3 → ℝ := fun i => aeval s (X i)

theorem polyAt_continuous (X : Fin 3 → K[X]) : Continuous (polyAt X) :=
  continuous_pi fun i => by simp only [polyAt]; exact (X i).continuous_aeval

/-- `X(s) / s^d` tends to the leading vector. -/
theorem polyAt_infinity {X : Fin 3 → K[X]} {d : ℕ} (hd : ∀ i, (X i).natDegree ≤ d) {φ : Ultrafilter ℕ} {s : ℕ → ℝ} (h0 : ∀ᶠ k in φ, s k ≠ 0)
    (hs : Tendsto (fun k => (s k)⁻¹) φ (𝓝 0)) :
    Tendsto (fun k => (s k ^ d)⁻¹ • vec b (polyAt X (s k))) φ (𝓝 (vec b fun i => algebraMap K ℝ ((X i).coeff d))) := by
  have e : ∀ p : Fin 3 → ℝ, ∀ r : ℝ, r • vec b p = vec b (r • p) := fun p r => by simp [vec, Finset.smul_sum, smul_smul]
  simp only [e]
  refine (vec_continuous (b := b)).continuousAt.tendsto.comp (tendsto_pi_nhds.2 fun i => ?_)
  have c : Continuous fun t : ℝ => ∑ j ∈ Finset.range (d + 1), algebraMap K ℝ ((X i).coeff j) * t ^ (d - j) := by fun_prop
  have v0 : ∑ j ∈ Finset.range (d + 1), algebraMap K ℝ ((X i).coeff j) * (0 : ℝ) ^ (d - j) = algebraMap K ℝ ((X i).coeff d) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => ?_]
    · simp
    · have := Finset.mem_range.1 hj
      rw [zero_pow (by omega), mul_zero]
  have t := c.continuousAt.tendsto.comp hs
  rw [v0] at t
  refine t.congr' ?_
  filter_upwards [h0] with k hk
  simp only [Function.comp, Pi.smul_apply, polyAt, smul_eq_mul]
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (hd i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [Algebra.smul_def, inv_pow]
  have : s k ^ d = s k ^ (d - j) * s k ^ j := by rw [← pow_add]; congr 1; omega
  rw [this]; field_simp

section Core

variable {F M : Type*} [Field F] [Algebra K[X] F] [IsFractionRing K[X] F] [Field M] [Algebra F M] [FiniteDimensional F M]

/-- The inclusion of `K[t]` in `M`. -/
noncomputable def inc (K F M : Type*) [Field K] [Field F] [Algebra K[X] F] [Field M] [Algebra F M] : K[X] →+* M :=
  (algebraMap F M).comp (algebraMap K[X] F)

/-- **The parity theorem, abstract form.** -/
theorem no_odd {x : V → E} (nc : NoCollision x) {v p q r : V} (vp : (orthGraph x).Adj v p) (vq : (orthGraph x).Adj v q)
    (vr : (orthGraph x).Adj v r) (pq : p ≠ q) (qr : q ≠ r) (rp : r ≠ p) {G : Fin 3 → Fin 3 → K} (hG : ∀ i j, algebraMap K ℝ (G i j) = ⟪b i, b j⟫_ℝ)
    {y : V → Fin 3 → M} (y0 : ∀ w, y w ≠ 0)
    (orth : ∀ w w', (orthGraph x).Adj w w' → qf (fun i j => inc K F M (C (G i j))) (y w) (y w') = 0)
    {X : Fin 3 → K[X]} {d : ℕ} (hd : Odd d) (hX : ∀ i, y v i = inc K F M (X i)) (deg : ∀ i, (X i).natDegree ≤ d)
    (nz : ∀ s : ℝ, polyAt X s ≠ 0) (lead : ∃ i, (X i).coeff d ≠ 0) (hn : Odd (Module.finrank F M)) : False := by
  set g : Fin 3 → Fin 3 → M := fun i j => inc K F M (C (G i j)) with hg
  set h : M := hh g (y v) (y p) (y q) (y r) with hh'
  haveI := Module.finite_of_finrank_pos hn.pos
  have int : IsIntegral F h := Algebra.IsIntegral.isIntegral h
  obtain ⟨P, prim, Pdeg, c, c0, hP⟩ := exists_primitive (K := K) (minpoly.ne_zero int)
  have Podd : Odd P.natDegree := by
    rw [Pdeg, ← IntermediateField.adjoin.finrank int]
    have := Module.finrank_mul_finrank F (IntermediateField.adjoin F {h}) M
    rw [← this] at hn; exact (Nat.odd_mul.1 hn).1
  have Rdeg : (realP P).natDegree = P.natDegree := by
    rw [realP]; exact natDegree_map_eq_of_injective (map_injective _ (algebraMap K ℝ).injective) _
  -- the limit of the roots along a sequence of parameters
  have key : ∀ (φ : Ultrafilter ℕ) (s z l : ℕ → ℝ), (∀ p : K[X], p ≠ 0 → ∀ᶠ k in φ, aeval (s k) p ≠ 0) →
      (∀ k, (at' (realP P) (s k)).eval (z k) = 0) → (∀ᶠ k in φ, l k ≠ 0) → ∀ Q : E, Q ≠ 0 →
      Tendsto (fun k => (l k)⁻¹ • vec b (polyAt X (s k))) φ (𝓝 Q) → ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun k => z k / l k ^ 3) φ (𝓝 c) := by
    intro φ s z l hs hz l0 Q Q0 hQ
    obtain ⟨σ, σp, σh⟩ := realise φ hn h c0 hP hs hz
    have σi : ∀ p, σ (inc K F M p) = cl φ fun k => aeval (s k) p := σp
    choose Y hY using fun (w : V) (i : Fin 3) => cl_surj φ (σ (y w i))
    have hYv : ∀ᶠ k in φ, (fun i => Y v i k) = polyAt X (s k) := by
      have : ∀ i, ∀ᶠ k in φ, Y v i k = polyAt X (s k) i := fun i => by
        rw [← cl_eq (φ := φ), hY, hX, σi]; rfl
      filter_upwards [this 0, this 1, this 2] with k h0 h1 h2
      funext i; fin_cases i <;> assumption
    have e : ∀ w, σ ∘ y w = cl φ ∘ Y w := fun w => funext fun i => (hY w i).symm
    let g' : Fin 3 → Fin 3 → ℕ → ℝ := fun i j _ => ⟪b i, b j⟫_ℝ
    have eg : (fun i j => σ (g i j)) = fun i j => cl φ (g' i j) := by
      funext i j; simp only [hg, σi, g']; congr 1; funext k; rw [aeval_C, hG]
    have qv : ∀ (w w' : V) (k : ℕ), qf g' (Y w) (Y w') k = ⟪vec b fun i => Y w i k, vec b fun i => Y w' i k⟫_ℝ := fun w w' k => by
      rw [inner_vec]; simp [qf, g', Finset.sum_apply]
    have n1 : ∀ w, ∀ᶠ k in φ, (vec b fun i => Y w i k) ≠ 0 := fun w => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (y0 w)
      have : ∀ᶠ k in φ, Y w i k ≠ 0 := by
        rw [Ultrafilter.eventually_not]
        intro h0
        have : cl φ (Y w i) = cl φ 0 := cl_eq φ |>.2 h0
        rw [hY, map_zero] at this
        exact hi ((map_eq_zero σ).1 this)
      filter_upwards [this] with k hk
      exact vec_ne fun h0 => hk (congrFun h0 i)
    have n2 : ∀ w w', (orthGraph x).Adj w w' → ∀ᶠ k in φ, ⟪vec b fun i => Y w i k, vec b fun i => Y w' i k⟫_ℝ = 0 := fun w w' a => by
      have := congrArg σ (orth w w' a)
      rw [qf_map, e, e, eg, ← qf_map (cl φ) g' (Y w) (Y w'), map_zero, ← map_zero (cl φ), cl_eq] at this
      filter_upwards [this] with k hk
      rw [← qv, hk]; rfl
    obtain ⟨c, hc, t⟩ := limit_signForm (b := b) nc vp vq vr pq qr rp φ (Y := fun k w => vec b fun i => Y w i k) n1 n2 l0 Q0
      (hQ.congr' (by filter_upwards [hYv] with k hk; rw [hk]))
    refine ⟨c, hc, t.congr' ?_⟩
    have : cl φ z = cl φ (hh g' (Y v) (Y p) (Y q) (Y r)) := by
      rw [← σh, hh']
      simp only [hh, map_div₀, map_mul, dt_map, cr_map, qf_map, e, eg]
      have d1 : ∀ f f' : ℕ → ℝ, cl φ (f / f') = cl φ f / cl φ f' := fun f f' => rfl
      rw [d1]
      simp only [map_mul, dt_map, cr_map, qf_map]
    rw [cl_eq] at this
    filter_upwards [this] with k hk
    rw [hk, signForm_vec]
    congr 1
  -- the two hypotheses of `no_rational_family`
  set φ := hyperfilter ℕ
  have le : (φ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have small : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) φ (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left le
  have large : Tendsto (fun k : ℕ => (k : ℝ) + 1) φ atTop := (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).mono_left le
  have fin : ∀ {p : K[X]}, p ≠ 0 → {t : ℝ | aeval t p = 0}.Finite := fun {p} hp => by
    have h0 : p.map (algebraMap K ℝ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K ℝ).injective).2 hp
    refine (p.map (algebraMap K ℝ)).roots.toFinset.finite_toSet.subset fun t ht => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0, IsRoot.def, eval_map]
    exact ht
  -- values that are neither small nor large cannot be only small or large
  have clash : ∀ {u : ℕ → ℝ} {c : ℝ}, c ≠ 0 → Tendsto u φ (𝓝 c) → (∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ |u k| → ¬|u k| ≤ (k : ℝ) + 1) → False := by
    intro u c hc t hu
    have t' := t.abs
    have c0 := abs_pos.2 hc
    obtain ⟨k, ⟨h1, h2⟩, h3, h4⟩ := ((t'.eventually (lt_mem_nhds (half_lt_self c0))).and (t'.eventually (gt_mem_nhds (lt_add_one |c|)))).and
      ((small.eventually (gt_mem_nhds (half_pos c0))).and (large.eventually (eventually_ge_atTop (|c| + 1)))) |>.exists
    exact hu k (by linarith) (by linarith)
  refine no_rational_family (P := realP P) (m := 3 * d) (by rw [Rdeg]; exact Podd) (by exact (by decide : Odd 3).mul hd) (fun s => at_primitive prim s) (fun s₀ => ?_) ?_
  · by_contra hc
    push Not at hc
    have ch : ∀ k : ℕ, ∃ s z : ℝ, s ≠ s₀ ∧ |s - s₀| < 1 / ((k : ℝ) + 1) ∧ (at' (realP P) s).eval z = 0 ∧ (1 / ((k : ℝ) + 1) ≤ |z| → ¬|z| ≤ (k : ℝ) + 1) := fun k => by
      obtain ⟨s, h1, h2, z, h3, h4⟩ := hc (1 / ((k : ℝ) + 1)) (by positivity) (1 / ((k : ℝ) + 1)) (by positivity) ((k : ℝ) + 1)
      exact ⟨s, z, h1, h2, h3, fun h => not_le.2 (h4 h)⟩
    choose s z h1 h2 h3 h4 using ch
    have ts : Tendsto s φ (𝓝 s₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (h2 k).le) small
    have gen : ∀ p : K[X], p ≠ 0 → ∀ᶠ k in φ, aeval (s k) p ≠ 0 := fun p hp => by
      have := ((fin hp).subset (Set.diff_subset (t := {s₀}))).isClosed.isOpen_compl.mem_nhds (x := s₀) (by simp)
      filter_upwards [ts this] with k hk h0
      exact hk ⟨h0, h1 k⟩
    obtain ⟨c, hc, t⟩ := key φ s z (fun _ => 1) gen h3 (Eventually.of_forall fun _ => one_ne_zero) (vec b (polyAt X s₀)) (vec_ne (nz s₀)) (by
      simp only [inv_one, one_smul]
      exact ((vec_continuous (b := b)).comp (polyAt_continuous X)).continuousAt.tendsto.comp ts)
    simp only [one_pow, div_one] at t
    exact clash hc t h4
  · by_contra hc
    push Not at hc
    have ch : ∀ k : ℕ, ∃ s z : ℝ, (k : ℝ) + 1 < |s| ∧ (at' (realP P) s).eval z = 0 ∧ (1 / ((k : ℝ) + 1) * |s| ^ (3 * d) ≤ |z| → ¬|z| ≤ ((k : ℝ) + 1) * |s| ^ (3 * d)) :=
      fun k => by
        obtain ⟨s, h2, z, h3, h4⟩ := hc ((k : ℝ) + 1) (by positivity) (1 / ((k : ℝ) + 1)) (by positivity) ((k : ℝ) + 1)
        exact ⟨s, z, h2, h3, fun h => not_le.2 (h4 h)⟩
    choose s z h2 h3 h4 using ch
    have pos : ∀ k, 0 < |s k| := fun k => (by positivity : (0 : ℝ) < k + 1).trans (h2 k)
    have s0 : ∀ k, s k ≠ 0 := fun k => abs_pos.1 (pos k)
    have ts : Tendsto (fun k => (s k)⁻¹) φ (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) small
      rw [norm_inv, Real.norm_eq_abs, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (h2 k).le
    have lv : (fun i => algebraMap K ℝ ((X i).coeff d)) ≠ 0 := fun h0 => by
      obtain ⟨i, hi⟩ := lead
      exact hi ((map_eq_zero _).1 (congrFun h0 i))
    have gen : ∀ p : K[X], p ≠ 0 → ∀ᶠ k in φ, aeval (s k) p ≠ 0 := fun p hp => by
      obtain ⟨B, hB⟩ := (fin hp).isBounded.exists_norm_le
      filter_upwards [large.eventually (eventually_ge_atTop B)] with k hk h0
      have := hB (s k) h0
      rw [Real.norm_eq_abs] at this
      linarith [h2 k]
    obtain ⟨c, hc, t⟩ := key φ s z (fun k => s k ^ d) gen h3 (Eventually.of_forall fun k => pow_ne_zero _ (s0 k)) _ (vec_ne (b := b) lv)
      (polyAt_infinity deg (Eventually.of_forall s0) ts)
    refine clash hc t fun k => ?_
    have : |z k / (s k ^ d) ^ 3| = |z k| / |s k| ^ (3 * d) := by rw [abs_div, ← pow_mul, abs_pow, mul_comm d 3]
    rw [this, le_div_iff₀ (pow_pos (pos k) _), div_le_iff₀ (pow_pos (pos k) _)]
    exact h4 k

end Core

end RaySign
