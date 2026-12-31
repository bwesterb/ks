import ExceptionalProducts.CK31
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-!
# Section 4, `k = 1`: at most two systems with one exceptional value and a given pattern; no motion
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

variable {V : Type} {x y : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

/-! ### `a^p (1-a)^q = 2^s` has at most two solutions -/

theorem three_zeros {p q s : ℝ} (pq : p ≠ 0 ∨ q ≠ 0) {a c d : ℝ} (a0 : 0 < a) (ac : a < c) (cd : c < d) (d1 : d < 1)
    (ha : p * Real.logb 2 a + q * Real.logb 2 (1 - a) = s) (hc : p * Real.logb 2 c + q * Real.logb 2 (1 - c) = s)
    (hd : p * Real.logb 2 d + q * Real.logb 2 (1 - d) = s) : False := by
  let F : ℝ → ℝ := fun t => p * Real.log t + q * Real.log (1 - t)
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have conv : ∀ t, p * Real.logb 2 t + q * Real.logb 2 (1 - t) = s → F t = s * Real.log 2 := by
    intro t h; rw [← h]; simp only [F, Real.logb]; field_simp
  have hF : ∀ t, 0 < t → t < 1 → HasDerivAt F (p * t⁻¹ + q * (-1 / (1 - t))) t := by
    intro t h0 h1
    exact ((Real.hasDerivAt_log h0.ne').const_mul p).add
      ((((hasDerivAt_id t).const_sub 1).log (by simp only [id]; linarith)).const_mul q)
  have rolle : ∀ u v, 0 < u → u < v → v < 1 → F u = F v → ∃ t, u < t ∧ t < v ∧ p = (p + q) * t := by
    intro u v u0 uv v1 e
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := exists_hasDerivAt_eq_zero (f := F) uv
      (fun t ht => (hF t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt) e
      (fun t ht => hF t (by linarith [ht.1]) (by linarith [ht.2]))
    refine ⟨t, h1, h2, ?_⟩
    have t0 : t ≠ 0 := by linarith
    have t1 : 1 - t ≠ 0 := by linarith
    field_simp at h3; linarith
  obtain ⟨t, t1, t2, e1⟩ := rolle a c a0 ac (by linarith) (by rw [conv a ha, conv c hc])
  obtain ⟨u, u1, u2, e2⟩ := rolle c d (by linarith) cd d1 (by rw [conv c hc, conv d hd])
  have : (p + q) * (u - t) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · rw [h, zero_mul] at e1; rcases pq with k | k
    · exact k e1
    · exact k (by linarith)
  · linarith

/-- **At most two values.** -/
theorem two_values {p q s : ℝ} (pq : p ≠ 0 ∨ q ≠ 0) (a : Fin 3 → ℝ) (h01 : ∀ t, 0 < a t ∧ a t < 1)
    (h : ∀ t, p * Real.logb 2 (a t) + q * Real.logb 2 (1 - a t) = s) : ∃ t u, t ≠ u ∧ a t = a u := by
  by_contra no
  push Not at no
  have n1 := no 0 1 (by decide); have n2 := no 0 2 (by decide); have n3 := no 1 2 (by decide)
  have key : ∀ i j k, a i < a j → a j < a k → False := fun i j k h1 h2 => three_zeros pq (h01 i).1 h1 h2 (h01 k).2 (h i) (h j) (h k)
  rcases lt_or_gt_of_ne n1 with h1 | h1 <;> rcases lt_or_gt_of_ne n2 with h2 | h2 <;> rcases lt_or_gt_of_ne n3 with h3 | h3
  · exact key _ _ _ h1 h3
  · exact key _ _ _ h2 h3
  · exact absurd (h1.trans h3) (not_lt.2 h2.le)
  · exact key _ _ _ h2 h1
  · exact key _ _ _ h1 h2
  · exact absurd (h2.trans h3) (not_lt.2 h1.le)
  · exact key _ _ _ h3 h2
  · exact key _ _ _ h3 h1

/-! ### The same pattern -/

theorem SamePattern.interior (h : SamePattern b x y) {v : V} (hv : Interior b (x v)) : Interior b (y v) :=
  fun i => (sign_ne (h.sign v i)).1 (hv i)

/-- The order of the three products is the same. -/
theorem SamePattern.pair (h : SamePattern b x y) {v w : V} (h0 : ⟪x v, x w⟫_ℝ = 0) (hv : Interior b (x v)) (hw : Interior b (x w))
    {i j k : Fin 3} (d : D i j k) (l : absProd b (x v) (x w) i ≤ absProd b (x v) (x w) j)
    (e : absProd b (x v) (x w) i + absProd b (x v) (x w) j = absProd b (x v) (x w) k) :
    absProd b (y v) (y w) i = split b (y v) (y w) * absProd b (y v) (y w) k ∧
      absProd b (y v) (y w) j = (1 - split b (y v) (y w)) * absProd b (y v) (y w) k ∧
      (split b (y v) (y w) = 1 / 2 ↔ ¬absProd b (x v) (x w) i < absProd b (x v) (x w) j) := by
  have pos : ∀ i, 0 < absProd b (x v) (x w) i := fun i => abs_pos.2 (mul_ne_zero (hv i) (hw i))
  have pos' : ∀ i, 0 < absProd b (y v) (y w) i := fun i => abs_pos.2 (mul_ne_zero (h.interior b hv i) (h.interior b hw i))
  have o' := (h.orth v w).1 h0
  have o1 : absProd b (y v) (y w) i ≤ absProd b (y v) (y w) j := by
    by_contra n; push Not at n; exact absurd ((h.order v w h0 j i).2 n) (not_lt.2 l)
  have o2 := (h.order v w h0 i k).1 (by have := pos j; linarith)
  have o3 := (h.order v w h0 j k).1 (by have := pos i; linarith)
  have e' : absProd b (y v) (y w) i + absProd b (y v) (y w) j = absProd b (y v) (y w) k := by
    have := pos' i; have := pos' j
    rcases sum3 d (fun i => co b (y v) i * co b (y w) i) (orth_D b d o') with q | q | q
    · exact q
    · have q : absProd b (y v) (y w) i + absProd b (y v) (y w) k = absProd b (y v) (y w) j := q; linarith
    · have q : absProd b (y v) (y w) j + absProd b (y v) (y w) k = absProd b (y v) (y w) i := q; linarith
  have s := split_eq b d o1 o3.le
  have pk := pos' k
  have s1 : absProd b (y v) (y w) i = split b (y v) (y w) * absProd b (y v) (y w) k := by rw [s]; field_simp
  have s2 : absProd b (y v) (y w) j = (1 - split b (y v) (y w)) * absProd b (y v) (y w) k := by linarith
  refine ⟨s1, s2, ?_⟩
  rw [h.order v w h0 i j]
  constructor
  · intro q; rw [s1, s2, q]; norm_num
  · intro q
    have q : absProd b (y v) (y w) i = absProd b (y v) (y w) j := le_antisymm o1 (not_lt.1 q)
    rw [s1, s2] at q
    have := mul_right_cancel₀ pk.ne' q; linarith

theorem SamePattern.refl : SamePattern b x x := ⟨fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl⟩
theorem SamePattern.symm (h : SamePattern b x y) : SamePattern b y x :=
  ⟨fun v i => (h.sign v i).symm, fun v w => (h.orth v w).symm, fun v w o i j => (h.order v w ((h.orth v w).2 o) i j).symm⟩
theorem SamePattern.trans {z : V → E} (h : SamePattern b x y) (h' : SamePattern b y z) : SamePattern b x z :=
  ⟨fun v i => (h.sign v i).trans (h'.sign v i), fun v w => (h.orth v w).trans (h'.orth v w),
    fun v w o i j => (h.order v w o i j).trans (h'.order v w ((h.orth v w).1 o) i j)⟩

/-- The split of a pair is 1/2 or the only exceptional value. -/
theorem split_or {a : ℝ} (ha : Exc b x = {a}) {v w : V} (h0 : ⟪x v, x w⟫_ℝ = 0) (hv : Interior b (x v)) (hw : Interior b (x w)) :
    split b (x v) (x w) = 1 / 2 ∨ split b (x v) (x w) = a := by
  by_cases h : split b (x v) (x w) = 1 / 2
  · exact .inl h
  · right
    have : split b (x v) (x w) ∈ Exc b x := ⟨h, v, w, hv, hw, h0, rfl⟩
    rw [ha] at this; exact this

/-- **The pattern and the exceptional value determine a stiff system.** -/
theorem same_value (S : Stiff x) (h : SamePattern b x y) {a : ℝ} (hx : Exc b x = {a}) (hy : Exc b y = {a}) : SameRays x y := by
  refine placement_unique b S (fun v i => (h.sign v i).symm) fun v w h0 i k pi pk => ?_
  by_cases ik : i = k
  · rw [ik]; ring
  obtain ⟨l, d⟩ := ex_D2 ik
  by_cases pl : co b (x v) l * co b (x w) l = 0
  · have pl' : co b (y v) l * co b (y w) l = 0 := by
      have z : ∀ v, co b (x v) l = 0 ↔ co b (y v) l = 0 := fun v => not_iff_not.1 (sign_ne (h.sign v l))
      rcases mul_eq_zero.1 pl with q | q
      · rw [(z v).1 q, zero_mul]
      · rw [(z w).1 q, mul_zero]
    rw [absProd_two b h0 d pl, absProd_two b ((h.orth v w).1 h0) d pl']; ring
  · obtain ⟨hv, hw⟩ := interior_of b d pi pk pl
    obtain ⟨i', j', k', d', l1, e⟩ := order3 (fun i => co b (x v) i * co b (x w) i) ((orth_iff b _ _).1 h0)
    obtain ⟨s1, s2, s3⟩ := (SamePattern.refl b).pair b h0 hv hw d' l1 e
    obtain ⟨t1, t2, t3⟩ := h.pair b h0 hv hw d' l1 e
    have ss : split b (x v) (x w) = split b (y v) (y w) := by
      rcases split_or b hx h0 hv hw with q | q
      · rw [q, t3.2 (s3.1 q)]
      · rcases split_or b hy ((h.orth v w).1 h0) (h.interior b hv) (h.interior b hw) with r | r
        · rw [r, s3.2 (t3.1 r)]
        · rw [q, r]
    rw [← ss] at t1 t2
    rcases d'.cov i with rfl | rfl | rfl <;> rcases d'.cov k with rfl | rfl | rfl <;>
      first | exact absurd rfl ik | (simp only [s1, s2, t1, t2]; ring)

/-- **At most two placements**: of three systems on at most 31 rays with the same pattern in the frame `b` and one exceptional value each,
two are equal. -/
theorem at_most_two [Fintype V] (h31 : Fintype.card V ≤ 31) (z : Fin 3 → V → E) (hk : IsKS (z 0)) (S : ∀ t, Stiff (z t))
    (hp : ∀ t, SamePattern b (z 0) (z t)) (h1 : ∀ t, (Exc b (z t)).ncard = 1) : ∃ t u, t ≠ u ∧ SameRays (z t) (z u) := by
  choose a ha using fun t => Set.ncard_eq_one.1 (h1 t)
  have r01 : ∀ t, 0 < a t ∧ a t < 1 := fun t => by
    have := exc_range b (x := z t) (a := a t) (by rw [ha t]; rfl); exact ⟨this.1, by linarith⟩
  let g : Option Bool → Fin 3 → ℝ := fun c => match c with
    | none => fun _ => -1
    | some false => fun t => Real.logb 2 (a t)
    | some true => fun t => Real.logb 2 (1 - a t)
  let L : V → Fin 3 → Fin 3 → ℝ := fun v i t => lg b (z t) v i
  have sol : LogSol b (z 0) L g := by
    constructor
    · intro v w h0 i j k d pk pi
      funext t
      have ne : ∀ v i, co b (z 0 v) i ≠ 0 ↔ co b (z t v) i ≠ 0 := fun v i => sign_ne ((hp t).sign v i)
      refine lg_two b (((hp t).orth v w).1 h0) d ?_ (mul_ne_zero ((ne v i).1 (left_ne_zero_of_mul pi)) ((ne w i).1 (right_ne_zero_of_mul pi)))
      by_contra n
      exact mul_ne_zero ((ne v k).2 (left_ne_zero_of_mul n)) ((ne w k).2 (right_ne_zero_of_mul n)) pk
    · intro v w h0 hv hw i j k d e
      have hv' := fun t => (hp t).interior b hv
      have hw' := fun t => (hp t).interior b hw
      rcases le_total (absProd b (z 0 v) (z 0 w) i) (absProd b (z 0 v) (z 0 w) j) with l | l
      · have P := fun t => (hp t).pair b h0 hv hw d l e
        by_cases q : absProd b (z 0 v) (z 0 w) i < absProd b (z 0 v) (z 0 w) j
        · refine ⟨some false, funext fun t => lg_three b (hv' t) (hw' t) (r01 t).1 ?_⟩
          rcases split_or b (ha t) (((hp t).orth v w).1 h0) (hv' t) (hw' t) with r | r
          · exact absurd q ((P t).2.2.1 r)
          · rw [← r]; exact (P t).1
        · refine ⟨none, funext fun t => ?_⟩
          have := lg_three b (hv' t) (hw' t) (i := i) (k := k) (r := 1 / 2) (by norm_num) (by rw [← (P t).2.2.2 q]; exact (P t).1)
          rw [lg_half] at this; exact this
      · have P := fun t => (hp t).pair b h0 hv hw (i := j) (j := i) (k := k) ⟨d.1.symm, d.2.2, d.2.1⟩ l (by rw [add_comm]; exact e)
        by_cases q : absProd b (z 0 v) (z 0 w) j < absProd b (z 0 v) (z 0 w) i
        · refine ⟨some true, funext fun t => lg_three b (hv' t) (hw' t) (by linarith [(r01 t).2]) ?_⟩
          rcases split_or b (ha t) (((hp t).orth v w).1 h0) (hv' t) (hw' t) with r | r
          · exact absurd q ((P t).2.2.1 r)
          · rw [← r]; exact (P t).2.1
        · refine ⟨none, funext fun t => ?_⟩
          have := lg_three b (hv' t) (hw' t) (i := i) (k := k) (r := 1 / 2) (by norm_num) (by
            rw [(P t).2.1, (P t).2.2.2 q]; norm_num)
          rw [lg_half] at this; exact this
  by_cases H : ∀ c : Option Bool → ℤ, ∑ i, (c i : ℚ) • g i = 0 → ∑ i, (c i : ℚ) * (-1 : ℚ) = 0
  · exfalso
    obtain ⟨f, hf⟩ := exists_functional g (fun _ => -1) H
    obtain ⟨y, y0, yo, ys, yp⟩ := sol.image b f hf hk.ne_zero
    exact no_uniform b hk h31 ⟨a 0, by rw [ha 0]; rfl⟩ y0 yo ys fun v i hi => ⟨_, yp v i hi⟩
  · push Not at H
    obtain ⟨c, h1, h2⟩ := H
    simp only [Fintype.sum_option, Fintype.sum_bool] at h1 h2
    have eq : ∀ t, (c (some false) : ℝ) * Real.logb 2 (a t) + (c (some true) : ℝ) * Real.logb 2 (1 - a t) = c none := by
      intro t
      have := congrFun h1 t
      simp only [Pi.add_apply, Pi.smul_apply, Rat.smul_def, Rat.cast_intCast, Pi.zero_apply, g] at this
      linarith
    obtain ⟨t, u, tu, e⟩ := two_values (p := c (some false)) (q := c (some true)) (s := c none) (by
      by_contra n
      push Not at n
      have e := eq 0
      rw [n.1, n.2] at e
      have n1 : c (some false) = 0 := by exact_mod_cast n.1
      have n2 : c (some true) = 0 := by exact_mod_cast n.2
      have n3 : c none = 0 := by
        have : (c none : ℝ) = 0 := by linarith
        exact_mod_cast this
      apply h2; rw [n1, n2, n3]; norm_num) a r01 eq
    exact ⟨t, u, tu, same_value b (S t) (((hp t).symm b).trans b (hp u)) (ha t) (by rw [ha u, e])⟩

/-! ### Finitely many systems with one exceptional value -/

/-- The lines of the rays of the systems of minimum cardinality with one exceptional value in the frame `b`. -/
def oneValue (V : Type) [Fintype V] (b : OrthonormalBasis (Fin 3) ℝ E) : Set (V → Submodule ℝ E) :=
  {l | ∃ x : V → E, IsSmallestKS x ∧ (Exc b x).ncard = 1 ∧ ∀ v, l v = Submodule.span ℝ {x v}}

/-- **Finiteness**, for all patterns together, if the minimum is at most 31. -/
theorem finite_oneValue [Fintype V] (h31 : Fintype.card V ≤ 31) : (oneValue V b).Finite := by
  classical
  choose! z hz using fun (l : V → Submodule ℝ E) (h : l ∈ oneValue V b) => h
  -- the pattern, an element of a finite type
  let pat : (V → Submodule ℝ E) → (V → Fin 3 → SignType) × (V → V → Prop) × (V → V → Fin 3 → Fin 3 → Prop) := fun l =>
    (fun v i => SignType.sign (co b (z l v) i), fun v w => ⟪z l v, z l w⟫_ℝ = 0,
      fun v w i j => absProd b (z l v) (z l w) i < absProd b (z l v) (z l w) j)
  refine Set.Finite.of_finite_fibers pat (Set.toFinite _) fun p _ => ?_
  by_contra inf
  obtain ⟨T, hT, h3⟩ := Set.Infinite.exists_subset_card_eq (s := oneValue V b ∩ pat ⁻¹' {p}) inf 3
  let e := (Finset.equivFinOfCardEq h3).symm
  have mem : ∀ t, (e t : V → Submodule ℝ E) ∈ oneValue V b ∧ pat (e t) = p := fun t => hT (e t).2
  have hz' := fun t => hz _ (mem t).1
  obtain ⟨t, u, tu, h⟩ := at_most_two b h31 (fun t => z (e t)) (hz' 0).1.ks (fun t => stiff_of_smallest (hz' t).1) (fun t => by
    have q : pat (e 0) = pat (e t) := by rw [(mem 0).2, (mem t).2]
    exact ⟨fun v i => congrFun (congrFun (congrArg Prod.fst q) v) i, fun v w => iff_of_eq (congrFun (congrFun (congrArg (fun q => q.2.1) q) v) w),
      fun v w _ i j => iff_of_eq (congrFun (congrFun (congrFun (congrFun (congrArg (fun q => q.2.2) q) v) w) i) j)⟩) fun t => (hz' t).2.1
  apply tu
  apply e.injective
  apply Subtype.ext
  funext v
  obtain ⟨r, r0, hr⟩ := h v
  rw [(hz' t).2.2, (hz' u).2.2, hr, Submodule.span_singleton_smul_eq (IsUnit.mk0 r r0)]

/-- **No continuous motion with one exceptional value**: a continuous family of systems of minimum cardinality `≤ 31`, over any connected
parameter space, each with exactly one exceptional value in the frame `b` (the values and the patterns may change), is constant. -/
theorem no_motion [Fintype V] (h31 : Fintype.card V ≤ 31) {T : Type} [TopologicalSpace T] [PreconnectedSpace T] (z : T → V → E)
    (hc : ∀ v, Continuous fun t => z t v) (hz : ∀ t, IsSmallestKS (z t)) (h1 : ∀ t, (Exc b (z t)).ncard = 1) (s t : T) :
    SameRays (z s) (z t) := by
  -- `Q p i j = pᵢ pⱼ / |p|²` depends on the line only
  let Q : E → Fin 3 → Fin 3 → ℝ := fun p i j => co b p i * co b p j / ‖p‖ ^ 2
  have cc : ∀ i, Continuous fun p => co b p i := fun i => continuous_const.inner continuous_id
  have Qr : ∀ p q, Submodule.span ℝ {p} = Submodule.span ℝ {q} → q ≠ 0 → Q p = Q q := by
    intro p q h q0
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_span_singleton_self p : p ∈ Submodule.span ℝ {q})
    have p0 : p ≠ 0 := by rintro rfl; rw [Submodule.span_zero_singleton] at h; exact q0 (Submodule.span_singleton_eq_bot.1 h.symm)
    have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at hr; exact p0 hr.symm
    funext i j
    simp only [Q]
    rw [← hr, co_smul, co_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have := norm_ne_zero_iff.2 q0
    field_simp
  have const : ∀ v i j, Q (z s v) i j = Q (z t v) i j := by
    intro v i j
    choose! w hw using fun (l : V → Submodule ℝ E) (h : l ∈ oneValue V b) => h
    have fin : ((fun l : V → Submodule ℝ E => Q (w l v) i j) '' oneValue V b).Finite := (finite_oneValue b h31).image _
    have maps : Set.MapsTo (fun t => Q (z t v) i j) Set.univ ((fun l : V → Submodule ℝ E => Q (w l v) i j) '' oneValue V b) := by
      intro t _
      have m : (fun v => Submodule.span ℝ {z t v}) ∈ oneValue V b := ⟨z t, hz t, h1 t, fun _ => rfl⟩
      exact ⟨_, m, congrFun (congrFun (Qr _ _ ((hw _ m).2.2 v).symm ((hz t).ks.ne_zero v)) i) j⟩
    have cQ : Continuous fun t => Q (z t v) i j :=
      (((cc i).comp (hc v)).mul ((cc j).comp (hc v))).div ((hc v).norm.pow 2) fun t => pow_ne_zero 2 (norm_ne_zero_iff.2 ((hz t).ks.ne_zero v))
    obtain ⟨c, -, hq⟩ := isPreconnected_univ.eqOn_const_of_mapsTo fin.isDiscrete cQ.continuousOn maps ⟨_, maps (Set.mem_univ s)⟩
    exact (hq (Set.mem_univ s)).trans (hq (Set.mem_univ t)).symm
  intro v
  have ns := norm_ne_zero_iff.2 ((hz s).ks.ne_zero v)
  have nt := norm_ne_zero_iff.2 ((hz t).ks.ne_zero v)
  obtain ⟨i, hi⟩ : ∃ i, co b (z s v) i ≠ 0 := by
    by_contra no; push Not at no; exact co_ne b ((hz s).ks.ne_zero v) (funext no)
  have hi' : co b (z t v) i ≠ 0 := by
    intro h
    have := const v i i
    simp only [Q] at this
    rw [h, zero_mul, zero_div] at this
    exact div_ne_zero (mul_ne_zero hi hi) (pow_ne_zero 2 ns) this
  refine ⟨co b (z t v) i / co b (z s v) i, div_ne_zero hi' hi, co_eq b ?_⟩
  ext j
  rw [co_smul]
  have e1 := const v i i; have e2 := const v i j
  simp only [Q] at e1 e2
  rw [div_eq_div_iff (pow_ne_zero 2 ns) (pow_ne_zero 2 nt)] at e1 e2
  field_simp
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hi hi') (pow_ne_zero 2 ns))
  linear_combination (-(co b (z s v) i * co b (z s v) i)) * e2 + co b (z s v) i * co b (z s v) j * e1

end ExceptionalProducts
