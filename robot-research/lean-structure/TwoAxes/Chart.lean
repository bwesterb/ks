import TwoAxes.Statement

/-! # Planar coordinates in which the interior rays are rational over `K` (049g, section 1) -/

open scoped InnerProductSpace
open TriangleRules CosineField RealEmbeddings LocalAngles BowTies OneSide

namespace TwoAxes

variable {V : Type} {x : V → E} {v a b : V}

theorem Base.symm (h : Base x v a b) : Base x v b a := ⟨h.vb, h.va, orth_symm h.ab⟩

theorem Base.axes (h : Base x v a b) (h0 : ∀ w, x w ≠ 0) : IsAxes ![x v, x a, x b] :=
  have va : ⟪x v, x a⟫_ℝ = 0 := h.va
  have vb : ⟪x v, x b⟫_ℝ = 0 := h.vb
  have ab : ⟪x a, x b⟫_ℝ = 0 := h.ab
  ⟨fun i => by fin_cases i <;> exact h0 _, fun i j hij => by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | assumption
      | (rwa [real_inner_comm])⟩

theorem inside_active {w : V} (hv : Orth x v a) (hw : w ∈ inside x v a b) : w ∈ active x v :=
  ⟨fun e => hw.2.1 (by rw [e]; exact orth_symm hv), hw.1⟩

/-- Coordinates `h` along `v`, `(c, d)` in the plane, inner product `h h' + c c' + D d d'`; the interior rays have, after
scaling by `m`, planar coordinates in `K`. -/
structure Chart (x : V → E) (v a b : V) (h c d m : V → ℝ) (D : ℝ) : Prop where
  pos : 0 < D
  mem : D ∈ innerField x v a b
  inn : ∀ p q, ⟪x p, x q⟫_ℝ = h p * h q + c p * c q + D * (d p * d q)
  hv : h v ≠ 0
  cv : c v = 0
  dv : d v = 0
  ca : c a ≠ 0
  m0 : ∀ w, m w ≠ 0
  mc : ∀ w ∈ inside x v a b, m w * c w ∈ innerField x v a b
  md : ∀ w ∈ inside x v a b, m w * d w ∈ innerField x v a b

/-- The squared cosine of two projections. -/
theorem cosSq_proj {h c d : V → ℝ} {D : ℝ} (inn : ∀ p q, ⟪x p, x q⟫_ℝ = h p * h q + c p * c q + D * (d p * d q))
    (hv : h v ≠ 0) (cv : c v = 0) (dv : d v = 0) (p q : V) : cosSq (proj (x v) (x p)) (proj (x v) (x q)) =
      (c p * c q + D * (d p * d q)) ^ 2 / ((c p ^ 2 + D * d p ^ 2) * (c q ^ 2 + D * d q ^ 2)) := by
  have J : ∀ p q, ⟪proj (x v) (x p), proj (x v) (x q)⟫_ℝ = c p * c q + D * (d p * d q) := fun p q => by
    simp only [proj, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, inn, cv, dv]
    field_simp; ring
  rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, J, J, J]
  congr 1; ring

theorem exists_chart (hx : IsKS x) (hb : Base x v a b) : ∃ h c d m D, Chart x v a b h c d m D := by
  have h0 := hx.ne_zero
  have he := hb.axes h0
  set e := ![x v, x a, x b] with hedef
  obtain ⟨u, hu⟩ := exists_interior hx he
  set A : V → ℝ := fun w => coord e (x w) 1 with hA
  set B : V → ℝ := fun w => coord e (x w) 2 with hB
  have A0 : A u ≠ 0 := hu 1
  have B0 : B u ≠ 0 := hu 2
  have inn0 : ∀ p q, ⟪x p, x q⟫_ℝ = coord e (x p) 0 * coord e (x q) 0 + A p * A q + B p * B q := fun p q => by
    rw [he.inner, Fin.sum_univ_three]
  have ax := fun i j => coord_axis he i j
  have hvn : coord e (x v) 0 ≠ 0 := by
    rw [show coord e (x v) 0 = ‖x v‖ from (ax 0 0).trans (ite_eq_left rfl)]; exact norm_ne_zero_iff.2 (h0 v)
  have Av : A v = 0 := (ax 0 1).trans (ite_eq_right (by decide))
  have Bv : B v = 0 := (ax 0 2).trans (ite_eq_right (by decide))
  have Aa : A a ≠ 0 := by
    rw [show A a = ‖x a‖ from (ax 1 1).trans (ite_eq_left rfl)]; exact norm_ne_zero_iff.2 (h0 a)
  have Ba : B a = 0 := (ax 1 2).trans (ite_eq_right (by decide))
  have iu : u ∈ inside x v a b := by
    have t : ∀ i, ⟪x u, e i⟫_ℝ ≠ 0 := fun i g => hu i (by rw [coord, g, zero_div])
    exact ⟨fun g => t 0 (orth_symm g), fun g => t 1 (orth_symm g), fun g => t 2 (orth_symm g)⟩
  set N := √(A u ^ 2 + B u ^ 2) with hN
  have N2 : N ^ 2 = A u ^ 2 + B u ^ 2 := Real.sq_sqrt (by positivity)
  have N0 : N ≠ 0 := by
    have : 0 < A u ^ 2 + B u ^ 2 := by positivity
    exact (Real.sqrt_pos.2 this).ne'
  let c : V → ℝ := fun w => (A w * A u + B w * B u) / N
  let g : V → ℝ := fun w => (B w * A u - A w * B u) / N
  set K := innerField x v a b with hK
  -- everything but the choice of the unit on the second axis
  have fin : ∀ τ : ℝ, τ ≠ 0 → τ ^ 2 ∈ K → (∀ w ∈ inside x v a b, c w ≠ 0 → g w / τ / c w ∈ K) →
      ∃ h c d m D, Chart x v a b h c d m D := fun τ t0 t2 ht => by
    refine ⟨fun w => coord e (x w) 0, c, fun w => g w / τ, fun w => if c w ≠ 0 then 1 / c w else if g w ≠ 0 then τ / g w else 1,
      τ ^ 2, ?_⟩
    refine ⟨by positivity, t2, fun p q => ?_, hvn, by simp [c, Av, Bv], by simp [g, Av, Bv], ?_, fun w => ?_, fun w hw => ?_,
      fun w hw => ?_⟩
    · rw [inn0]
      have e1 : c p * c q + g p * g q = A p * A q + B p * B q := by
        simp only [c, g]; field_simp; rw [N2]; ring
      have e2 : τ ^ 2 * (g p / τ * (g q / τ)) = g p * g q := by field_simp
      rw [e2]; linarith
    · simp only [c, Ba, zero_mul, add_zero]; exact div_ne_zero (mul_ne_zero Aa A0) N0
    · split_ifs with h1 h2
      · exact one_div_ne_zero h1
      · exact div_ne_zero t0 h2
      · exact one_ne_zero
    · split_ifs with h1 h2
      · rw [one_div_mul_cancel h1]; exact one_mem _
      · rw [not_not.1 h1, mul_zero]; exact zero_mem _
      · rw [not_not.1 h1, mul_zero]; exact zero_mem _
    · split_ifs with h1 h2
      · rw [one_div_mul_eq_div]; exact ht w hw h1
      · rw [show τ / g w * (g w / τ) = 1 by field_simp]; exact one_mem _
      · rw [not_not.1 h2, zero_div, mul_zero]; exact zero_mem _
  have cosK : ∀ p ∈ inside x v a b, ∀ q ∈ inside x v a b,
      (c p * c q + g p * g q) ^ 2 / ((c p ^ 2 + g p ^ 2) * (c q ^ 2 + g q ^ 2)) ∈ K := fun p hp q hq => by
    have := cosSq_proj (x := x) (v := v) (h := fun w => coord e (x w) 0) (c := c) (d := g) (D := 1) (fun p q => by
      rw [inn0]
      have e1 : c p * c q + g p * g q = A p * A q + B p * B q := by
        simp only [c, g]; field_simp; rw [N2]; ring
      linarith) hvn (by simp [c, Av, Bv]) (by simp [g, Av, Bv]) p q
    simp only [one_mul] at this
    rw [← this]; exact Subfield.subset_closure ⟨p, hp, q, hq, rfl⟩
  have gu : g u = 0 := by simp only [g]; ring
  have cu : c u ≠ 0 := by
    simp only [c]; rw [← sq, ← sq, ← N2]; exact div_ne_zero (pow_ne_zero 2 N0) N0
  have sqK : ∀ w ∈ inside x v a b, c w ≠ 0 → (g w / c w) ^ 2 ∈ K := fun w hw cw => by
    have m := cosK u iu w hw
    have p : c w ^ 2 + g w ^ 2 ≠ 0 := by positivity
    have e1 : (c u * c w + g u * g w) ^ 2 / ((c u ^ 2 + g u ^ 2) * (c w ^ 2 + g w ^ 2)) = c w ^ 2 / (c w ^ 2 + g w ^ 2) := by
      rw [gu]; field_simp; ring
    rw [e1] at m
    have e2 : (g w / c w) ^ 2 = (1 - c w ^ 2 / (c w ^ 2 + g w ^ 2)) / (c w ^ 2 / (c w ^ 2 + g w ^ 2)) := by
      field_simp; ring
    rw [e2]; exact div_mem (sub_mem (one_mem _) m) m
  by_cases hr : ∃ r ∈ inside x v a b, c r ≠ 0 ∧ g r ≠ 0
  · obtain ⟨r, ir, cr, gr⟩ := hr
    have t0 : g r / c r ≠ 0 := div_ne_zero gr cr
    have t2 := sqK r ir cr
    refine fin (g r / c r) t0 t2 fun w hw cw => ?_
    have m := cosK r ir w hw
    have s2 := sqK w hw cw
    set t := g r / c r
    set s := g w / c w
    have p1 : 1 + t ^ 2 ≠ 0 := by positivity
    have p2 : 1 + s ^ 2 ≠ 0 := by positivity
    have e1 : (c r * c w + g r * g w) ^ 2 / ((c r ^ 2 + g r ^ 2) * (c w ^ 2 + g w ^ 2)) =
        (1 + s * t) ^ 2 / ((1 + t ^ 2) * (1 + s ^ 2)) := by
      have h1 : g r = t * c r := by simp only [t]; field_simp
      have h2 : g w = s * c w := by simp only [s]; field_simp
      rw [h1, h2, show (c r * c w + t * c r * (s * c w)) ^ 2 = (c r ^ 2 * c w ^ 2) * (1 + s * t) ^ 2 by ring,
        show (c r ^ 2 + (t * c r) ^ 2) * (c w ^ 2 + (s * c w) ^ 2) = (c r ^ 2 * c w ^ 2) * ((1 + t ^ 2) * (1 + s ^ 2)) by ring,
        mul_div_mul_left _ _ (by positivity)]
    rw [e1] at m
    have q : (1 + t ^ 2) * (1 + s ^ 2) ∈ K := mul_mem (add_mem (one_mem _) t2) (add_mem (one_mem _) s2)
    have e2 : g w / t / c w = ((1 + s * t) ^ 2 / ((1 + t ^ 2) * (1 + s ^ 2)) * ((1 + t ^ 2) * (1 + s ^ 2)) - 1 - s ^ 2 * t ^ 2) /
        (2 * t ^ 2) := by
      rw [div_mul_cancel₀ _ (mul_ne_zero p1 p2), show g w / t / c w = s / t by simp only [s]; field_simp]
      field_simp; ring
    rw [e2]
    exact div_mem (sub_mem (sub_mem (mul_mem m q) (one_mem _)) (mul_mem s2 t2)) (mul_mem (ofNat_mem _ 2) t2)
  · push Not at hr
    refine fin 1 one_ne_zero (by rw [one_pow]; exact one_mem _) fun w hw cw => ?_
    rw [hr w hw cw, zero_div, zero_div]; exact zero_mem _

namespace Chart
variable {h c d m : V → ℝ} {D : ℝ}

section
variable (C : Chart x v a b h c d m D)
include C

theorem orth_v (w : V) : Orth x v w ↔ h w = 0 := by
  unfold Orth; rw [C.inn, C.cv, C.dv]; simp [C.hv]

theorem active_iff (w : V) : w ∈ active x v ↔ h w ≠ 0 ∧ w ≠ v := by
  rw [active, Set.mem_ofPred_eq, C.orth_v]; tauto

/-- No other ray is on the line of `v`: the planar part is not 0. -/
theorem flat_pos (hr : IsRays x) {w : V} (hw : w ≠ v) : 0 < c w ^ 2 + D * d w ^ 2 := by
  have D0 := C.pos
  rcases (add_nonneg (sq_nonneg (c w)) (mul_nonneg D0.le (sq_nonneg (d w)))).lt_or_eq with g | g
  · exact g
  exfalso
  have c0 : c w = 0 := by nlinarith [sq_nonneg (c w), mul_nonneg D0.le (sq_nonneg (d w))]
  have d0 : D * d w ^ 2 = 0 := by nlinarith [sq_nonneg (c w), mul_nonneg D0.le (sq_nonneg (d w))]
  have d0 : d w = 0 := by simpa [D0.ne'] using d0
  have hv := C.hv
  apply hr.not_parallel v w hw.symm (h w / h v)
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, C.inn, C.inn, C.inn, C.inn, C.cv, C.dv, c0, d0]
  field_simp; ring

/-- `T₀`: the direction of `a` is `(1, T₀)`. -/
theorem slope (hr : IsRays x) (hb : Base x v a b) : d b ≠ 0 ∧ c b = -(D * (d a / c a)) * d b := by
  have ha := (C.orth_v a).1 hb.va
  have hb' := (C.orth_v b).1 hb.vb
  have o : ⟪x a, x b⟫_ℝ = 0 := hb.ab
  have ca := C.ca
  rw [C.inn, ha, hb'] at o
  have e : c b = -(D * (d a / c a)) * d b := by field_simp; linear_combination o
  refine ⟨fun g => ?_, e⟩
  have bv : b ≠ v := fun e' => orth_irr hr v (by have := hb.vb; rwa [e'] at this)
  have := C.flat_pos hr bv
  rw [e, g] at this; norm_num at this

theorem orth_b (hr : IsRays x) (hb : Base x v a b) (w : V) : Orth x b w ↔ d w = d a / c a * c w := by
  obtain ⟨db, e⟩ := C.slope hr hb
  have D0 := C.pos.ne'
  unfold Orth
  rw [C.inn, (C.orth_v b).1 hb.vb, e]
  rw [show 0 * h w + -(D * (d a / c a)) * d b * c w + D * (d b * d w) = D * d b * (d w - d a / c a * c w) by ring,
    mul_eq_zero, or_iff_right (mul_ne_zero D0 db), sub_eq_zero]

theorem orth_a (hb : Base x v a b) (w : V) : Orth x a w ↔ c w = -(D * (d a / c a)) * d w := by
  have ca := C.ca
  unfold Orth
  rw [C.inn, (C.orth_v a).1 hb.va]
  constructor
  · intro o; field_simp; linear_combination o
  · intro o; rw [o]; field_simp; ring

/-- Planar representatives at the parameter `(S, T)`: `(S, T)` for the rays along `a`, `(-DT, S)` for those along `b`, fixed
for all others.  At `(1, T₀)` they are the true ones. -/
noncomputable def _root_.TwoAxes.turned (x : V → E) (a b : V) (c d m : V → ℝ) (D S T : ℝ) (w : V) : ℝ × ℝ :=
  open Classical in if Orth x b w then (S, T) else if Orth x a w then (-(D * T), S) else (m w * c w, m w * d w)

/-- The scale at `(1, T₀)`. -/
noncomputable def _root_.TwoAxes.scale (x : V → E) (a b : V) (c d m : V → ℝ) (w : V) : ℝ :=
  open Classical in if Orth x b w then 1 / c w else if Orth x a w then 1 / d w else m w

theorem scale_ne (hr : IsRays x) (hb : Base x v a b) {w : V} (hw : w ≠ v) : scale x a b c d m w ≠ 0 := by
  have f := C.flat_pos hr hw
  unfold scale
  split_ifs with h1 h2
  · refine one_div_ne_zero fun g => ?_
    rw [C.orth_b hr hb, g, mul_zero] at h1
    rw [g, h1] at f; norm_num at f
  · refine one_div_ne_zero fun g => ?_
    rw [C.orth_a hb, g, mul_zero] at h2
    rw [g, h2] at f; norm_num at f
  · exact C.m0 w

theorem turned_start (hr : IsRays x) (hb : Base x v a b) {w : V} (hw : w ≠ v) : turned x a b c d m D 1 (d a / c a) w =
    (scale x a b c d m w * c w, scale x a b c d m w * d w) := by
  have f := C.scale_ne hr hb hw
  unfold scale at f ⊢
  unfold turned
  split_ifs at f ⊢ with h1 h2
  · have : c w ≠ 0 := fun g => f (by rw [g, div_zero])
    rw [(C.orth_b hr hb w).1 h1]; ext <;> simp only <;> field_simp
  · have : d w ≠ 0 := fun g => f (by rw [g, div_zero])
    rw [(C.orth_a hb w).1 h2]; ext <;> simp only <;> field_simp
  · rfl

end
end Chart

/-- The inner product of two turned planar vectors. -/
noncomputable def dotT (x : V → E) (a b : V) (c d m : V → ℝ) (D S T : ℝ) (p q : V) : ℝ :=
  (turned x a b c d m D S T p).1 * (turned x a b c d m D S T q).1 +
    D * ((turned x a b c d m D S T p).2 * (turned x a b c d m D S T q).2)

theorem dotT_comm (x : V → E) (a b : V) (c d m : V → ℝ) (D S T : ℝ) (p q : V) :
    dotT x a b c d m D S T p q = dotT x a b c d m D S T q p := by unfold dotT; ring

namespace Chart
variable {h c d m : V → ℝ} {D : ℝ} (C : Chart x v a b h c d m D)
include C

theorem dot_start (hr : IsRays x) (hb : Base x v a b) {p q : V} (hp : p ≠ v) (hq : q ≠ v) :
    dotT x a b c d m D 1 (d a / c a) p q = scale x a b c d m p * scale x a b c d m q * (c p * c q + D * (d p * d q)) := by
  unfold dotT; rw [C.turned_start hr hb hp, C.turned_start hr hb hq]; ring

/-- **Planar right angles stay**, at every position of the two axes. -/
theorem dot_stays (hr : IsRays x) (hb : Base x v a b) {p q : V} (hp : p ≠ v) (hq : q ≠ v)
    (o : c p * c q + D * (d p * d q) = 0) (S T : ℝ) : dotT x a b c d m D S T p q = 0 := by
  have D0 := C.pos
  have fp := C.flat_pos hr hp
  have fq := C.flat_pos hr hq
  set t := d a / c a with ht
  have pt : 0 < 1 + D * t ^ 2 := by positivity
  have B := fun w => C.orth_b hr hb w
  have A := fun w => C.orth_a hb w
  -- two vectors: first along `a`, the second perpendicular to it
  have k1 : ∀ p q, 0 < c p ^ 2 + D * d p ^ 2 → c p * c q + D * (d p * d q) = 0 → Orth x b p → Orth x a q := fun p q f o h1 => by
    rw [B] at h1; rw [A]
    have cp : c p ≠ 0 := fun g => by rw [h1, g] at f; norm_num at f
    rw [h1] at o
    have : c p * (c q + D * t * d q) = 0 := by linear_combination o
    linarith [(mul_eq_zero.1 this).resolve_left cp]
  have k2 : ∀ p q, 0 < c p ^ 2 + D * d p ^ 2 → c p * c q + D * (d p * d q) = 0 → Orth x a p → Orth x b q := fun p q f o h1 => by
    rw [A] at h1; rw [B]
    have dp : d p ≠ 0 := fun g => by rw [h1, g] at f; norm_num at f
    rw [h1] at o
    have : D * d p * (d q - t * c q) = 0 := by linear_combination o
    linarith [(mul_eq_zero.1 this).resolve_left (mul_ne_zero D0.ne' dp)]
  have both : ∀ w, 0 < c w ^ 2 + D * d w ^ 2 → Orth x b w → ¬Orth x a w := fun w f h1 h2 => by
    rw [B] at h1; rw [A] at h2
    have : c w * (1 + D * t ^ 2) = 0 := by rw [h1] at h2; linear_combination h2
    have g := (mul_eq_zero.1 this).resolve_right pt.ne'
    rw [h1, g] at f; norm_num at f
  have o' : c q * c p + D * (d q * d p) = 0 := by linear_combination o
  unfold dotT turned
  by_cases p1 : Orth x b p
  · have q2 := k1 p q fp o p1
    have q1 : ¬Orth x b q := fun g => both q fq g q2
    simp only [p1, q1, q2, ite_true, ite_false]; ring
  by_cases p2 : Orth x a p
  · have q1 := k2 p q fp o p2
    simp only [p1, p2, q1, ite_true, ite_false]; ring
  have q1 : ¬Orth x b q := fun g => p2 (k1 q p fq o' g)
  have q2 : ¬Orth x a q := fun g => p1 (k2 q p fq o' g)
  simp only [p1, p2, q1, q2, ite_false]
  linear_combination m p * m q * o

theorem turned_ne (hr : IsRays x) {w : V} (hw : w ≠ v) {S T : ℝ} (hST : S ≠ 0 ∨ T ≠ 0) :
    0 < (turned x a b c d m D S T w).1 ^ 2 + D * (turned x a b c d m D S T w).2 ^ 2 := by
  have D0 := C.pos
  have f := C.flat_pos hr hw
  have m0 := C.m0 w
  unfold turned
  split_ifs with h1 h2
  · show 0 < S ^ 2 + D * T ^ 2
    rcases hST with g | g <;> positivity
  · show 0 < (-(D * T)) ^ 2 + D * S ^ 2
    rw [neg_sq]
    rcases hST with g | g <;> positivity
  · show 0 < (m w * c w) ^ 2 + D * (m w * d w) ^ 2
    rw [show (m w * c w) ^ 2 + D * (m w * d w) ^ 2 = m w ^ 2 * (c w ^ 2 + D * d w ^ 2) by ring]
    positivity

end Chart

end TwoAxes
