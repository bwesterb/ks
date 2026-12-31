import TwoAxes.Formula

/-! # Turning the two axes until two rays collide (049g, section 3) -/

open scoped InnerProductSpace
open TriangleRules CosineField RealEmbeddings LocalAngles BowTies OneSide OneCut

namespace TwoAxes

variable {V : Type} {x : V → E} {v a b : V} {h c d m : V → ℝ} {D : ℝ}

theorem inner3 (p q : E) : ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem ext3 {p q : E} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i; fin_cases i <;> assumption

/-- The common factor of the planar vector of `w` when `(S, T)` is replaced by `(1, T/S)`. -/
noncomputable def fac (x : V → E) (a b : V) (S : ℝ) (w : V) : ℝ :=
  open Classical in if Orth x b w ∨ Orth x a w then S else 1

theorem fac_ne {S : ℝ} (hS : S ≠ 0) (w : V) : fac x a b S w ≠ 0 := by unfold fac; split_ifs <;> [exact hS; exact one_ne_zero]

theorem turned_scale {S : ℝ} (hS : S ≠ 0) (T : ℝ) (w : V) : turned x a b c d m D S T w =
    (fac x a b S w * (turned x a b c d m D 1 (T / S) w).1, fac x a b S w * (turned x a b c d m D 1 (T / S) w).2) := by
  unfold turned fac
  by_cases h1 : Orth x b w
  · simp only [h1, true_or, ite_true]; ext <;> simp only <;> field_simp
  by_cases h2 : Orth x a w
  · simp only [h1, h2, or_true, ite_true, ite_false]; ext <;> simp only <;> field_simp
  · simp only [h1, h2, or_false, ite_false]; ext <;> simp only <;> ring

theorem dotT_scale {S : ℝ} (hS : S ≠ 0) (T : ℝ) (p q : V) : dotT x a b c d m D S T p q =
    fac x a b S p * fac x a b S q * dotT x a b c d m D 1 (T / S) p q := by
  unfold dotT; rw [turned_scale hS T p, turned_scale hS T q]; ring

theorem turned_continuous {S T : ℝ → ℝ} (hS : Continuous S) (hT : Continuous T) (w : V) :
    Continuous (fun t => (turned x a b c d m D (S t) (T t) w).1) ∧ Continuous (fun t => (turned x a b c d m D (S t) (T t) w).2) := by
  unfold turned
  split_ifs
  · exact ⟨hS, hT⟩
  · exact ⟨by fun_prop, hS⟩
  · exact ⟨continuous_const, continuous_const⟩

theorem dotT_continuous {S T : ℝ → ℝ} (hS : Continuous S) (hT : Continuous T) (p q : V) :
    Continuous (fun t => dotT x a b c d m D (S t) (T t) p q) := by
  have hp := turned_continuous (x := x) (a := a) (b := b) (c := c) (d := d) (m := m) (D := D) hS hT p
  have hq := turned_continuous (x := x) (a := a) (b := b) (c := c) (d := d) (m := m) (D := D) hS hT q
  unfold dotT
  exact (hp.1.mul hq.1).add (continuous_const.mul (hp.2.mul hq.2))

/-- On a line of positions the planar product of a ray of `C` and an interior ray is an affine function, and it is 0 at some
position. -/
theorem crossing_zero (C : Chart x v a b h c d m D) (hr : IsRays x) {p q : V} (hp : Orth x a p ∨ Orth x b p)
    (hq : q ∈ inside x v a b) (qv : q ≠ v) : ∃ S₁ T₁ : ℝ, (S₁ ≠ 0 ∨ T₁ ≠ 0) ∧ ∀ T₀ t : ℝ,
      dotT x a b c d m D (1 + t * (S₁ - 1)) (T₀ + t * (T₁ - T₀)) p q = (1 - t) * dotT x a b c d m D 1 T₀ p q := by
  have D0 := C.pos
  have m0 := C.m0 q
  have f := C.flat_pos hr qv
  have ne : ¬(c q = 0 ∧ d q = 0) := fun g => by rw [g.1, g.2] at f; norm_num at f
  unfold dotT
  simp only [turned_inside hq]
  unfold turned
  by_cases h1 : Orth x b p
  · simp only [h1, ite_true]
    refine ⟨D * (m q * d q), -(m q * c q), ?_, fun T₀ t => by ring⟩
    by_contra g
    push Not at g
    exact ne ⟨by simpa [m0] using g.2, by simpa [m0, D0.ne'] using g.1⟩
  · have h2 := hp.resolve_right h1
    simp only [h1, h2, ite_true, ite_false]
    refine ⟨m q * c q, m q * d q, ?_, fun T₀ t => by ring⟩
    by_contra g
    push Not at g
    exact ne ⟨by simpa [m0] using g.1, by simpa [m0] using g.2⟩

/-- Two planar vectors with determinant 0, the second not 0. -/
theorem planar_par {p1 p2 u1 u2 : ℝ} (u0 : 0 < u1 ^ 2 + u2 ^ 2) (hd : p1 * u2 = p2 * u1) : ∃ r : ℝ, p1 = r * u1 ∧ p2 = r * u2 := by
  refine ⟨(p1 * u1 + p2 * u2) / (u1 ^ 2 + u2 ^ 2), ?_, ?_⟩
  · field_simp; linear_combination u2 * hd
  · field_simp; linear_combination -u1 * hd

/-- Perpendicular to `(S, T)`: a multiple of `(-DT, S)`. -/
theorem perp_first {S T D q1 q2 : ℝ} (pos : 0 < S ^ 2 + D * T ^ 2) (z : S * q1 + D * (T * q2) = 0) :
    ∃ r : ℝ, q1 = r * -(D * T) ∧ q2 = r * S := by
  refine ⟨(S * q2 - T * q1) / (S ^ 2 + D * T ^ 2), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff pos.ne']; linear_combination S * z
  · rw [div_mul_eq_mul_div, eq_div_iff pos.ne']; linear_combination T * z

/-- Perpendicular to `(-DT, S)`: a multiple of `(S, T)`. -/
theorem perp_second {S T D q1 q2 : ℝ} (D0 : D ≠ 0) (pos : 0 < S ^ 2 + D * T ^ 2) (z : -(D * T) * q1 + D * (S * q2) = 0) :
    ∃ r : ℝ, q1 = r * S ∧ q2 = r * T := by
  have z : S * q2 = T * q1 := mul_left_cancel₀ D0 (by linear_combination z)
  refine ⟨(S * q1 + D * T * q2) / (S ^ 2 + D * T ^ 2), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff pos.ne']; linear_combination -D * T * z
  · rw [div_mul_eq_mul_div, eq_div_iff pos.ne']; linear_combination S * z

/-- **The rays with the turned planar parts and new heights keep all right angles**, and have length 1. -/
theorem exists_turned (C : Chart x v a b h c d m D) (hr : IsRays x) (hb : Base x v a b) {S T : ℝ} (hS : S ≠ 0) {η : V → ℝ}
    (hη : ∀ p ∈ active x v, ∀ q ∈ active x v, Orth x p q → η p * η q = -dotT x a b c d m D 1 (T / S) p q) :
    ∃ y : V → E, (∀ w, ‖y w‖ = 1) ∧ (∀ p q, p ≠ q → ⟪x p, x q⟫_ℝ = 0 → ⟪y p, y q⟫_ℝ = 0) ∧ y v 1 = 0 ∧ y v 2 = 0 ∧
      ∀ w, w ≠ v → y w 1 * (√D * (turned x a b c d m D S T w).2) = y w 2 * (turned x a b c d m D S T w).1 := by
  classical
  have D0 := C.pos
  have s2 : √D * √D = D := Real.mul_self_sqrt D0.le
  let z : V → E := fun w => Fields.toE (if w = v then ![1, 0, 0] else
    ![if w ∈ active x v then fac x a b S w * η w else 0, (turned x a b c d m D S T w).1, √D * (turned x a b c d m D S T w).2])
  have zv : z v = Fields.toE ![1, 0, 0] := by simp only [z, ite_true]
  have zw : ∀ w, w ≠ v → z w = Fields.toE ![if w ∈ active x v then fac x a b S w * η w else 0, (turned x a b c d m D S T w).1,
      √D * (turned x a b c d m D S T w).2] := fun w hw => by simp only [z, hw, ite_false]
  have comp : ∀ (r s t : ℝ), (Fields.toE ![r, s, t]) 0 = r ∧ (Fields.toE ![r, s, t]) 1 = s ∧ (Fields.toE ![r, s, t]) 2 = t :=
    fun r s t => ⟨rfl, rfl, rfl⟩
  have z0 : ∀ w, z w ≠ 0 := fun w e => by
    by_cases hw : w = v
    · subst hw; rw [zv] at e
      have := congrArg (fun p : E => p 0) e
      simp [(comp _ _ _).1] at this
    · have e' := inner_self_eq_zero (𝕜 := ℝ).2 e
      rw [zw w hw, inner3, (comp _ _ _).1, (comp _ _ _).2.1, (comp _ _ _).2.2] at e'
      have f := C.turned_ne hr hw (S := S) (T := T) (Or.inl hS)
      nlinarith [mul_self_nonneg (if w ∈ active x v then fac x a b S w * η w else 0)]
  have orth : ∀ p q, p ≠ q → ⟪x p, x q⟫_ℝ = 0 → ⟪z p, z q⟫_ℝ = 0 := by
    -- one of the two rays is `v`
    have ov : ∀ q, q ≠ v → Orth x v q → ⟪z v, z q⟫_ℝ = 0 := fun q hq o => by
      have : q ∉ active x v := fun g => g.2 o
      rw [zv, zw q hq, inner3]
      simp only [(comp _ _ _).1, (comp _ _ _).2.1, (comp _ _ _).2.2, this, ite_false]; ring
    intro p q hpq o
    by_cases hp : p = v
    · subst hp; exact ov q hpq.symm o
    by_cases hq : q = v
    · subst hq; rw [real_inner_comm]; exact ov p hp (orth_symm o)
    rw [zw p hp, zw q hq, inner3]
    simp only [(comp _ _ _).1, (comp _ _ _).2.1, (comp _ _ _).2.2]
    have e1 : (turned x a b c d m D S T p).1 * (turned x a b c d m D S T q).1 + √D * (turned x a b c d m D S T p).2 *
        (√D * (turned x a b c d m D S T q).2) = dotT x a b c d m D S T p q := by
      unfold dotT; linear_combination (turned x a b c d m D S T p).2 * (turned x a b c d m D S T q).2 * s2
    rw [add_assoc, e1]
    by_cases ap : p ∈ active x v <;> by_cases aq : q ∈ active x v
    · simp only [ap, aq, ite_true]; rw [dotT_scale hS]; linear_combination fac x a b S p * fac x a b S q * hη p ap q aq o
    all_goals
      have hh : h p * h q = 0 := by
        rw [mul_eq_zero]
        first
          | exact Or.inr (by by_contra g; exact aq ((C.active_iff q).2 ⟨g, hq⟩))
          | exact Or.inl (by by_contra g; exact ap ((C.active_iff p).2 ⟨g, hp⟩))
      rw [C.inn, hh, zero_add] at o
      simp only [ap, aq, ite_true, ite_false]
      rw [C.dot_stays hr hb hp hq o S T]; ring
  have as : Assignment x z := ⟨z0, orth⟩
  obtain ⟨u1, u2, -⟩ := as.unit
  refine ⟨fun w => ‖z w‖⁻¹ • z w, u2, u1.orth, ?_, ?_, fun w hw => ?_⟩
  · show ‖z v‖⁻¹ * z v 1 = 0
    rw [zv, (comp _ _ _).2.1, mul_zero]
  · show ‖z v‖⁻¹ * z v 2 = 0
    rw [zv, (comp _ _ _).2.2, mul_zero]
  · show ‖z w‖⁻¹ * z w 1 * _ = ‖z w‖⁻¹ * z w 2 * _
    rw [zw w hw, (comp _ _ _).2.1, (comp _ _ _).2.2]; ring

/-- **The motion ends in a collision.**  If heights exist at every position at which no planar product of two active rays at a right
angle is 0, some assignment that keeps all right angles puts two rays on one line. -/
theorem collision [Finite V] (C : Chart x v a b h c d m D) (hr : IsRays x) (hb : Base x v a b)
    (hC : ∃ p ∈ boundary x v a b, ∃ q ∈ inside x v a b, Orth x p q)
    (sol : ∀ T : ℝ, (∀ p ∈ active x v, ∀ q ∈ active x v, Orth x p q → dotT x a b c d m D 1 T p q ≠ 0) →
      (∀ p ∈ active x v, ∀ q ∈ active x v, ∀ r ∈ active x v, Orth x p q → Orth x p r → Orth x q r →
        dotT x a b c d m D 1 T p q * dotT x a b c d m D 1 T p r * dotT x a b c d m D 1 T q r < 0) →
      ∃ η : V → ℝ, ∀ p ∈ active x v, ∀ q ∈ active x v, Orth x p q → η p * η q = -dotT x a b c d m D 1 T p q) :
    ¬NoCollision x := by
  intro nc
  have := Fintype.ofFinite V
  have D0 := C.pos
  have s2 : √D * √D = D := Real.mul_self_sqrt D0.le
  set T₀ := d a / c a with hT₀
  obtain ⟨p₀, hp₀, q₀, hq₀, o₀⟩ := hC
  have aq₀ := inside_active hb.va hq₀
  obtain ⟨S₁, T₁, z1, lin⟩ := crossing_zero C hr (mem_boundary.1 hp₀).2 hq₀ aq₀.1
  let S : ℝ → ℝ := fun t => 1 + t * (S₁ - 1)
  let T : ℝ → ℝ := fun t => T₀ + t * (T₁ - T₀)
  have cS : Continuous S := by fun_prop
  have cT : Continuous T := by fun_prop
  let f : ℝ → V → V → ℝ := fun t p q => dotT x a b c d m D (S t) (T t) p q
  have cf : ∀ p q, Continuous fun t => f t p q := fun p q => dotT_continuous cS cT p q
  -- the start
  have start : ∀ p ∈ active x v, ∀ q ∈ active x v, Orth x p q → scale x a b c d m p * h p * (scale x a b c d m q * h q) = -f 0 p q :=
    fun p hp q hq o => by
      have : f 0 p q = dotT x a b c d m D 1 (d a / c a) p q := by simp only [f, S, T, zero_mul, add_zero, hT₀]
      rw [this]; exact C.heights_mul hr hb hp.1 hq.1 o
  have f0 : ∀ p ∈ active x v, ∀ q ∈ active x v, Orth x p q → f 0 p q ≠ 0 := fun p hp q hq o g => by
    have := start p hp q hq o
    rw [g, neg_zero] at this
    exact mul_ne_zero (C.height_ne hr hb hp) (C.height_ne hr hb hq) this
  have ST : ∀ t, S t ≠ 0 ∨ T t ≠ 0 := fun t => by
    by_contra g
    push Not at g
    have e := lin T₀ t
    have z : dotT x a b c d m D (S t) (T t) p₀ q₀ = 0 := by
      rw [g.1, g.2]; unfold dotT; rw [turned_inside hq₀]; unfold turned
      split_ifs with i1 i2
      · simp
      · simp
      · exact absurd (mem_boundary.1 hp₀).2 (by tauto)
    have n := f0 p₀ hp₀.1 q₀ aq₀ o₀
    have e0 : f 0 p₀ q₀ = dotT x a b c d m D 1 T₀ p₀ q₀ := by simp only [f, S, T, zero_mul, add_zero]
    rw [show dotT x a b c d m D (1 + t * (S₁ - 1)) (T₀ + t * (T₁ - T₀)) p₀ q₀ = 0 from z] at e
    have t1 : t = 1 := by
      have := (mul_eq_zero.1 e.symm).resolve_right (by rw [← e0]; exact n); linarith
    subst t1
    have g1 : 1 + 1 * (S₁ - 1) = 0 := g.1
    have g2 : T₀ + 1 * (T₁ - T₀) = 0 := g.2
    exact z1.elim (fun k => k (by linarith)) (fun k => k (by linarith))
  -- the first zero
  let Z : Set ℝ := Set.Icc 0 1 ∩ ⋃ p : V, ⋃ q : V, {t | (p ∈ active x v ∧ q ∈ active x v ∧ Orth x p q) ∧ f t p q = 0}
  have clZ : IsClosed (⋃ p : V, ⋃ q : V, {t | (p ∈ active x v ∧ q ∈ active x v ∧ Orth x p q) ∧ f t p q = 0}) := by
    refine isClosed_iUnion_of_finite fun p => isClosed_iUnion_of_finite fun q => ?_
    by_cases k : p ∈ active x v ∧ q ∈ active x v ∧ Orth x p q
    · simp only [k, true_and]; exact isClosed_eq (cf p q) continuous_const
    · simp only [k, false_and]; simp
  have neZ : Z.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, Set.mem_iUnion.2 ⟨p₀, Set.mem_iUnion.2 ⟨q₀, ⟨hp₀.1, aq₀, o₀⟩, by
    have := lin T₀ 1; rw [sub_self, zero_mul] at this; exact this⟩⟩⟩
  obtain ⟨t₁, ht₁, least⟩ := (isCompact_Icc.inter_right clZ).exists_isLeast neZ
  obtain ⟨⟨t0, t1⟩, hz⟩ := ht₁
  obtain ⟨p, hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨q, ⟨hp, hq, o⟩, hz⟩ := Set.mem_iUnion.1 hz
  have before : ∀ t, 0 ≤ t → t < t₁ → ∀ p ∈ active x v, ∀ q ∈ active x v, Orth x p q → f t p q ≠ 0 := fun t h0 h1 p hp q hq o g =>
    absurd (least ⟨⟨h0, h1.le.trans t1⟩, Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨q, ⟨hp, hq, o⟩, g⟩⟩⟩) (not_le.2 h1)
  have tpos : 0 < t₁ := lt_of_le_of_ne t0 fun e => f0 p hp q hq o (by have hz : f t₁ p q = 0 := hz; rwa [← e] at hz)
  -- the placements before the first zero
  let 𝒦 : Set (ℝ × (V → E)) := {y | (∀ w, ‖y.2 w‖ = 1) ∧ (∀ p q, p ≠ q → ⟪x p, x q⟫_ℝ = 0 → ⟪y.2 p, y.2 q⟫_ℝ = 0) ∧ y.2 v 1 = 0 ∧
    y.2 v 2 = 0 ∧ ∀ w, w ≠ v → y.2 w 1 * (√D * (turned x a b c d m D (S y.1) (T y.1) w).2) =
      y.2 w 2 * (turned x a b c d m D (S y.1) (T y.1) w).1}
  have co : ∀ (w : V) (i : Fin 3), Continuous fun y : ℝ × (V → E) => y.2 w i := fun w i => by fun_prop
  have cl : IsClosed 𝒦 := by
    have e : 𝒦 = (⋂ w, {y : ℝ × (V → E) | ‖y.2 w‖ = 1}) ∩ ((⋂ p, ⋂ q, ⋂ (_ : p ≠ q), ⋂ (_ : ⟪x p, x q⟫_ℝ = 0),
        {y : ℝ × (V → E) | ⟪y.2 p, y.2 q⟫_ℝ = 0}) ∩ ({y | y.2 v 1 = 0} ∩ ({y | y.2 v 2 = 0} ∩ ⋂ w, ⋂ (_ : w ≠ v),
        {y | y.2 w 1 * (√D * (turned x a b c d m D (S y.1) (T y.1) w).2) = y.2 w 2 * (turned x a b c d m D (S y.1) (T y.1) w).1}))) := by
      ext y; simp [𝒦]
    have cw : ∀ w : V, Continuous fun y : ℝ × (V → E) => y.2 w := fun w => (continuous_apply w).comp continuous_snd
    rw [e]
    refine (isClosed_iInter fun w => isClosed_eq (cw w).norm continuous_const).inter
      ((isClosed_iInter fun p => isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq ((cw p).inner (cw q)) continuous_const).inter ((isClosed_eq (co v 1) continuous_const).inter
        ((isClosed_eq (co v 2) continuous_const).inter (isClosed_iInter fun w => isClosed_iInter fun _ => ?_))))
    have k := turned_continuous (x := x) (a := a) (b := b) (c := c) (d := d) (m := m) (D := D) cS cT w
    exact isClosed_eq ((co w 1).mul (continuous_const.mul (k.2.comp continuous_fst))) ((co w 2).mul (k.1.comp continuous_fst))
  have cpt : IsCompact (𝒦 ∩ (Set.Icc 0 1 ×ˢ Set.univ.pi fun _ : V => Metric.sphere (0 : E) 1)) :=
    (isCompact_Icc.prod (isCompact_univ_pi fun _ : V => isCompact_sphere (0 : E) 1)).inter_left cl
  have inK : ∀ t, 0 ≤ t → t < t₁ → S t ≠ 0 → t ∈ Prod.fst '' (𝒦 ∩ (Set.Icc 0 1 ×ˢ Set.univ.pi fun _ : V => Metric.sphere (0 : E) 1)) := by
    intro t h0 h1 hS
    have nz : ∀ p ∈ active x v, ∀ q ∈ active x v, Orth x p q → dotT x a b c d m D 1 (T t / S t) p q ≠ 0 := fun p hp q hq o g =>
      before t h0 h1 p hp q hq o (by simp only [f]; rw [dotT_scale hS, g, mul_zero])
    have sg : ∀ p ∈ active x v, ∀ q ∈ active x v, ∀ r ∈ active x v, Orth x p q → Orth x p r → Orth x q r →
        f t p q * f t p r * f t q r < 0 := fun p hp q hq r hr' pq pr qr => by
      have s0 : f 0 p q * f 0 p r * f 0 q r < 0 := by
        have e1 := start p hp q hq pq; have e2 := start p hp r hr' pr; have e3 := start q hq r hr' qr
        have n1 := C.height_ne hr hb hp; have n2 := C.height_ne hr hb hq; have n3 := C.height_ne hr hb hr'
        have : f 0 p q * f 0 p r * f 0 q r = -(scale x a b c d m p * h p * (scale x a b c d m q * h q) * (scale x a b c d m r * h r)) ^ 2 := by
          rw [show f 0 p q = -(scale x a b c d m p * h p * (scale x a b c d m q * h q)) by linarith,
            show f 0 p r = -(scale x a b c d m p * h p * (scale x a b c d m r * h r)) by linarith,
            show f 0 q r = -(scale x a b c d m q * h q * (scale x a b c d m r * h r)) by linarith]; ring
        rw [this]
        have : 0 < (scale x a b c d m p * h p * (scale x a b c d m q * h q) * (scale x a b c d m r * h r)) ^ 2 := by positivity
        linarith
      by_contra g
      obtain ⟨u, ⟨u0, u1⟩, hu⟩ := intermediate_value_Icc h0 ((((cf p q).mul (cf p r)).mul (cf q r)).continuousOn)
        (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨s0.le, not_lt.1 g⟩)
      have b' := before u u0 (u1.trans_lt h1)
      exact mul_ne_zero (mul_ne_zero (b' p hp q hq pq) (b' p hp r hr' pr)) (b' q hq r hr' qr) hu
    obtain ⟨η, hη⟩ := sol (T t / S t) nz fun p hp q hq r hr' pq pr qr => by
      have := sg p hp q hq r hr' pq pr qr
      simp only [f] at this
      rw [dotT_scale hS, dotT_scale hS, dotT_scale hS] at this
      have n1 := fac_ne (x := x) (a := a) (b := b) hS p; have n2 := fac_ne (x := x) (a := a) (b := b) hS q
      have n3 := fac_ne (x := x) (a := a) (b := b) hS r
      by_contra g
      have k : 0 < (fac x a b (S t) p * fac x a b (S t) q * fac x a b (S t) r) ^ 2 := by positivity
      nlinarith [mul_nonneg k.le (not_lt.1 g)]
    obtain ⟨y, y1, y2, y3, y4, y5⟩ := exists_turned C hr hb hS hη
    exact ⟨(t, y), ⟨⟨y1, y2, y3, y4, y5⟩, ⟨h0, h1.le.trans t1⟩, fun w _ => by rw [mem_sphere_zero_iff_norm]; exact y1 w⟩, rfl⟩
  -- the limit
  have lim : t₁ ∈ Prod.fst '' (𝒦 ∩ (Set.Icc 0 1 ×ˢ Set.univ.pi fun _ : V => Metric.sphere (0 : E) 1)) := by
    rw [← (cpt.image continuous_fst).isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    -- two times just before `t₁`; `S` is 0 at one of them at most
    set δ := min ε t₁ with hδ
    have δ0 : 0 < δ := lt_min hε tpos
    have δ1 : δ ≤ ε := min_le_left _ _
    have δ2 : δ ≤ t₁ := min_le_right _ _
    have near : ∀ t, t₁ - δ < t → t < t₁ → dist t₁ t < ε := fun t h1 h2 => by rw [Real.dist_eq, abs_of_pos] <;> linarith
    by_cases k : S (t₁ - δ / 2) = 0
    · refine ⟨t₁ - δ / 3, inK _ (by linarith) (by linarith) fun k' => ?_, near _ (by linarith) (by linarith)⟩
      simp only [S] at k k'
      have : S₁ - 1 = 0 := by
        have e : δ * (S₁ - 1) = 0 := by linear_combination 6 * (k' - k)
        exact (mul_eq_zero.1 e).resolve_left δ0.ne'
      rw [this] at k; norm_num at k
    · exact ⟨t₁ - δ / 2, inK _ (by linarith) (by linarith) k, near _ (by linarith) (by linarith)⟩
  obtain ⟨⟨t', y⟩, ⟨⟨y1, y2, y3, y4, y5⟩, -⟩, e'⟩ := lim
  have e' : t' = t₁ := e'
  subst e'
  simp only at y1 y2 y3 y4 y5 hz
  have as : Assignment x y := ⟨fun w e => by have := y1 w; rw [e, norm_zero] at this; exact zero_ne_one this, y2⟩
  set S' := S t'
  set T' := T t'
  have horizontal : ∀ w, Orth x v w → y w 0 = 0 := fun w ow => by
    have vw : v ≠ w := fun e => orth_irr hr v (by have := ow; rwa [← e] at this)
    have k := y2 v w vw ow
    rw [inner3, y3, y4, zero_mul, zero_mul, add_zero, add_zero] at k
    refine (mul_eq_zero.1 k).resolve_left fun g => as.ne_zero v (ext3 g y3 y4)
  have U0 : ∀ w, w ≠ v → 0 < (turned x a b c d m D S' T' w).1 ^ 2 + (√D * (turned x a b c d m D S' T' w).2) ^ 2 := fun w hw => by
    rw [mul_pow, Real.sq_sqrt D0.le]; exact C.turned_ne hr hw (ST t')
  have par := fun w (hw : w ≠ v) => planar_par (U0 w hw) (y5 w hw)
  -- a horizontal limit on the line of the label `e`
  have coll : ∀ w e, w ≠ v → e ≠ v → e ≠ w → Orth x v e → y w 0 = 0 →
      (∃ r : ℝ, (turned x a b c d m D S' T' w).1 = r * (turned x a b c d m D S' T' e).1 ∧
        (turned x a b c d m D S' T' w).2 = r * (turned x a b c d m D S' T' e).2) → False := by
    rintro w e hw he hew ve w0 ⟨r, r1, r2⟩
    obtain ⟨l, l1, l2⟩ := par w hw
    obtain ⟨n, n1, n2⟩ := par e he
    have e0 := horizontal e ve
    have n0 : n ≠ 0 := fun g => as.ne_zero e (ext3 e0 (by rw [n1, g, zero_mul]; rfl) (by rw [n2, g, zero_mul]; rfl))
    refine nc y as e w hew (l * r / n) (ext3 ?_ ?_ ?_)
    · show _ = l * r / n * y e 0
      rw [w0, e0, mul_zero]
    · show _ = l * r / n * y e 1
      rw [l1, n1, r1]; field_simp
    · show _ = l * r / n * y e 2
      rw [l2, n2, r2]; field_simp
  have av : a ≠ v := fun e => orth_irr hr v (by have := hb.va; rwa [e] at this)
  have bv : b ≠ v := fun e => orth_irr hr v (by have := hb.vb; rwa [e] at this)
  have ta : turned x a b c d m D S' T' a = (S', T') := by unfold turned; rw [ite_eq_left (orth_symm hb.ab)]
  have tb : turned x a b c d m D S' T' b = (-(D * T'), S') := by
    unfold turned; rw [ite_eq_right (orth_irr hr b), ite_eq_left hb.ab]
  -- the edge with product 0 joins `C` and `R`
  have fin : ∀ p ∈ active x v, ∀ q ∈ inside x v a b, Orth x a p ∨ Orth x b p → Orth x p q → dotT x a b c d m D S' T' p q = 0 → False := by
    intro p hp q hq cp o z
    have aq := inside_active hb.va hq
    have pq : p ≠ q := fun e => orth_irr hr p (by have := o; rwa [← e] at this)
    have k := y2 p q pq o
    obtain ⟨l, l1, l2⟩ := par p hp.1
    obtain ⟨n, n1, n2⟩ := par q aq.1
    have k0 : y p 0 * y q 0 = 0 := by
      rw [inner3, l1, l2, n1, n2] at k
      unfold dotT at z
      linear_combination k - l * n * z - l * n * (turned x a b c d m D S' T' p).2 * (turned x a b c d m D S' T' q).2 * s2
    have pa : a ≠ p := fun e => hp.2 (e ▸ hb.va)
    have pb : b ≠ p := fun e => hp.2 (e ▸ hb.vb)
    have qa : a ≠ q := fun e => aq.2 (e ▸ hb.va)
    have qb : b ≠ q := fun e => aq.2 (e ▸ hb.vb)
    have pos : 0 < S' ^ 2 + D * T' ^ 2 := by have := ST t'; rcases this with g | g <;> positivity
    unfold dotT at z
    rcases mul_eq_zero.1 k0 with g | g
    · by_cases i : Orth x b p
      · exact coll p a hp.1 av pa hb.va g ⟨1, by rw [ta]; unfold turned; rw [ite_eq_left i]; simp, by
          rw [ta]; unfold turned; rw [ite_eq_left i]; simp⟩
      · exact coll p b hp.1 bv pb hb.vb g ⟨1, by rw [tb]; unfold turned; rw [ite_eq_right i, ite_eq_left (cp.resolve_right i)]; simp, by
          rw [tb]; unfold turned; rw [ite_eq_right i, ite_eq_left (cp.resolve_right i)]; simp⟩
    · by_cases i : Orth x b p
      · have tp : turned x a b c d m D S' T' p = (S', T') := by unfold turned; rw [ite_eq_left i]
        rw [tp] at z
        simp only at z
        exact coll q b aq.1 bv qb hb.vb g (by rw [tb]; exact perp_first pos z)
      · have tp : turned x a b c d m D S' T' p = (-(D * T'), S') := by
          unfold turned; rw [ite_eq_right i, ite_eq_left (cp.resolve_right i)]
        rw [tp] at z
        simp only at z
        exact coll q a aq.1 av qa hb.va g (by rw [ta]; exact perp_second D0.ne' pos z)
  have hz : dotT x a b c d m D S' T' p q = 0 := hz
  rcases active_cases (a := a) (b := b) hp with ip | ip <;> rcases active_cases (a := a) (b := b) hq with iq | iq
  · -- both interior: the product never changes
    have e : f 0 p q = dotT x a b c d m D S' T' p q := by
      simp only [f, dotT, turned_inside ip, turned_inside iq]
    exact f0 p hp q hq o (e.trans hz)
  · exact fin q hq p ip (mem_boundary.1 iq).2 (orth_symm o) (by rw [dotT_comm]; exact hz)
  · exact fin p hp q iq (mem_boundary.1 ip).2 o hz
  · -- both in `C`: mates, and the product is `S² + D T²` up to a factor
    have pos : 0 < S' ^ 2 + D * T' ^ 2 := by have := ST t'; rcases this with g | g <;> positivity
    have k1 := (mem_boundary.1 ip).2
    have k2 := (mem_boundary.1 iq).2
    by_cases i : Orth x b p <;> by_cases j : Orth x b q
    · unfold dotT turned at hz
      rw [ite_eq_left i, ite_eq_left j] at hz
      simp only at hz
      exact pos.ne' (by linear_combination hz)
    · exact (hb.symm.apart hr.ne_zero i (k2.resolve_right j) o).elim hp.2 hq.2
    · exact (hb.apart hr.ne_zero (k1.resolve_right i) j o).elim hp.2 hq.2
    · unfold dotT turned at hz
      rw [ite_eq_right i, ite_eq_left (k1.resolve_right i), ite_eq_right j, ite_eq_left (k2.resolve_right j)] at hz
      simp only at hz
      exact mul_ne_zero D0.ne' pos.ne' (by linear_combination hz)

end TwoAxes
