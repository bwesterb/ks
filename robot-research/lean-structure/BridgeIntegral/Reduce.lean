import BridgeIntegral.Local
import GapIntegrals.Main

/-!
# From a bridge in a uniform frame to one event for Haar measure
-/

open MeasureTheory Set TriangleRules FrameCover GapIntegrals
open IndependentHoles (Same)
open scoped InnerProductSpace ENNReal
namespace BridgeIntegral

/-- Coordinates in the standard frame. -/
noncomputable def co (y : E) : Fin 3 → ℝ := fun i => ⟪y, ax i⟫_ℝ

/-- The event for the triple `e = (y, n, x)`. -/
def Om (τ ρ : ℝ) : Set (Fin 3 → E) := {e | Ev (co (e 2)) (co (e 0)) (co (e 1)) τ ρ}

theorem meas_Om (τ ρ : ℝ) : MeasurableSet (Om τ ρ) := by
  have c : ∀ i j, Measurable fun e : Fin 3 → E => co (e i) j := fun i j => by
    have : Measurable fun z : E => ⟪z, ax j⟫_ℝ := by fun_prop
    exact this.comp (measurable_pi_apply i)
  have F : ∀ {f g h : (Fin 3 → E) → ℝ}, Measurable f → Measurable g → Measurable h → MeasurableSet {e | Fst (f e) (g e) (h e)} := fun hf hg hh =>
    (measurableSet_lt (hg.abs) (hf.abs)).inter (measurableSet_lt (hh.abs) (hf.abs))
  refine ((F (c _ _) (c _ _) (c _ _)).inter (F (c _ _) (c _ _) (c _ _))).inter (((F ?_ ?_ ?_).inter (F ?_ ?_ ?_)).inter ((F ?_ ?_ ?_).inter (F ?_ ?_ ?_)))
  all_goals first | exact (c _ _).add ((c _ _).const_mul _) | exact (c _ _).sub ((c _ _).const_mul _)

/-! ### Haar measure -/

instance : nu.IsInvInvariant := ⟨by
  have hm : Measurable fun h : U3 => h⁻¹ := measurable_inv
  have p : IsProbabilityMeasure (nu.map fun h => h⁻¹) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h : (nu.map fun h => h⁻¹).IsHaarMeasure := by
    have l : (nu.map fun h => h⁻¹).IsMulLeftInvariant := ⟨fun k => by
      rw [Measure.map_map (measurable_const_mul k) hm]
      have : ((fun x => k * x) ∘ fun h => h⁻¹) = (fun h => h⁻¹) ∘ fun x => x * k⁻¹ := by funext x; simp
      rw [this, ← Measure.map_map hm (measurable_mul_const _), map_mul_right_eq_self]⟩
    exact Measure.isHaarMeasure_of_isCompact_nonempty_interior _ univ isCompact_univ (by simp) (by rw [measure_univ]; simp) (by rw [measure_univ]; simp)
  change nu.map (fun h => h⁻¹) = nu
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

theorem nu_on {Ω : Set (Fin 3 → E)} (hΩ : MeasurableSet Ω) {e : Fin 3 → E} (he : Orthonormal ℝ e) : nu {g | mv g e ∈ Ω} = nu {g | mv g ax ∈ Ω} := by
  obtain ⟨k, rfl⟩ := ex_mv ax_on he; exact nu_right hΩ k ax

theorem nu_inv {Ω : Set (Fin 3 → E)} (hΩ : MeasurableSet Ω) {e : Fin 3 → E} (he : Orthonormal ℝ e) : nu {g | mv g⁻¹ e ∈ Ω} = nu {g | mv g ax ∈ Ω} := by
  rw [← nu_on hΩ he]; exact Measure.measure_preimage_inv nu {g | mv g e ∈ Ω}

theorem co_inv (g : U3) (y : Fin 3 → E) (j i : Fin 3) : co (mv g⁻¹ y j) i = ⟪y j, mv g ax i⟫_ℝ := by
  have h := (Unitary.linearIsometryEquiv g).inner_map_map (mv g⁻¹ y j) (ax i)
  unfold co; rw [← h]; congr 1
  change mv g (mv g⁻¹ y) j = y j
  rw [← mv_mul, mul_inv_cancel]; rfl

/-! ### The tangent of a pair -/

/-- Each orthogonal pair in the plane of `Y`, `N` is `Y + τN`, `N - τY` up to factors and order, with `|τ| ≤ 1`. -/
theorem tangent {Y N f g : E} {a b c d : ℝ} (hY : ‖Y‖ = 1) (hN : ‖N‖ = 1) (hYN : ⟪Y, N⟫_ℝ = 0) (hf : f = a • Y + b • N) (hg : g = c • Y + d • N)
    (f0 : f ≠ 0) (g0 : g ≠ 0) (fg : ⟪f, g⟫_ℝ = 0) : ∃ τ : ℝ, |τ| ≤ 1 ∧
      ∀ e l, IndependentHoles.Top e f l → IndependentHoles.Top e g l → IndependentHoles.Top e (Y + τ • N) l ∧ IndependentHoles.Top e (N - τ • Y) l := by
  have o : a * c + b * d = 0 := by
    have hNY : ⟪N, Y⟫_ℝ = 0 := (real_inner_comm _ _).trans hYN
    rw [hf, hg] at fg
    have : c * a + d * b = 0 := by
      simpa [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hY, hN, hYN, hNY] using fg
    linarith
  have S : ∀ {e : Fin 3 → E} {u : E} {k : ℝ} {l : Fin 3}, k ≠ 0 → IndependentHoles.Top e (k • u) l → IndependentHoles.Top e u l := fun {e u k l} hk h => by
    unfold IndependentHoles.Top at *; rwa [ab_smul e u hk] at h
  rcases le_or_gt |b| |a| with h | h
  · have a0 : a ≠ 0 := by
      rintro rfl; rw [abs_zero, abs_nonpos_iff] at h; exact f0 (by rw [hf, h]; simp)
    have c' : c = -(b / a) * d := by field_simp; linarith
    have d0 : d ≠ 0 := by rintro rfl; exact g0 (by rw [hg, c']; simp)
    refine ⟨b / a, by rw [abs_div]; exact div_le_one_of_le₀ h (abs_nonneg _), fun e l h1 h2 => ⟨S a0 ?_, S d0 ?_⟩⟩
    · convert h1 using 1; rw [hf, smul_add, smul_smul, mul_div_cancel₀ _ a0]
    · convert h2 using 1; rw [hg, c']; module
  · have b0 : b ≠ 0 := by rintro rfl; rw [abs_zero] at h; exact absurd h (not_lt.2 (abs_nonneg _))
    have d' : d = -(a / b) * c := by field_simp; linarith
    have c0 : c ≠ 0 := by rintro rfl; exact g0 (by rw [hg, d']; simp)
    refine ⟨-(a / b), by rw [abs_neg, abs_div]; exact div_le_one_of_le₀ h.le (abs_nonneg _), fun e l h1 h2 => ⟨S c0 ?_, S b0 ?_⟩⟩
    · convert h2 using 1; rw [hg, d']; module
    · convert h1 using 1; rw [hf]; rw [smul_sub, smul_smul, show b * -(a / b) = -a by field_simp]; module

theorem top_fst {e : Fin 3 → E} {u : E} {i j k : Fin 3} (h : IndependentHoles.Top e u i) (ji : j ≠ i) (ki : k ≠ i) :
    Fst ⟪u, e i⟫_ℝ ⟪u, e j⟫_ℝ ⟪u, e k⟫_ℝ := by
  have u0 : u ≠ 0 := by
    rintro rfl
    have := h j ji; simp [ab] at this
  have := (IndependentHoles.top_iff u0).1 h
  exact ⟨this j ji, this k ki⟩

/-! ### The event -/

/-- `x`, `y` with label `k`, the four others with label `l`. -/
def Br (X Y N : E) (τ ρ : ℝ) (l k : Fin 3) (e : Fin 3 → E) : Prop :=
  (IndependentHoles.Top e X k ∧ IndependentHoles.Top e Y k) ∧ (IndependentHoles.Top e (Y + τ • N) l ∧ IndependentHoles.Top e (N - τ • Y) l) ∧
    (IndependentHoles.Top e (X + ρ • N) l ∧ IndependentHoles.Top e (N - ρ • X) l)

theorem meas_Br (X Y N : E) (τ ρ : ℝ) (l k : Fin 3) : MeasurableSet {e | Br X Y N τ ρ l k e} := by
  have m := IndependentHoles.meas_top
  exact ((m _ _).inter (m _ _)).inter (((m _ _).inter (m _ _)).inter ((m _ _).inter (m _ _)))

theorem top_perm (σ : Equiv.Perm (Fin 3)) (e : Fin 3 → E) (u : E) (i : Fin 3) :
    IndependentHoles.Top (e ∘ σ) u i ↔ IndependentHoles.Top e u (σ i) := by
  have a : ∀ k, ab (e ∘ σ) u k = ab e u (σ k) := fun k => rfl
  unfold IndependentHoles.Top
  simp only [a]
  constructor
  · intro q k hk
    have := q (σ.symm k) (fun z => hk (by rw [← z, Equiv.apply_symm_apply]))
    rwa [Equiv.apply_symm_apply] at this
  · intro q k hk; exact q _ fun z => hk (σ.injective z)

theorem br_perm (X Y N : E) (τ ρ : ℝ) (σ : Equiv.Perm (Fin 3)) :
    nu {g | Br X Y N τ ρ (σ 0) (σ 2) (mv g ax)} = nu {g | Br X Y N τ ρ 0 2 (mv g ax)} := by
  have h := nu_on (meas_Br X Y N τ ρ 0 2) (ax_on.comp σ σ.injective)
  refine Eq.trans (congrArg nu ?_) h
  ext g
  change _ ↔ Br X Y N τ ρ 0 2 (mv g ax ∘ σ)
  unfold Br
  simp only [top_perm]; rfl

theorem br_om {X Y N : E} (h : Orthonormal ℝ ![Y, N, X]) (τ ρ : ℝ) : nu {g | Br X Y N τ ρ 0 2 (mv g ax)} ≤ nu {g | mv g ax ∈ Om τ ρ} := by
  rw [← nu_inv (meas_Om τ ρ) h]
  refine measure_mono fun g hg => ?_
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := hg
  have add : ∀ (P Q : E) (r : ℝ) i, ⟪P + r • Q, mv g ax i⟫_ℝ = ⟪P, mv g ax i⟫_ℝ + r * ⟪Q, mv g ax i⟫_ℝ := fun P Q r i => by
    rw [inner_add_left, real_inner_smul_left]
  have sub : ∀ (P Q : E) (r : ℝ) i, ⟪P - r • Q, mv g ax i⟫_ℝ = ⟪P, mv g ax i⟫_ℝ - r * ⟪Q, mv g ax i⟫_ℝ := fun P Q r i => by
    rw [inner_sub_left, real_inner_smul_left]
  have n10 : (1 : Fin 3) ≠ 0 := by decide
  have n20 : (2 : Fin 3) ≠ 0 := by decide
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  have f1 := top_fst b1 n10 n20
  have f2 := top_fst b2 n10 n20
  have f3 := top_fst c1 n10 n20
  have f4 := top_fst c2 n10 n20
  simp only [add, sub] at f1 f2 f3 f4
  change Ev (co (mv g⁻¹ ![Y, N, X] 2)) (co (mv g⁻¹ ![Y, N, X] 0)) (co (mv g⁻¹ ![Y, N, X] 1)) τ ρ
  unfold Ev
  simp only [co_inv]
  exact ⟨⟨top_fst a1 n02 n12, top_fst a2 n02 n12⟩, ⟨f1, f2⟩, f3, f4⟩

theorem fst_congr {a b c a' b' c' : ℝ} (ha : |a| = |a'|) (hb : |b| = |b'|) (hc : |c| = |c'|) : Fst a b c ↔ Fst a' b' c' := by
  unfold Fst; rw [ha, hb, hc]

/-- Reversing `y` or `x` reverses one orientation. -/
theorem ev_sign (x y n : Fin 3 → ℝ) (τ ρ : ℝ) (α β : Bool) :
    Ev (fun i => sg β * x i) (fun i => sg α * y i) n τ ρ ↔ Ev x y n (sg α * τ) (sg β * ρ) := by
  have A : ∀ (γ : Bool) (a b r : ℝ), |sg γ * a + r * b| = |a + sg γ * r * b| := fun γ a b r => by
    cases γ
    · rw [← abs_neg]; congr 1; simp [sg]; ring
    · simp [sg]
  have B : ∀ (γ : Bool) (a b r : ℝ), |b - r * (sg γ * a)| = |b - sg γ * r * a| := fun γ a b r => by congr 1; ring
  have C : ∀ (γ : Bool) (a : ℝ), |sg γ * a| = |a| := fun γ a => by rw [abs_mul, sg_abs, one_mul]
  unfold Ev
  refine and_congr (and_congr (fst_congr (C _ _) (C _ _) (C _ _)) (fst_congr (C _ _) (C _ _) (C _ _))) (and_congr (and_congr ?_ ?_) (and_congr ?_ ?_))
  · exact fst_congr (A _ _ _ _) (A _ _ _ _) (A _ _ _ _)
  · exact fst_congr (B _ _ _ _) (B _ _ _ _) (B _ _ _ _)
  · exact fst_congr (A _ _ _ _) (A _ _ _ _) (A _ _ _ _)
  · exact fst_congr (B _ _ _ _) (B _ _ _ _) (B _ _ _ _)

theorem om_sign (τ ρ : ℝ) (α β : Bool) : nu {g | mv g ax ∈ Om (sg α * τ) (sg β * ρ)} = nu {g | mv g ax ∈ Om τ ρ} := by
  have on : Orthonormal ℝ ![sg α • ax 0, ax 1, sg β • ax 2] := by
    have n : ∀ γ i, ‖sg γ • ax i‖ = 1 := fun γ i => by rw [norm_smul, Real.norm_eq_abs, sg_abs, one_mul, ax_on.1 i]
    have o : ∀ i j, i ≠ j → ⟪ax i, ax j⟫_ℝ = 0 := fun i j h => ax_on.2 h
    exact triple (n _ _) (ax_on.1 1) (n _ _) (by rw [real_inner_smul_left, o 0 1 (by decide), mul_zero])
      (by rw [real_inner_smul_left, real_inner_smul_right, o 0 2 (by decide), mul_zero, mul_zero]) (by rw [real_inner_smul_right, o 1 2 (by decide), mul_zero])
  refine Eq.trans (congrArg nu ?_) (nu_on (meas_Om τ ρ) on)
  ext g
  refine (ev_sign _ _ _ τ ρ α β).symm.trans (iff_of_eq ?_)
  have L : ∀ γ i, (fun j => sg γ * co (mv g ax i) j) = co ((g : E →L[ℝ] E) (sg γ • ax i)) := fun γ i => by
    ext j; unfold co; rw [map_smul, real_inner_smul_left]; rfl
  rw [L, L]; rfl

theorem span2 {X Y N f : E} (o : Orthonormal ℝ ![X, Y, N]) (h : ⟪X, f⟫_ℝ = 0) : f = ⟪f, Y⟫_ℝ • Y + ⟪f, N⟫_ℝ • N := by
  refine ext_inner_right ℝ fun z => ?_
  have := inner_sum o f z
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
  rw [this, (real_inner_comm _ _).trans h, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm z Y, real_inner_comm z N]; ring

/-- **The reduction**: six choices of the two labels, four orientations of equal chance. -/
theorem reduce {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) {x y f g h j : E} (x0 : x ≠ 0) (y0 : y ≠ 0) (f0 : f ≠ 0) (g0 : g ≠ 0) (h0 : h ≠ 0) (j0 : j ≠ 0)
    (xy : ⟪x, y⟫_ℝ = 0) (fg : ⟪f, g⟫_ℝ = 0) (hj : ⟪h, j⟫_ℝ = 0) (xf : ⟪x, f⟫_ℝ = 0) (xg : ⟪x, g⟫_ℝ = 0) (yh : ⟪y, h⟫_ℝ = 0) (yj : ⟪y, j⟫_ℝ = 0) :
    ∃ t s : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ (0 ≤ s ∧ s ≤ 1) ∧
      4 * μ {e | Same e x y ∧ Same e f g ∧ Same e h j} ≤ 6 * ∑ σ : Bool, ∑ ω : Bool, nu {g | mv g ax ∈ Om (sg σ * t) (sg ω * s)} := by
  have hX := nz_norm x0
  have hY := nz_norm y0
  have XY : ⟪nz x, nz y⟫_ℝ = 0 := nz_orth xy
  have sm : ∀ {u z : E}, ⟪u, z⟫_ℝ = 0 → ⟪nz u, z⟫_ℝ = 0 := fun {u z} h => by unfold nz; rw [real_inner_smul_left, h, mul_zero]
  have Xf := sm xf
  have Xg := sm xg
  have Yh := sm yh
  have Yj := sm yj
  have TX : ∀ {e l}, IndependentHoles.Top e (nz x) l ↔ IndependentHoles.Top e x l := top_unit x0
  have TY : ∀ {e l}, IndependentHoles.Top e (nz y) l ↔ IndependentHoles.Top e y l := top_unit y0
  generalize nz x = X at *
  generalize nz y = Y at *
  obtain ⟨N, hN, XN, YN⟩ := ex_third hX hY XY
  have YX := (real_inner_comm X Y).trans XY
  have NX := (real_inner_comm X N).trans XN
  have o1 := triple hX hY hN XY XN YN
  have o2 := triple hY hX hN YX YN XN
  have o3 := triple hY hN hX YN YX NX
  obtain ⟨τ, t1, hτ⟩ := tangent hY hN YN (span2 o1 Xf) (span2 o1 Xg) f0 g0 fg
  obtain ⟨ρ, s1, hρ⟩ := tangent hX hN XN (span2 o2 Yh) (span2 o2 Yj) h0 j0 hj
  refine ⟨|τ|, |ρ|, ⟨abs_nonneg _, t1⟩, ⟨abs_nonneg _, s1⟩, ?_⟩
  have sg4 : ∀ σ ω, nu {g | mv g ax ∈ Om (sg σ * |τ|) (sg ω * |ρ|)} = nu {g | mv g ax ∈ Om τ ρ} := fun σ ω => by
    obtain ⟨a, ea, ha⟩ := ex_sign τ
    obtain ⟨b, eb, hb⟩ := ex_sign ρ
    obtain ⟨a, rfl⟩ := ex_sg ea
    obtain ⟨b, rfl⟩ := ex_sg eb
    rw [om_sign, ← om_sign |τ| |ρ| a b, ← ha, ← hb]
  rw [Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ω _ => sg4 σ ω]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  have mS := IndependentHoles.meas_same
  have e1 := haar_eq hμ ((mS x y).inter ((mS f g).inter (mS h j))) fun e =>
    and_congr (exists_congr fun i => and_congr top_neg top_neg) (and_congr (exists_congr fun i => and_congr top_neg top_neg)
      (exists_congr fun i => and_congr top_neg top_neg))
  have e2 : nu {k | mv k ax ∈ {e : Fin 3 → E | Same e x y} ∩ ({e | Same e f g} ∩ {e | Same e h j})} ≤ 6 * nu {g | mv g ax ∈ Om τ ρ} := by
    have sub : {k | mv k ax ∈ {e : Fin 3 → E | Same e x y} ∩ ({e | Same e f g} ∩ {e | Same e h j})} ⊆
        ⋃ σ : Equiv.Perm (Fin 3), {k | Br X Y N τ ρ (σ 0) (σ 2) (mv k ax)} := by
      rintro k ⟨⟨a, a1, a2⟩, ⟨l, l1, l2⟩, l', l3, l4⟩
      have on := on_mv k ax_on
      obtain ⟨ll, -⟩ := IndependentHoles.bridge_labels on x0 y0 f0 g0 h0 j0 xy fg hj xf xg yh yj a1 a2 l1 l2 l3 l4
      subst ll
      have lk : l ≠ a := fun q => IndependentHoles.no_mono on x0 f0 g0 xf xg fg a1 (q ▸ l1) (q ▸ l2)
      have ex : ∀ l a : Fin 3, l ≠ a → ∃ σ : Equiv.Perm (Fin 3), σ 0 = l ∧ σ 2 = a := by decide
      obtain ⟨σ, h1, h2⟩ := ex l a lk
      refine mem_iUnion.2 ⟨σ, ?_⟩
      change Br X Y N τ ρ (σ 0) (σ 2) (mv k ax)
      rw [h1, h2]
      exact ⟨⟨TX.2 a1, TY.2 a2⟩, hτ _ _ l1 l2, hρ _ _ l3 l4⟩
    refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
    rw [tsum_fintype, Finset.sum_congr rfl fun σ _ => br_perm X Y N τ ρ σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul' (by norm_num [Nat.factorial]) (br_om o3 τ ρ)
  have e3 : μ {e | Same e x y ∧ Same e f g ∧ Same e h j} ≤ 6 * nu {g | mv g ax ∈ Om τ ρ} := e1.le.trans e2
  calc _ ≤ 4 * (6 * nu {g | mv g ax ∈ Om τ ρ}) := mul_le_mul_right e3 _
    _ = _ := by ring

end BridgeIntegral
