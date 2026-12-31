import TwelveUnknown.Six

/-! # The completion theorem (072g; with thirteen rays 072h): proof -/

open scoped InnerProductSpace
open Polynomial TriangleRules BowTies LinearRelations OneOffPlanes OneCut RaySign

namespace TwelveUnknown

variable {V : Type} [Fintype V] {x y : V → E} {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E}

/-- The unknown rays: those not over `K`. -/
def unknown (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (y : V → E) : Set V := (kRays K b y)ᶜ

/-- **The table of 072g**, and 32 for thirteen rays (072h). -/
def cost (k : ℕ) : ℕ := if k ≤ 2 then 1 else if k ≤ 4 then 2 else if k ≤ 7 then 4 else if k ≤ 8 then 8 else if k ≤ 11 then 16 else 32

theorem cost_mono {k l : ℕ} (h : k ≤ l) : cost k ≤ cost l := by unfold cost; split_ifs <;> omega

theorem cost_three : ∀ k < 14, 3 ≤ k → 2 * cost (k - 3) ≤ cost k ∧ (9 ≤ k → 2 * cost (k - 9) ≤ cost (k - 6)) := by decide
theorem cost_five : ∀ k < 14, 5 ≤ k → 4 * cost (k - 5) ≤ cost k ∧ (11 ≤ k → 4 * cost (k - 11) ≤ cost (k - 6)) := by decide
theorem cost_nine : ∀ k < 14, 9 ≤ k → 16 * cost (k - 9) ≤ cost k := by decide

theorem cost_pays {k a n : ℕ} (hk : k < 14) (ha : a ≤ k) (h : Pays a n) :
    n * cost (k - a) ≤ cost k ∧ (6 ≤ k - a → n * cost (k - a - 6) ≤ cost (k - 6)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨c1, c2⟩ := cost_three k hk (by omega)
    exact ⟨(Nat.mul_le_mul h2 (cost_mono (by omega))).trans c1, fun h => (Nat.mul_le_mul h2 (cost_mono (by omega))).trans (c2 (by omega))⟩
  · obtain ⟨c1, c2⟩ := cost_five k hk (by omega)
    exact ⟨(Nat.mul_le_mul h2 (cost_mono (by omega))).trans c1, fun h => (Nat.mul_le_mul h2 (cost_mono (by omega))).trans (c2 (by omega))⟩
  · exact ⟨(Nat.mul_le_mul h2 (cost_mono (by omega))).trans (cost_nine k hk (by omega)), fun h => by omega⟩

theorem cost_six : ∀ k < 14, 6 ≤ k → cost (k - 6) * 2 ≤ cost k := by decide

/-- The outcome over some extension `L`: all rays known, or all but a pair of loose bases. -/
def Known (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (x y : V → E) (n m : ℕ) : Prop :=
  (∃ L : Subfield ℝ, K ≤ L ∧ K.relfinrank L ≠ 0 ∧ K.relfinrank L ≤ n ∧ ∀ v, IsKRay L b (y v)) ∨
  ∃ L : Subfield ℝ, K ≤ L ∧ K.relfinrank L ≠ 0 ∧ K.relfinrank L ≤ m ∧ ∃ f g p q s t, LoosePair x f g p q s t ∧ ∀ v, IsKRay L b (y v) ↔ v ∉ sixSet f g

theorem Known.trans {L : Subfield ℝ} {n m k l l' : ℕ} (h : Known L b x y n m) (hL : K ≤ L) (h0 : K.relfinrank L ≠ 0) (h1 : K.relfinrank L ≤ k)
    (a : k * n ≤ l) (a' : k * m ≤ l') : Known K b x y l l' := by
  rcases h with ⟨M, m1, m2, m3, h⟩ | ⟨M, m1, m2, m3, h⟩
  all_goals have e := Subfield.relfinrank_mul_relfinrank hL m1
  · exact Or.inl ⟨M, hL.trans m1, by rw [← e]; exact mul_ne_zero h0 m2, by rw [← e]; exact (Nat.mul_le_mul h1 m3).trans a, h⟩
  · exact Or.inr ⟨M, hL.trans m1, by rw [← e]; exact mul_ne_zero h0 m2, by rw [← e]; exact (Nat.mul_le_mul h1 m3).trans a', h⟩

/-- **Enlarging the field step by step** (072g section 6). -/
theorem enlarge (hx : IsSmallestKS x) (T : Thresholds) (tab : TableTwelve) (hn : Fintype.card V ≤ 31) (hy : RealEmbeddings.Assignment x y) :
    ∀ (k : ℕ) (K : Subfield ℝ), GramIn K b → Small k → (unknown K b y).ncard = k → Known K b x y (cost k) (if 6 ≤ k then cost (k - 6) else 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro K hG hk hu
  have k13 : k ≤ 13 := by rcases hk with h | h; exacts [by omega, h.1.le]
  have nc := noCollision_of_smallest hx
  -- a step that makes `a` rays known
  have go : ∀ U ⊆ unknown K b y, Gives K b y U → Known K b x y (cost k) (if 6 ≤ k then cost (k - 6) else 0) := by
    rintro U hU ⟨C, hC, n, ⟨L, l1, l2, l3, l4⟩, hp⟩
    have hCu : C ⊆ unknown K b y := hC.trans hU
    have ca : C.ncard ≤ k := hu ▸ Set.ncard_le_ncard hCu (Set.toFinite _)
    have c3 : 3 ≤ C.ncard := by unfold Pays at hp; omega
    have sub : unknown L b y ⊆ unknown K b y \ C := fun v hv => ⟨fun h => hv (kray_mono l1 h), fun h => hv (l4 _ ⟨v, h, rfl⟩)⟩
    have cs : (unknown L b y).ncard ≤ k - C.ncard := by
      rw [← hu, ← Set.ncard_sdiff hCu (Set.toFinite _)]; exact Set.ncard_le_ncard sub (Set.toFinite _)
    have R := ih _ (by omega) L (gram_mono l1 hG) (Or.inl (by omega)) rfl
    obtain ⟨t1, t2⟩ := cost_pays (by omega) ca hp
    refine R.trans l1 l2 l3 ((Nat.mul_le_mul_left _ (cost_mono cs)).trans t1) ?_
    by_cases h6 : 6 ≤ (unknown L b y).ncard
    · rw [ite_eq_left h6, ite_eq_left (by omega : 6 ≤ k)]
      exact (Nat.mul_le_mul_left _ (cost_mono (by omega))).trans (t2 (by omega))
    · rw [ite_eq_right h6, mul_zero]; exact Nat.zero_le _
  by_cases all : ∀ v, IsKRay K b (y v)
  · refine Or.inl ⟨K, le_rfl, by rw [Subfield.relfinrank_self]; exact one_ne_zero, ?_, all⟩
    rw [Subfield.relfinrank_self]; unfold cost; split_ifs <;> omega
  push Not at all
  obtain ⟨v₀, h₀⟩ := all
  have csub : ∀ v, component x (kRays K b y) v ⊆ unknown K b y := fun v w hw => component_sub hw
  have small : ∀ v, Small (component x (kRays K b y) v).ncard := fun v => by
    have : (component x (kRays K b y) v).ncard ≤ k := hu ▸ Set.ncard_le_ncard (csub v) (Set.toFinite _)
    rcases hk with h | ⟨h, t⟩
    · exact Or.inl (by omega)
    · by_cases e : (component x (kRays K b y) v).ncard ≤ 12
      exacts [Or.inl e, Or.inr ⟨by omega, t⟩]
  rcases step hx T tab hn hG hy h₀ (small v₀) with g | six
  · exact go _ (csub v₀) g
  have o := fun v => (comp_island (b := b) hG nc hy v).outside hG nc hy
  by_cases more : ∃ v, ¬IsKRay K b (y v) ∧ v ∉ component x (kRays K b y) v₀
  · obtain ⟨v, hv, hv'⟩ := more
    rcases step hx T tab hn hG hy hv (small v) with g | six'
    · exact go _ (csub v) g
    · exfalso
      refine no_two_sixes hx.ks T hn (o v₀) (o v) (Set.disjoint_left.2 fun w h h' => hv' (component_trans h (component_symm h'))) (fun w h w' h' a => ?_) six six'
      exact hv' (component_trans (component_adj h (component_sub h') a) (component_symm h'))
  push Not at more
  obtain ⟨f, g, p, q, s, t, lp, eq⟩ := loose_of_six hx.ks (o v₀) six
  have eu : unknown K b y = sixSet f g := by
    rw [eq]; exact Set.Subset.antisymm (fun v hv => more v hv) (csub v₀)
  have c6 : 6 ≤ k := by
    obtain ⟨e, -⟩ := six
    rw [← hu, eu, eq, ← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine Or.inr ⟨K, le_rfl, by rw [Subfield.relfinrank_self]; exact one_ne_zero, ?_, f, g, p, q, s, t, lp, fun v => ?_⟩
  · rw [Subfield.relfinrank_self, ite_eq_left c6]; unfold cost; split_ifs <;> omega
  · rw [← eu]; exact not_not.symm

/-! ### The pair of loose bases -/

theorem roots_two {L : Subfield ℝ} {D : ℝ} (hD : D ∈ L) (D0 : 0 ≤ D) : RootOfDegree L 2 (Real.sqrt D) := by
  refine ⟨X ^ 2 - C ⟨D, hD⟩, fun h => ?_, ?_, ?_⟩
  · have := congrArg (fun p => coeff p 2) h; simp [coeff_C] at this
  · compute_degree
  · simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [show algebraMap L ℝ ⟨D, hD⟩ = D from rfl, Real.sq_sqrt D0, sub_self]

theorem roots_slope {L : Subfield ℝ} {D : ℝ} : rootsField L {D} = slopeField L (Real.sqrt D) := by rw [rootsField, Set.image_singleton]; rfl

theorem scale_bases {p q s t : E} {F G : Fin 3 → E} (B : FourAngles.TwoBases p q s t F G) {k l : Fin 3 → ℝ} (hk : ∀ i, k i ≠ 0) (hl : ∀ i, l i ≠ 0) :
    FourAngles.TwoBases p q s t (fun i => k i • F i) (fun i => l i • G i) := by
  refine ⟨fun i => smul_ne_zero (hk i) (B.f_ne i), fun i => smul_ne_zero (hl i) (B.g_ne i), fun i j ij => ?_, fun i j ij => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [real_inner_smul_left, real_inner_smul_right]
  · rw [B.f_orth i j ij]; ring
  · rw [B.g_orth i j ij]; ring
  · rw [B.xy]; ring
  · rw [B.pu]; ring
  · rw [B.qv]; ring
  · rw [B.sw]; ring
  · rw [B.tz]; ring

omit [Fintype V] in
theorem kray_smul {L : Subfield ℝ} {p : E} {c : ℝ} (hc : c ≠ 0) : IsKRay L b (c • p) ↔ IsKRay L b p := by
  have H : ∀ {c : ℝ} {p : E}, c ≠ 0 → IsKRay L b p → IsKRay L b (c • p) := fun {c p} hc ⟨h0, r, hr, h⟩ =>
    ⟨smul_ne_zero hc h0, r * c⁻¹, mul_ne_zero hr (inv_ne_zero hc), fun i => by
      have := h i; rwa [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel_left₀ hc]⟩
  exact ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using H (inv_ne_zero hc) h, H hc⟩

/-- Close to `y` no new right angles occur. -/
theorem near_graph (y : V → E) : ∃ δ > 0, ∀ z : V → E, (∀ v, ‖z v - y v‖ < δ) → ∀ v w, ⟪z v, z w⟫_ℝ = 0 → ⟪y v, y w⟫_ℝ = 0 := by
  have op : IsOpen {z : V → E | ∀ v w, ⟪y v, y w⟫_ℝ ≠ 0 → ⟪z v, z w⟫_ℝ ≠ 0} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun w => ?_
    by_cases h : ⟪y v, y w⟫_ℝ = 0
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, forall_true_left]
      have c : Continuous fun z : V → E => ⟪z v, z w⟫_ℝ := Continuous.inner (𝕜 := ℝ) (continuous_apply v) (continuous_apply w)
      rw [Set.iInter_const]; exact isOpen_ne_fun c continuous_const
  obtain ⟨δ, δ0, h⟩ := Metric.isOpen_iff.1 op y fun v w h => h
  refine ⟨δ, δ0, fun z hz v w h0 => ?_⟩
  by_contra hc
  exact h (show z ∈ Metric.ball y δ by rw [mem_ball_iff_norm, pi_norm_lt_iff δ0]; exact hz) v w hc h0

/-- What is true of the exceptional placement `y`. -/
structure Exceptional (K L : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (x y : V → E) (n : ℕ) (f g : Fin 3 → V) (p q s t : V) : Prop where
  loose : LoosePair x f g p q s t
  thirty : 30 ≤ Fintype.card V
  /-- the six are unknown -/
  unknown : ∀ v ∈ sixSet f g, ¬IsKRay L b (y v)
  /-- the other rays are over `L`, of degree at most the bound for six rays less -/
  known : ∀ v ∉ sixSet f g, IsKRay L b (y v)
  le : K ≤ L
  finite : K.relfinrank L ≠ 0
  small : 2 * K.relfinrank L ≤ n
  /-- one further number and a quadratic equation give all rays: the transcendence degree is at most one -/
  one_more : ∃ r : ℝ, ∃ M : Subfield ℝ, slopeField L r ≤ M ∧ (slopeField L r).relfinrank M ≠ 0 ∧ (slopeField L r).relfinrank M ≤ 2 ∧ ∀ v, IsKRay M b (y v)
  /-- arbitrarily near there are other placements, with the other rays fixed, without new right angles, and with the bound on the degree -/
  dense : ∀ ε > 0, ∃ z : V → E, RealEmbeddings.Assignment x z ∧ z ≠ y ∧ (∀ v ∉ sixSet f g, z v = y v) ∧ (∀ v, ‖z v - y v‖ < ε) ∧
    (∀ v w, ⟪z v, z w⟫_ℝ = 0 → ⟪y v, y w⟫_ℝ = 0) ∧ Within K b n (Set.range z)

/-- **The completion theorem** (072g).  `y` is a placement of all right angles of a smallest system `x` (for example `x` itself), and at most twelve rays (thirteen,
with the second table) are not over `K`.  Then all rays are defined over one extension of degree at most `cost k`, except possibly for a pair of loose bases that
can be moved with all other rays fixed; also then there is such a placement arbitrarily near. -/
theorem completion (hx : IsSmallestKS x) (T : Thresholds) (tab : TableTwelve) (hn : Fintype.card V ≤ 31) (hG : GramIn K b) (hy : RealEmbeddings.Assignment x y)
    (hk : Small (unknown K b y).ncard) : Within K b (cost (unknown K b y).ncard) (Set.range y) ∨
      ∃ L f g p q s t, Exceptional K L b x y (cost (unknown K b y).ncard) f g p q s t := by
  classical
  have k13 : (unknown K b y).ncard ≤ 13 := by rcases hk with h | h; exacts [by omega, h.1.le]
  have nc := noCollision_of_smallest hx
  have hr := hx.ks.isRays
  rcases enlarge (b := b) hx T tab hn hy _ K hG hk rfl with ⟨L, l1, l2, l3, h⟩ | ⟨L, l1, l2, l3, f, g, p, q, s, t, lp, hK⟩
  · exact Or.inl ⟨L, l1, l2, l3, by rintro _ ⟨v, rfl⟩; exact h v⟩
  have k6 : 6 ≤ (unknown K b y).ncard := by by_contra h; rw [ite_eq_right h] at l3; omega
  rw [ite_eq_left k6] at l3
  have c2 := cost_six _ (by omega) k6
  set n := cost (unknown K b y).ncard with hn'
  have hGL := gram_mono l1 hG
  have clean := loose_clean nc hr lp hy hK
  obtain ⟨w1, w2⟩ := loose_wings lp hy hK
  have kp := (hK p).2 lp.hp.1; have kq := (hK q).2 lp.hq.1; have ks := (hK s).2 lp.hs.1; have kt := (hK t).2 lp.ht.1
  have N : ∀ v, ‖y v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (hy.ne_zero v)
  set F : Fin 3 → E := fun i => ‖y (f i)‖⁻¹ • y (f i) with hF
  set G : Fin 3 → E := fun i => ‖y (g i)‖⁻¹ • y (g i) with hG'
  have P : FourAngles.Placement (y p) (y q) (y s) (y t) F G := ⟨bases_of lp hy (fun i => inv_ne_zero (N _)) (fun i => inv_ne_zero (N _)),
    fun i => by rw [hF, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (N _)], fun i => by rw [hG', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (N _)]⟩
  have up : ∀ {D : ℝ} {z : V → E}, D ∈ L → 0 ≤ D → (∀ v, IsKRay (rootsField L {D}) b (z v)) → Within K b n (Set.range z) := fun {D z} hD D0 h => by
    rw [roots_slope] at h
    have W : Within L b 2 (Set.range z) := within_of_root (roots_two hD D0) (by rintro _ ⟨v, rfl⟩; exact h v)
    exact (within_trans l1 l2 l3 W).mono c2 le_rfl
  have le : ∀ D : ℝ, L ≤ rootsField L {D} := fun D r hr => Subfield.subset_closure (Or.inl hr)
  rcases FourAngles.placement_alternative hGL kp kq ks kt clean P with ⟨-, D, hD, D0, h⟩ | H
  · refine Or.inl (up hD D0 fun v => ?_)
    by_cases hv : v ∈ sixSet f g
    · rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [(kray_smul (inv_ne_zero (N _))).1 (h i).1, (kray_smul (inv_ne_zero (N _))).1 (h i).2]
    · exact kray_mono (le D) ((hK v).2 hv)
  refine Or.inr ⟨L, f, g, p, q, s, t, lp, lp.thirty T hr, fun v hv h => (hK v).1 h hv, fun v hv => (hK v).2 hv, l1, l2, by omega, ?_, fun ε ε0 => ?_⟩
  · -- the slope of `f 1`
    obtain ⟨p', q', kp', -, -, -, W⟩ := w1.vec
    obtain ⟨e, d, ke, kd, -, -, -, r, c, c0, hc⟩ := slope hGL kp' W.ka.1 W.u0 W.uK W.au
    have hL := K_le_slope L r
    have kf1 : IsKRay (slopeField L r) b (y (f 1)) := isKRay_iff.2 ⟨W.u0, _, KVec.add (fun i => hL (ke i)) (KVec.smul (fun i => hL (kd i)) (t_mem_slope L r)), c, hc⟩
    have hGr := gram_mono hL hGL
    have fq : Differ (y q) (y (f 1)) := nc y hy _ _ fun e => lp.hq.1 (Or.inl ⟨1, e.symm ▸ rfl⟩)
    have kf2 : IsKRay (slopeField L r) b (y (f 2)) := kray_of_two hGr W.v0 (kray_mono hL kq) kf1 fq (sw w1.cv) (sw W.uv)
    have kf0 : IsKRay (slopeField L r) b (y (f 0)) := kray_of_two hGr W.x0 kf1 kf2 (differ_orth W.v0 W.uv) W.xu W.xv
    obtain ⟨M, m1, m2, m3, m4⟩ := next_axis hGL hL w2 kf0 (nc y hy _ _ fun e => lp.hs.1 (Or.inl ⟨0, e.symm⟩)) (hy.orth _ _ lp.axis.1 lp.axis.2)
    refine ⟨r, M, m1, m2, m3, fun v => ?_⟩
    by_cases hv : v ∈ sixSet f g
    · rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases i
      exacts [kray_mono m1 kf0, kray_mono m1 kf1, kray_mono m1 kf2, m4 _ (by simp), m4 _ (by simp), m4 _ (by simp)]
    · exact kray_mono (hL.trans m1) ((hK v).2 hv)
  · obtain ⟨δ, δ0, hδ⟩ := near_graph y
    -- lengths are bounded
    obtain ⟨R, R0, hR⟩ : ∃ R > 0, ∀ v, ‖y v‖ ≤ R := ⟨∑ v, ‖y v‖ + 1, by positivity, fun v =>
      (Finset.single_le_sum (f := fun v => ‖y v‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ v)).trans (le_add_of_nonneg_right zero_le_one)⟩
    have m0 : 0 < min ε δ := lt_min ε0 δ0
    obtain ⟨F', G₁, P', near, neF, -, kF, D, hD, D0, kG⟩ := H (min ε δ / R) (div_pos m0 R0)
    have A := put_assignment lp hy (scale_bases P'.bases (k := fun i => ‖y (f i)‖) (l := fun i => ‖y (g i)‖) (fun i => N _) (fun i => N _))
    have back : ∀ v (u : E), ‖y v‖ • u - y v = ‖y v‖ • (u - ‖y v‖⁻¹ • y v) := fun v u => by rw [smul_sub, smul_smul, mul_inv_cancel₀ (N v), one_smul]
    have sm : ∀ v (u : E), ‖u - ‖y v‖⁻¹ • y v‖ < min ε δ / R → ‖‖y v‖ • u - y v‖ < min ε δ := fun v u h => by
      rw [back, norm_smul, norm_norm]
      calc _ ≤ R * ‖u - ‖y v‖⁻¹ • y v‖ := mul_le_mul_of_nonneg_right (hR v) (norm_nonneg _)
        _ < R * (min ε δ / R) := mul_lt_mul_of_pos_left h R0
        _ = _ := by field_simp
    have close : ∀ v, ‖put y f g (fun i => ‖y (f i)‖ • F' i) (fun i => ‖y (g i)‖ • G₁ i) v - y v‖ < min ε δ := fun v => by
      by_cases hv : v ∈ sixSet f g
      · rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [put_f lp]; exact sm _ _ (near.1 i)
        · rw [put_g lp]; exact sm _ _ (near.2 i)
      · rw [put_out hv, sub_self, norm_zero]; exact m0
    refine ⟨_, A, fun e => neF (funext fun i => ?_), fun v hv => put_out hv _ _, fun v => (close v).trans_le (min_le_left _ _),
      hδ _ fun v => (close v).trans_le (min_le_right _ _), up hD D0 fun v => ?_⟩
    · have := congrFun e (f i)
      rw [put_f lp] at this
      rw [hF]; simp only
      nth_rw 2 [← this]
      rw [smul_smul, inv_mul_cancel₀ (N _), one_smul]
    · by_cases hv : v ∈ sixSet f g
      · rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [put_f lp, kray_smul (N _)]; exact kray_mono (le D) (kF i)
        · rw [put_g lp, kray_smul (N _)]; exact kG i
      · rw [put_out hv]; exact kray_mono (le D) ((hK v).2 hv)

end TwelveUnknown
