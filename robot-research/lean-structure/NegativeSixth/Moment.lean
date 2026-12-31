import NegativeSixth.Product

/-! # Section 1: the moment bound at every number of bases -/

open MeasureTheory
open scoped InnerProductSpace
open TriangleRules Classical

namespace NegativeSixth

open Turns hiding mates
open TwoAverages (marks)
open PatternRule (dir)
open Polygon (Frame)

/-! ### A cover with little overlap -/

theorem measurable_QW (a b c : E) (Y : Finset E) : MeasurableSet (QW a b c Y) := by
  have e : QW a b c Y = {p | 0 < ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ} ∩ ({p | ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} ∩ ({p | ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} ∩
      ⋃ y ∈ Y, {p | ⟪p, a⟫_ℝ ^ 2 < ⟪p, y⟫_ℝ ^ 2})) := by
    ext p; simp [QW]
  rw [e]
  refine (measurableSet_lt (by fun_prop) (by fun_prop)).inter ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter ?_))
  exact Finset.measurableSet_biUnion _ fun y _ => measurableSet_lt (by fun_prop) (by fun_prop)

/-- **Events that cover almost all directions**: the sum of their vectors is at most the overlap. -/
theorem cover {ι : Type*} (S : Finset ι) (W : ι → Set E) (mW : ∀ i, MeasurableSet (W i)) (h : ∀ᵐ p ∂dir, ∃ i ∈ S, p ∈ W i) :
    ‖∑ i ∈ S, VV (W i)‖ ≤ ∑ i ∈ S, dir.real (W i) - 1 := by
  let g : E → ℝ := fun p => ∑ i ∈ S, (W i).indicator (fun _ => (1 : ℝ)) p - 1
  have i1 : ∀ i, Integrable ((W i).indicator fun _ => (1 : ℝ)) dir := fun i => (integrable_const _).indicator (mW i)
  have ig : Integrable g dir := (integrable_finsetSum _ fun i _ => i1 i).sub (integrable_const _)
  have e0 : ∀ i, VV (W i) = ∫ p, (W i).indicator (fun _ => (1 : ℝ)) p • YY p ∂dir := by
    intro i
    unfold VV
    rw [← integral_indicator (mW i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ W i <;> simp [hp]
  have iY : ∀ i, Integrable (fun p => (W i).indicator (fun _ => (1 : ℝ)) p • YY p) dir := by
    intro i
    refine (integrable_YY.indicator (mW i)).congr (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ W i <;> simp [hp]
  have e1 : ∑ i ∈ S, VV (W i) = ∫ p, g p • YY p ∂dir := by
    simp only [g, sub_smul, one_smul, Finset.sum_smul]
    rw [integral_sub (integrable_finsetSum _ fun i _ => iY i) integrable_YY, mean_zero, sub_zero,
      integral_finsetSum _ fun i _ => iY i]
    exact Finset.sum_congr rfl fun i _ => e0 i
  have e2 : ∫ p, g p ∂dir = ∑ i ∈ S, dir.real (W i) - 1 := by
    simp only [g]
    rw [integral_sub (integrable_finsetSum _ fun i _ => i1 i) (integrable_const _), integral_finsetSum _ fun i _ => i1 i]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_indicator (mW i)]; simp
    · simp
  rw [e1, ← e2]
  refine norm_integral_le_of_norm_le ig ?_
  filter_upwards [h] with p hp
  obtain ⟨i, hi, hp⟩ := hp
  have g0 : 0 ≤ g p := by
    have := Finset.single_le_sum (f := fun i => (W i).indicator (fun _ => (1 : ℝ)) p)
      (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) p) hi
    simp only [Set.indicator_of_mem hp] at this
    simp only [g]; linarith
  rw [norm_smul, Real.norm_of_nonneg g0]
  exact mul_le_of_le_one_right g0 (YY_norm_le p)

/-! ### Every direction has an error -/

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The theorem of 044 with any set of rays: the rays outside the list are discarded. -/
theorem selection_any (hx : BowTies.IsRays x) (hT : Bases x T) (hG : GraphUncolourable (orthGraph x) T) (f : V → ℝ)
    (tie : ∀ v u : {v // v ∈ T.biUnion id}, (orthGraph x).Adj v.1 u.1 → f v ≠ f u) :
    ∃ A ∈ T, ∃ B ∈ T, ∃ a b, Disjoint A B ∧ TwoWinners.Winner f A a ∧ TwoWinners.Winner f B b ∧ (orthGraph x).Adj a b := by
  let S := {v // v ∈ T.biUnion id}
  let φ : S → V := Subtype.val
  have hφ : Function.Injective φ := Subtype.val_injective
  let rs : Finset V → Finset S := fun t => t.subtype (· ∈ T.biUnion id)
  have mrs : ∀ t (v : S), v ∈ rs t ↔ v.1 ∈ t := fun t v => Finset.mem_subtype
  have mem : ∀ {t v}, t ∈ T → v ∈ t → v ∈ T.biUnion id := fun ht hv => Finset.mem_biUnion.2 ⟨_, ht, hv⟩
  let G : SimpleGraph S := (orthGraph x).comap φ
  have ad : ∀ u v : S, G.Adj u v ↔ (orthGraph x).Adj u.1 v.1 := fun _ _ => Iff.rfl
  have cl : ∀ t ∈ T.image rs, t.Nonempty ∧ G.IsClique t := by
    intro t ht'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
    obtain ⟨⟨v, hv⟩, c⟩ := TwoAverages.clique hT t ht
    refine ⟨⟨⟨v, mem ht hv⟩, (mrs _ _).2 hv⟩, fun u hu w hw ne => ?_⟩
    exact c ((mrs _ _).1 hu) ((mrs _ _).1 hw) fun h => ne (hφ h)
  have sp : TwoWinners.Separate G (T.image rs) := by
    intro t ht' y hy a ha b hb h1 h2
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
    exact hφ (TwoWinners.separate_of_rays hx hT t ht y.1 (fun h => hy ((mrs _ _).2 h)) a.1 ((mrs _ _).1 ha) b.1 ((mrs _ _).1 hb) h1 h2)
  have un : GraphUncolourable G (T.image rs) := by
    intro c hc
    obtain ⟨t, ht, h⟩ := hG (φ '' c) (by
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩; exact hc v hv w hw)
    exact ⟨rs t, Finset.mem_image_of_mem _ ht, fun v hv hvc => h v.1 ((mrs _ _).1 hv) ⟨v, hvc, rfl⟩⟩
  obtain ⟨A', hA', B', hB', a, b, d, wa, wb, ab⟩ := TwoWinners.selection G (T.image rs) (fun v => f v.1) cl sp (fun v u h => tie v u h) un
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hA'
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hB'
  have win : ∀ {C : Finset V} {c : S}, C ∈ T → TwoWinners.Winner (fun v : S => f v.1) (rs C) c → TwoWinners.Winner f C c.1 := by
    intro C c hC h
    exact ⟨(mrs _ _).1 h.1, fun w hw ne => h.2 ⟨w, mem hC hw⟩ ((mrs _ _).2 hw) fun e => ne (congrArg Subtype.val e)⟩
  refine ⟨A, hA, B, hB, a.1, b.1, ?_, win hA wa, win hB wb, ab⟩
  rw [Finset.disjoint_left] at d ⊢
  intro v h1 h2
  exact d (a := ⟨v, mem hA h1⟩) ((mrs _ _).2 h1) ((mrs _ _).2 h2)

/-- "Only marks in that quarter can beat `x`." -/
theorem same_quarter {α β σ τ γ : ℝ} (h1 : σ ^ 2 + τ ^ 2 = 1) (a1 : α ^ 2 < γ ^ 2) (a2 : β ^ 2 < γ ^ 2)
    (h : γ ^ 2 < (α * σ + β * τ) ^ 2) : 0 < (α * β) * (σ * τ) := by
  by_contra hn
  have e : (α * σ + β * τ) ^ 2 = α ^ 2 * σ ^ 2 + β ^ 2 * τ ^ 2 + 2 * ((α * β) * (σ * τ)) := by ring
  nlinarith [mul_le_mul_of_nonneg_right a1.le (sq_nonneg σ), mul_le_mul_of_nonneg_right a2.le (sq_nonneg τ)]

theorem frame_of (h0 : ∀ v, x v ≠ 0) {A : Finset V} {b : Fin 3 → V} (hb : Lists x A b) (i : Fin 3) :
    Frame (nx x (b i)) (nx x (b (i + 1))) (nx x (b (i + 2))) :=
  ⟨nx_norm h0 _, nx_norm h0 _, nx_norm h0 _, nx_zero (hb.orth _ _ (by revert i; decide)), nx_zero (hb.orth _ _ (by revert i; decide)),
    nx_zero (hb.orth _ _ (by revert i; decide))⟩

theorem frame_neg {a b c : E} (h : Frame a b c) : Frame a b (-c) :=
  ⟨h.na, h.nb, by rw [norm_neg]; exact h.nc, h.ab, by rw [inner_neg_right, h.ac, neg_zero], by rw [inner_neg_right, h.bc, neg_zero]⟩

/-- The marks of `v` in the quarter of `b`, `c`. -/
noncomputable def YQ (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) (b c : E) : Finset E :=
  ((marks x T A v).image (nx x)).filter fun y => 0 < ⟪b, y⟫_ℝ * ⟪c, y⟫_ℝ

/-- The six quarters of a base. -/
noncomputable def QA (x : V → E) (T : Finset (Finset V)) (A : Finset V) (b : Fin 3 → V) (q : Fin 3 × Bool) : Set E :=
  let c := if q.2 then nx x (b (q.1 + 2)) else -nx x (b (q.1 + 2))
  QW (nx x (b q.1)) (nx x (b (q.1 + 1))) c (YQ x T A (b q.1) (nx x (b (q.1 + 1))) c)

/-- **Every direction has an error**, in one of the `6T` quarters. -/
theorem covered (hx : BowTies.IsRays x) (hT : Bases x T) (hG : GraphUncolourable (orthGraph x) T) (b : Finset V → Fin 3 → V)
    (hb : ∀ A ∈ T, Lists x A (b A)) : ∀ᵐ p ∂dir, ∃ i ∈ T ×ˢ (Finset.univ : Finset (Fin 3 × Bool)), p ∈ QA x T i.1 (b i.1) i.2 := by
  have h0 := hx.ne_zero
  have nz : ∀ᵐ p ∂dir, ∀ v : {v // v ∈ T.biUnion id}, ⟪p, nx x v.1⟫_ℝ ≠ 0 := by
    rw [ae_all_iff]; intro v
    have : nx x v.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [nx_norm h0]; norm_num)
    rw [ae_iff]; simpa using ThirtyFiveContacts.plane_null this
  filter_upwards [TwoAverages.no_ties (T := T) hx, nz] with p hp nz
  obtain ⟨A, hA, B, hB, a, y, d, wa, wb, ab⟩ := selection_any hx hT hG (fun v => ⟪p, nx x v⟫_ℝ ^ 2) hp
  have key : ∀ (A B : Finset V) (a y : V), A ∈ T → B ∈ T → Disjoint A B → TwoWinners.Winner (fun v => ⟪p, nx x v⟫_ℝ ^ 2) A a → y ∈ B →
      (orthGraph x).Adj a y → ⟪p, nx x a⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2 →
      ∃ i ∈ T ×ˢ (Finset.univ : Finset (Fin 3 × Bool)), p ∈ QA x T i.1 (b i.1) i.2 := by
    intro A B a y hA hB d wa hy ay lt
    have L := hb A hA
    obtain ⟨i, rfl⟩ := (L.mem _).1 wa.1
    have F := frame_of h0 L i
    have m1 : b A (i + 1) ∈ A := (L.mem _).2 ⟨_, rfl⟩
    have m2 : b A (i + 2) ∈ A := (L.mem _).2 ⟨_, rfl⟩
    have w1 := wa.2 _ m1 (L.inj.ne (PatternRule.i01 i))
    have w2 := wa.2 _ m2 (L.inj.ne (PatternRule.i02 i))
    have n1 := nz ⟨_, Finset.mem_biUnion.2 ⟨A, hA, m1⟩⟩
    have n2 := nz ⟨_, Finset.mem_biUnion.2 ⟨A, hA, m2⟩⟩
    have my : nx x y ∈ (marks x T A (b A i)).image (nx x) :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨B, hB, hy⟩, ay, B, hB, d, hy⟩)
    dsimp only at w1 w2 n1 n2
    have ex := ThirtyFiveContacts.frame_expand F (nx x y)
    have oy : ⟪nx x y, nx x (b A i)⟫_ℝ = 0 := by rw [real_inner_comm]; exact nx_zero ay.2
    rw [oy, zero_smul, zero_add] at ex
    have ny : ⟪nx x y, nx x (b A (i + 1))⟫_ℝ ^ 2 + ⟪nx x y, nx x (b A (i + 2))⟫_ℝ ^ 2 = 1 := by
      have := real_inner_self_eq_norm_sq (nx x y)
      rw [nx_norm h0] at this
      nth_rw 2 [ex] at this
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at this
      linarith
    have py : ⟪p, nx x y⟫_ℝ = ⟪p, nx x (b A (i + 1))⟫_ℝ * ⟪nx x y, nx x (b A (i + 1))⟫_ℝ +
        ⟪p, nx x (b A (i + 2))⟫_ℝ * ⟪nx x y, nx x (b A (i + 2))⟫_ℝ := by
      nth_rw 1 [ex]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
    rw [py] at lt
    have sq := same_quarter ny w1 w2 lt
    rw [← py] at lt
    rw [real_inner_comm (nx x (b A (i + 1))) (nx x y), real_inner_comm (nx x (b A (i + 2))) (nx x y)] at sq
    rcases lt_or_gt_of_ne (mul_ne_zero n1 n2) with s | s
    · refine ⟨(A, i, false), Finset.mem_product.2 ⟨hA, Finset.mem_univ _⟩, ?_⟩
      change p ∈ QW _ _ (-nx x (b A (i + 2))) _
      refine ⟨by rw [inner_neg_right]; linarith, w1, by rw [inner_neg_right, neg_sq]; exact w2, nx x y, Finset.mem_filter.2 ⟨my, ?_⟩, lt⟩
      change 0 < _ * ⟪-nx x (b A (i + 2)), nx x y⟫_ℝ
      rw [inner_neg_left]; nlinarith [neg_of_mul_pos_right sq s.le]
    · refine ⟨(A, i, true), Finset.mem_product.2 ⟨hA, Finset.mem_univ _⟩, ?_⟩
      change p ∈ QW _ _ (nx x (b A (i + 2))) _
      exact ⟨s, w1, w2, nx x y, Finset.mem_filter.2 ⟨my, (pos_iff_pos_of_mul_pos sq).1 s⟩, lt⟩
  have mA : a ∈ T.biUnion id := Finset.mem_biUnion.2 ⟨A, hA, wa.1⟩
  have mB : y ∈ T.biUnion id := Finset.mem_biUnion.2 ⟨B, hB, wb.1⟩
  rcases lt_or_gt_of_ne (hp ⟨_, mA⟩ ⟨_, mB⟩ ab) with l | l
  · exact key A B a y hA hB d wa wb.1 ab l
  · exact key B A y a hB hA d.symm wb wa.1 ab.symm l

/-! ### The bound -/

/-- **The moment bound**, for any constant `k` with the property (3). -/
theorem moment_of {P Q k : ℝ} (hQ : 0 ≤ Q) (hk : 0 ≤ k) (h2 : QuarterEstimate P Q)
    (h3 : ∀ a b c : E, Frame a b c → VV (QW a b c {bis b c}) + VV (QW a b (-c) {bis b (-c)}) + VV (QW b c a {bis c a})
      + VV (QW b c (-a) {bis c (-a)}) + VV (QW c a b {bis a b}) + VV (QW c a (-b) {bis a (-b)}) = k • UF a b c)
    (hx : BowTies.IsRays x) (hT : Bases x T) (hG : GraphUncolourable (orthGraph x) T) :
    k * √(EE x T) ≤ 6 * T.card * P + Q * (LL x T - 6 * T.card) - 1 := by
  have h0 := hx.ne_zero
  have ex : ∀ A : Finset V, ∃ b : Fin 3 → V, A ∈ T → Lists x A b := by
    intro A
    by_cases h : A ∈ T
    · obtain ⟨b, hb⟩ := exists_list (hT A h); exact ⟨b, fun _ => hb⟩
    · by_cases n : Nonempty V
      · exact ⟨fun _ => n.some, fun h' => absurd h' h⟩
      · obtain ⟨B, hB, -⟩ := hG ∅ (by simp)
        obtain ⟨v, -⟩ := (TwoAverages.clique hT B hB).1
        exact absurd ⟨v⟩ n
  choose b hb using ex
  have cv := cover (T ×ˢ (Finset.univ : Finset (Fin 3 × Bool))) (fun i => QA x T i.1 (b i.1) i.2)
    (fun i => measurable_QW _ _ _ _) (covered hx hT hG b hb)
  -- the vector and the numbers of one base
  let sg : Finset V → Fin 3 × Bool → E := fun A q => if q.2 then nx x (b A (q.1 + 2)) else -nx x (b A (q.1 + 2))
  let W0 : Finset V → Fin 3 × Bool → Set E := fun A q =>
    QW (nx x (b A q.1)) (nx x (b A (q.1 + 1))) (sg A q) {bis (nx x (b A (q.1 + 1))) (sg A q)}
  let n : Finset V → Fin 3 × Bool → ℕ := fun A q => (YQ x T A (b A q.1) (nx x (b A (q.1 + 1))) (sg A q)).card
  have one : ∀ A ∈ T, ∀ q, dir.real (QA x T A (b A) q) + ‖VV (QA x T A (b A) q) - VV (W0 A q)‖ ≤ P + Q * ((n A q : ℝ) - 1) := by
    intro A hA q
    refine h2 _ _ _ _ ?_ fun y hy => ?_
    · by_cases h : q.2
      · simp only [h, if_true]; exact frame_of h0 (hb A hA) _
      · simp only [h, if_false]; exact frame_neg (frame_of h0 (hb A hA) _)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h1
      exact ⟨nx_norm h0 _, nx_zero (Finset.mem_filter.1 hv).2.1.2, h2⟩
  have bU : ∀ A ∈ T, ∑ q, VV (W0 A q) = k • UB x A := by
    intro A hA
    have F := frame_of h0 (hb A hA) 0
    have h := h3 _ _ _ F
    have u : UB x A = UF (nx x (b A 0)) (nx x (b A (0 + 1))) (nx x (b A (0 + 2))) := by
      unfold UB UF
      have : ∑ v ∈ A, YY (x v) = ∑ i, YY (x (b A i)) := by
        have e : A = Finset.univ.map ⟨b A, (hb A hA).inj⟩ := by ext v; rw [(hb A hA).mem]; simp
        conv_lhs => rw [e]
        rw [Finset.sum_map]; rfl
      rw [this, Fin.sum_univ_three]; simp only [YY_nx h0]; rfl
    rw [u, ← h, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fintype.sum_bool, W0, sg, if_true, Bool.false_eq_true, if_false]
    simp only [zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl]
    abel
  have nM : ∀ A ∈ T, ∑ q, n A q ≤ ∑ v ∈ A, (marks x T A v).card := by
    intro A hA
    have : ∑ v ∈ A, (marks x T A v).card = ∑ i, (marks x T A (b A i)).card := by
      have e : A = Finset.univ.map ⟨b A, (hb A hA).inj⟩ := by ext v; rw [(hb A hA).mem]; simp
      conv_lhs => rw [e]
      rw [Finset.sum_map, ← e]; rfl
    rw [this, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Fintype.sum_bool]
    refine le_trans ?_ (Finset.card_image_le (s := marks x T A (b A i)) (f := nx x))
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    · rw [Finset.disjoint_left]
      intro y h1 h2
      have h1 := (Finset.mem_filter.1 h1).2
      have h2 := (Finset.mem_filter.1 h2).2
      simp only [sg, if_true, Bool.false_eq_true, if_false, inner_neg_left] at h1 h2
      linarith
  -- the sums
  have e1 : ∑ i ∈ T ×ˢ (Finset.univ : Finset (Fin 3 × Bool)), VV (W0 i.1 i.2) = k • ∑ A ∈ T, UB x A := by
    rw [Finset.sum_product, Finset.smul_sum]; exact Finset.sum_congr rfl bU
  have e2 : ‖∑ i ∈ T ×ˢ (Finset.univ : Finset (Fin 3 × Bool)), VV (W0 i.1 i.2)‖ = k * √(EE x T) := by
    rw [e1, norm_smul, Real.norm_of_nonneg hk, EE, Real.sqrt_sq (norm_nonneg _)]
  have e3 : ‖∑ i ∈ T ×ˢ (Finset.univ : Finset (Fin 3 × Bool)), VV (W0 i.1 i.2)‖ ≤
      ‖∑ i ∈ T ×ˢ (Finset.univ : Finset (Fin 3 × Bool)), VV (QA x T i.1 (b i.1) i.2)‖ +
        ∑ i ∈ T ×ˢ (Finset.univ : Finset (Fin 3 × Bool)), ‖VV (QA x T i.1 (b i.1) i.2) - VV (W0 i.1 i.2)‖ := by
    have t := norm_sum_le (T ×ˢ (Finset.univ : Finset (Fin 3 × Bool))) fun i => VV (QA x T i.1 (b i.1) i.2) - VV (W0 i.1 i.2)
    rw [Finset.sum_sub_distrib] at t
    have := norm_le_norm_add_norm_sub' (∑ i ∈ T ×ˢ (Finset.univ : Finset (Fin 3 × Bool)), VV (W0 i.1 i.2))
      (∑ i ∈ T ×ˢ (Finset.univ : Finset (Fin 3 × Bool)), VV (QA x T i.1 (b i.1) i.2))
    rw [norm_sub_rev] at this
    linarith
  have e4 := Finset.sum_le_sum fun (i : Finset V × Fin 3 × Bool) (hi : i ∈ T ×ˢ (Finset.univ : Finset (Fin 3 × Bool))) =>
    one i.1 (Finset.mem_product.1 hi).1 i.2
  have e5 : ∑ i ∈ T ×ˢ (Finset.univ : Finset (Fin 3 × Bool)), (P + Q * ((n i.1 i.2 : ℝ) - 1)) =
      6 * T.card * P + Q * ((∑ A ∈ T, ∑ q, n A q : ℕ) - 6 * T.card) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_product (f := fun i => (n i.1 i.2 : ℝ))]
    simp only [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast; ring
  have e6 : ((∑ A ∈ T, ∑ q, n A q : ℕ) : ℝ) ≤ LL x T := by exact_mod_cast Finset.sum_le_sum nM
  rw [Finset.sum_add_distrib, e5] at e4
  rw [← e2]
  nlinarith [mul_le_mul_of_nonneg_left e6 hQ]

end NegativeSixth
