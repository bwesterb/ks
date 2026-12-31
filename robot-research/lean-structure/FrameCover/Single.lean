import FrameCover.Count

/-! # The labels of a frame in an uncolourable system; the single gap (062, sections 1 and 2; also used for 062b) -/

open scoped InnerProductSpace
open TriangleRules

namespace FrameCover

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {e : Fin 3 → E}

/-! ### The span of three bases -/

lemma sq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s2_gt : 1.414 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma s2_lt : √2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma sin_δ : Real.sin δ = (√2 - 1) / 2 := by
  have := s2_gt; have := s2_lt
  exact Real.sin_arcsin (by linarith) (by linarith)

lemma δ_pos : 0 < δ := Real.arcsin_pos.2 (by have := s2_gt; linarith)
lemma δ_le : δ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _

/-- Two vectors in an arc of length `δ`: the sine of their angle. -/
lemma arc_pair {f g w w' : E} (nf : ‖f‖ = 1) (ng : ‖g‖ = 1) (fg : ⟪f, g⟫_ℝ = 0) (hw : w ≠ 0) (hw' : w' ≠ 0) {a a' s s' : ℝ}
    (ha : a ∈ Set.Icc 0 δ) (ha' : a' ∈ Set.Icc 0 δ) (e1 : w = s • (Real.cos a • f + Real.sin a • g))
    (e2 : w' = s' • (Real.cos a' • f + Real.sin a' • g)) : 1 - ⟪nz w, nz w'⟫_ℝ ^ 2 ≤ ((√2 - 1) / 2) ^ 2 := by
  have gf : ⟪g, f⟫_ℝ = 0 := by rw [real_inner_comm]; exact fg
  have ff : ⟪f, f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nf]; norm_num
  have gg : ⟪g, g⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ng]; norm_num
  have ip : ∀ a a' s s' : ℝ, ⟪s • (Real.cos a • f + Real.sin a • g), s' • (Real.cos a' • f + Real.sin a' • g)⟫_ℝ =
      s * s' * Real.cos (a - a') := by
    intro a a' s s'
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, fg, gf, ff, gg, Real.cos_sub]
    ring
  have n1 : ‖w‖ ^ 2 = s ^ 2 := by rw [← real_inner_self_eq_norm_sq, e1, ip]; simp [sq]
  have n2 : ‖w'‖ ^ 2 = s' ^ 2 := by rw [← real_inner_self_eq_norm_sq, e2, ip]; simp [sq]
  have p1 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have p2 : 0 < ‖w'‖ := norm_pos_iff.2 hw'
  have q : ⟪nz w, nz w'⟫_ℝ ^ 2 = Real.cos (a - a') ^ 2 := by
    unfold nz
    rw [real_inner_smul_left, real_inner_smul_right]
    have : ⟪w, w'⟫_ℝ ^ 2 = ‖w‖ ^ 2 * ‖w'‖ ^ 2 * Real.cos (a - a') ^ 2 := by rw [n1, n2, e1, e2, ip]; ring
    have r : (‖w‖⁻¹ * (‖w'‖⁻¹ * ⟪w, w'⟫_ℝ)) ^ 2 = (‖w‖⁻¹) ^ 2 * (‖w'‖⁻¹) ^ 2 * ⟪w, w'⟫_ℝ ^ 2 := by ring
    rw [r, this]; field_simp
  rw [q, ← Real.sin_sq, ← sin_δ, ← sq_abs (Real.sin (a - a'))]
  have b1 : |a - a'| ≤ δ := abs_le.2 ⟨by linarith [ha.1, ha'.2], by linarith [ha.2, ha'.1]⟩
  have b2 : |Real.sin (a - a')| ≤ Real.sin δ := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (b1.trans (δ_le.trans (by linarith [Real.pi_pos])))]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg (a - a'), Real.pi_pos]) δ_le b1
  exact pow_le_pow_left₀ (abs_nonneg _) b2 2

lemma no_sides : ∀ a : Fin 3 → Fin 3, (∀ i, a i ≠ i) → (∀ i i' k, i ≠ i' → k ≠ i → k ≠ i' → a i = k → a i' = k) → False := by
  decide +kernel

open Classical

/-- **The span.**  For each label `i` a base through `v` whose two other rays have (weakly) the two other labels, and all coordinates of
`v` greater than `√2-1`: the bases through `v` span more than `δ`. -/
theorem star_span (he : Orthonormal ℝ e) {v : V} {m : Fin 3 → Fin 3 → V} (hm : ∀ i, Tri fun j => x (m i j))
    (hT : ∀ i, Finset.univ.image (m i) ∈ T) (hv : ∀ i, m i i = v) (hl : ∀ i j, j ≠ i → 1 / 2 ≤ ab e (x (m i j)) j ^ 2)
    (h : ∀ i, √2 - 1 < ab e (x v) i) : ¬SpanLe x T v δ := by
  rintro ⟨f, g, nf, ng, fg, fv, gv, hB⟩
  have h1 : ∀ i, ∃ j, j ≠ i ∧ ∃ a ∈ Set.Icc 0 δ, ∃ s : ℝ, x (m i j) = s • (Real.cos a • f + Real.sin a • g) := by
    intro i
    obtain ⟨w, hw, a, ha, s, es⟩ := hB _ (Finset.mem_filter.2 ⟨hT i, Finset.mem_image.2 ⟨i, Finset.mem_univ _, hv i⟩⟩)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    refine ⟨j, ?_, a, ha, s, es⟩
    rintro rfl
    have nv := (hm j).ne j
    simp only [hv j] at nv es
    have : ⟪x v, x v⟫_ℝ = 0 := by
      nth_rw 1 [es]
      rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, fv, gv]; simp
    exact nv (inner_self_eq_zero.1 this)
  choose a a1 α hα s hs using h1
  refine no_sides a a1 fun i i' k ii ki ki' q => ?_
  by_contra n
  -- `z' = m i' k` is the mate outside the arc
  have d : D3 i' k (a i') := ⟨ki'.symm, (a1 i').symm, fun h => n h.symm⟩
  obtain ⟨σ, s0, s1, s2⟩ := perm_of (i := 0) (j := 1) (k := 2) (by unfold D3; decide) d
  have tr : Tri fun j => x (m i' (σ j)) := ⟨fun j => (hm i').ne _, fun j l jl => (hm i').orth _ _ (σ.injective.ne jl)⟩
  have w0 : x (m i k) ≠ 0 := (hm i).ne k
  have wv : ⟪x (m i k), x v⟫_ℝ = 0 := by have := (hm i).orth k i ki; simpa only [hv i] using this
  have sl := same_label he tr (y' := x (m i k)) w0 (by simp only [s0, hv]; exact wv) k (by simp only [s1]; exact hl i' k ki') (hl i k ki)
  have f1 := inner_sum tr.on (nz (x (m i k))) (nz (x (m i k)))
  rw [real_inner_self_eq_norm_sq, nz_norm w0] at f1
  simp only [s0, s1, s2, hv] at f1 sl
  rw [nz_orth wv] at f1
  have hsi := hs i
  rw [q] at hsi
  have ap := arc_pair nf ng fg w0 ((hm i').ne (a i')) (hα i) (hα i') hsi (hs i')
  rw [real_inner_comm] at sl
  have hvk := h k
  have t1 := s2_gt; have t2 := s2_lt; have t3 := sq2
  have b1 : |⟪nz (x (m i k)), nz (x (m i' k))⟫_ℝ| ≤ (√2 - 1) / 2 :=
    abs_le_of_sq_le_sq (by nlinarith) (by linarith)
  have b0 := abs_nonneg ⟪nz (x (m i k)), nz (x (m i' k))⟫_ℝ
  have p1 : 1 - ab e (x v) k ^ 2 < 2 * (√2 - 1) := by nlinarith
  nlinarith

/-- **A base off the three planes.**  A base `v, y, z` that misses the label `k` of the smallest coordinate of `v`, with `y`, `z` strictly
labelled and `v` a gap without a zero coordinate, has no ray in a coordinate plane. -/
theorem star_planes (he : Orthonormal ℝ e) {y : Fin 3 → E} (h : Tri y) {k : Fin 3} (hl : ∀ j, j ≠ k → Label e (y j) j)
    (hg : Gp (ab e (y k))) (h0 : ∀ i, 0 < ab e (y k) i) (hk : ∀ i, ab e (y k) k ≤ ab e (y k) i) (j i : Fin 3) :
    ⟪y j, e i⟫_ℝ ≠ 0 := by
  intro hz
  have z : ab e (y j) i ^ 2 = 0 := by rw [ab_sq, hz]; simp
  by_cases jk : j = k
  · subst jk; have := h0 i; nlinarith
  obtain ⟨l, d⟩ := ex_D3' jk
  have c := col_sum he h d i
  have gi := hg i
  have ll := hl l d.2.2.symm
  have lj := hl j jk
  unfold Label at ll lj
  have il : i = l := by
    by_contra n
    obtain ⟨q, d'⟩ := ex_D3' n
    have := row_sum he (h.ne l) d'
    have := sq_nonneg (ab e (y l) q)
    linarith
  subst il
  have r := row_sum he (h.ne j) d
  have o := inner_sum he (nz (y j)) (nz (y k))
  rw [nz_orth (h.orth j k jk), ← d.sum fun i => ⟪nz (y j), e i⟫_ℝ * ⟪nz (y k), e i⟫_ℝ] at o
  have z' : ⟪nz (y j), e i⟫_ℝ = 0 := by unfold nz; rw [real_inner_smul_left, hz, mul_zero]
  have k0 := h0 k
  have kj := hk j
  have kk : ab e (y k) k ^ 2 ≤ ab e (y k) j ^ 2 := pow_le_pow_left₀ k0.le kj 2
  have k0' : 0 < ab e (y k) k ^ 2 := by positivity
  rw [z'] at o
  simp only [ab_nz_sq] at *
  have : ⟪nz (y j), e j⟫_ℝ ^ 2 * ⟪nz (y k), e j⟫_ℝ ^ 2 = ⟪nz (y j), e k⟫_ℝ ^ 2 * ⟪nz (y k), e k⟫_ℝ ^ 2 := by
    have : ⟪nz (y j), e j⟫_ℝ * ⟪nz (y k), e j⟫_ℝ = -(⟪nz (y j), e k⟫_ℝ * ⟪nz (y k), e k⟫_ℝ) := by linarith
    rw [← mul_pow, ← mul_pow, this]; ring
  nlinarith

/-! ### The labelling from a selection -/

/-- The labels: 0 for the selected rays, 1 and 2 by dominance. -/
noncomputable def lb (x : V → E) (S : Finset V) (e : Fin 3 → E) (v : V) : Option (Fin 3) :=
  if v ∈ S then some 0 else if Label e (x v) 1 then some 1 else if Label e (x v) 2 then some 2 else none

lemma ht_ab (x : V → E) (e : Fin 3 → E) (v : V) : ht x (e 0) v = ab e (x v) 0 := rfl

variable {S : Finset V}

lemma lb_weak (hS : Selection x T (e 0) S) {v : V} {i : Fin 3} (h : lb x S e v = some i) : 1 / 2 ≤ ab e (x v) i ^ 2 := by
  unfold lb at h
  split_ifs at h with h1 h2 h3 <;> cases h
  · exact hS.far v h1
  · exact h2.le
  · exact h3.le

lemma lb_none {v : V} : lb x S e v = none ↔ v ∉ S ∧ ¬Label e (x v) 1 ∧ ¬Label e (x v) 2 := by
  unfold lb; split_ifs <;> simp_all

lemma lb_label {v : V} {i : Fin 3} (hi : i ≠ 0) (h : lb x S e v = some i) : Label e (x v) i := by
  unfold lb at h
  split_ifs at h with h1 h2 h3 <;> cases h
  · exact absurd rfl hi
  · exact h2
  · exact h3

/-- Orthogonal rays: the two squares sum to at most 1. -/
lemma pair_le (he : Orthonormal ℝ e) {u w : E} (hu : u ≠ 0) (hw : w ≠ 0) (o : ⟪u, w⟫_ℝ = 0) (i : Fin 3) :
    ab e u i ^ 2 + ab e w i ^ 2 ≤ 1 := by
  have := StarBases.bessel_two (nz u) (nz w) (nz_norm hu) (nz_norm hw) (nz_orth o) (e i)
  rw [he.1 i, real_inner_comm, real_inner_comm (nz w)] at this
  rw [ab_nz_sq, ab_nz_sq]; simpa using this

theorem lab_of (hU : Islands.Uncolourable x T) (he : Orthonormal ℝ e) (hS : Selection x T (e 0) S) : Lab T (lb x S e) := by
  have ind : ∀ i, ∀ v w, lb x S e v = some i → lb x S e w = some i → ¬(orthGraph x).Adj v w := by
    intro i v w h1 h2 a
    by_cases hi : i = 0
    · subst hi
      have m : ∀ v, lb x S e v = some 0 → v ∈ S := by
        intro v h; by_contra n; unfold lb at h; rw [if_neg n] at h
        split_ifs at h <;> simp at h
      exact hS.indep v (m v h1) w (m w h2) a
    · have := pair_le he (hU.ne_zero v) (hU.ne_zero w) a.2 i
      have := lb_label hi h1; have := lb_label hi h2; unfold Label at *; linarith
  refine ⟨fun t ht => (hU.triples t ht).card_eq, fun t ht v hv w hw i h1 h2 => ?_, fun i => ?_⟩
  · by_contra n; exact ind i v w h1 h2 ((hU.triples t ht).isClique hv hw n)
  · obtain ⟨t, ht, k⟩ := hU.uncol {v | lb x S e v = some i} fun v hv w hw => ind i v w hv hw
    exact ⟨t, ht, fun v hv => k v hv⟩

lemma tri_of (hU : Islands.Uncolourable x T) {t : Finset V} (ht : t ∈ T) {m : Fin 3 → V} (hi : Function.Injective m)
    (hm : ∀ j, m j ∈ t) : Tri fun j => x (m j) :=
  ⟨fun j => hU.ne_zero _, fun j k jk => ((hU.triples t ht).isClique (hm j) (hm k) (hi.ne jk)).2⟩

/-- **A single gap**, for any selection: the weak inequalities (4), and the span if all coordinates exceed `√2-1`. -/
theorem single_weak (hU : Islands.Uncolourable x T) (he : Orthonormal ℝ e) (hS : Selection x T (e 0) S) {v : V}
    (g : gaps T (lb x S e) = {v}) : (∀ i, OneW (ab e (x v)) i) ∧ ((∀ i, √2 - 1 < ab e (x v) i) → ¬SpanLe x T v δ) := by
  have L := lab_of hU he hS
  have st : ∀ i, ∃ m : Fin 3 → V, Function.Injective m ∧ Finset.univ.image m ∈ T ∧ m i = v ∧ ∀ j, j ≠ i → lb x S e (m j) = some j := by
    intro i
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (L.Mi_pos i)
    obtain ⟨m, h1, h2, h3, h4⟩ := L.star g ht
    exact ⟨m, h1, h2 ▸ (Finset.mem_filter.1 ht).1, h3, h4⟩
  choose m m1 m2 m3 m4 using st
  have tr : ∀ i, Tri fun j => x (m i j) := fun i => tri_of hU (m2 i) (m1 i) fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  refine ⟨fun i => ?_, fun h => star_span he tr m2 m3 (fun i j ji => lb_weak hS (m4 i j ji)) h⟩
  obtain ⟨j, k, d⟩ := ex_D3 i
  have := (det_step he (tr i) d d (lb_weak hS (m4 i j d.1.symm)) (lb_weak hS (m4 i k d.2.1.symm))).1
  simpa only [m3 i] using this

/-! ### 062 -/

/-- In a generic frame the rays with label 0 are an admissible selection. -/
noncomputable def sel0 (x : V → E) (T : Finset (Finset V)) (e : Fin 3 → E) : Finset V := {v ∈ rays T | Label e (x v) 0}

lemma sel0_ok (hU : Islands.Uncolourable x T) (he : Orthonormal ℝ e) : Selection x T (e 0) (sel0 x T e) := by
  refine ⟨Finset.filter_subset _ _, fun u hu w hw a => ?_, fun u hu h => Finset.mem_filter.2 ⟨hu, h⟩, fun u hu => (Finset.mem_filter.1 hu).2.le⟩
  have := pair_le he (hU.ne_zero u) (hU.ne_zero w) a.2 0
  have := (Finset.mem_filter.1 hu).2; have := (Finset.mem_filter.1 hw).2; unfold Label at *; linarith

lemma lb0_none (hg : Generic x T e) {v : V} (hv : v ∈ rays T) : lb x (sel0 x T e) e v = none ↔ Gp (ab e (x v)) := by
  rw [lb_none, sel0, Finset.mem_filter]
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    refine lt_of_le_of_ne ?_ (hg v hv i)
    fin_cases i
    · exact not_lt.1 fun h => h0 ⟨hv, h⟩
    · exact not_lt.1 h1
    · exact not_lt.1 h2
  · intro h; exact ⟨fun q => (h 0).not_gt q.2, (h 1).not_gt, (h 2).not_gt⟩

lemma lb0_some {v : V} (hv : v ∈ rays T) {i : Fin 3} (h : lb x (sel0 x T e) e v = some i) : Label e (x v) i := by
  by_cases hi : i = 0
  · subst hi
    unfold lb at h
    split_ifs at h with h1 <;> first | exact (Finset.mem_filter.1 h1).2 | simp at h
  · exact lb_label hi h

/-- **062, theorem, item 1.** -/
theorem three_labels (hU : Islands.Uncolourable x T) (he : Orthonormal ℝ e) (hg : Generic x T e) :
    ∃ (w : Fin 3 → V) (B : Fin 3 → Finset V), (∀ i, B i ∈ T ∧ w i ∈ B i ∧ (∀ u ∈ B i, ¬Label e (x u) i) ∧ Gp (ab e (x (w i))) ∧
      One (ab e (x (w i))) i ∧ √2 - 1 < ab e (x (w i)) i) ∧ Function.Injective fun i => (w i, B i) := by
  have L := lab_of hU he (sel0_ok hU he)
  have H : ∀ t : Finset V, ∃ f : Fin 3 → V, t ∈ T → Function.Injective f ∧ ∀ i, f i ∈ t ∧ (Label e (x (f i)) i ∨
      (∀ u ∈ t, ¬Label e (x u) i) ∧ Gp (ab e (x (f i))) ∧ One (ab e (x (f i))) i) := by
    intro t
    by_cases ht : t ∈ T
    swap
    · obtain ⟨t', ht'⟩ := L.miss 0
      obtain ⟨u, -⟩ := Finset.card_pos.1 (by rw [L.three t' ht'.1]; norm_num : 0 < t'.card)
      exact ⟨fun _ => u, fun h => absurd h ht⟩
    let q := (Finset.equivFinOfCardEq (L.three t ht)).symm
    have qi : Function.Injective fun j => (q j : V) := fun a b h => q.injective (Subtype.ext h)
    have tr := tri_of hU ht qi fun j => (q j).2
    obtain ⟨σ, hσ⟩ := matching he tr fun a i => hg _ (mem_rays.2 ⟨t, ht, (q a).2⟩) i
    refine ⟨fun i => q (σ i), fun _ => ⟨qi.comp σ.injective, fun i => ⟨(q (σ i)).2, (hσ i).imp_right fun k => ⟨fun u hu => ?_, k.2⟩⟩⟩⟩
    have := k.1 (q.symm ⟨u, hu⟩); simpa using this
  choose f hf using H
  have ms : ∀ i, ∃ t ∈ T, ∀ u ∈ t, ¬Label e (x u) i := by
    intro i
    obtain ⟨t, ht, k⟩ := hU.uncol {v | Label e (x v) i} (fun v hv w hw a => by
      have := pair_le he (hU.ne_zero v) (hU.ne_zero w) a.2 i
      have hv : Label e (x v) i := hv
      have hw : Label e (x w) i := hw
      unfold Label at *; linarith)
    exact ⟨t, ht, k⟩
  choose B hB hm using ms
  refine ⟨fun i => f (B i) i, B, fun i => ?_, fun i j h => ?_⟩
  · obtain ⟨m, k⟩ := (hf _ (hB i)).2 i
    obtain ⟨-, k2, k3⟩ := k.resolve_left (hm i _ m)
    obtain ⟨j, l, d⟩ := ex_D3 i
    exact ⟨hB i, m, hm i, k2, k3, one_low k2 d (ab_nonneg _ _ _) (row_sum he (hU.ne_zero _) d) k3⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [← h2] at h1
    exact (hf _ (hB i)).1 h1

/-- **062, theorem, item 2.** -/
theorem single_gap (hU : Islands.Uncolourable x T) (he : Orthonormal ℝ e) (hg : Generic x T e) {v : V}
    (h1 : ∀ u ∈ rays T, Gp (ab e (x u)) → u = v) :
    3 ≤ r T v ∧ (∀ i, One (ab e (x v)) i) ∧ ¬SpanLe x T v δ ∧
      ∀ k, (∀ i, ab e (x v) k ≤ ab e (x v) i) → ∃ t ∈ T, v ∈ t ∧ (∀ u ∈ t, ¬Label e (x u) k) ∧ ∀ u ∈ t, ∀ i, ⟪x u, e i⟫_ℝ ≠ 0 := by
  have hS := sel0_ok (T := T) hU he
  have L := lab_of hU he hS
  have g : gaps T (lb x (sel0 x T e) e) = {v} := by
    obtain ⟨w, hw⟩ := L.gaps_ne
    have a : ∀ u ∈ gaps T (lb x (sel0 x T e) e), u = v := fun u hu => by
      obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
      exact h1 u u1 ((lb0_none hg u1).1 u2)
    ext u; rw [Finset.mem_singleton]
    exact ⟨a u, fun q => by rw [q, ← a w hw]; exact hw⟩
  have hv : v ∈ rays T ∧ lb x (sel0 x T e) e v = none := Finset.mem_filter.1 (g ▸ Finset.mem_singleton_self v : v ∈ gaps T _)
  have gv := (lb0_none hg hv.1).1 hv.2
  have st : ∀ i, ∃ m : Fin 3 → V, Function.Injective m ∧ Finset.univ.image m ∈ T ∧ m i = v ∧ ∀ j, j ≠ i → Label e (x (m j)) j := by
    intro i
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (L.Mi_pos i)
    obtain ⟨m, h1, h2, h3, h4⟩ := L.star g ht
    have tT := (Finset.mem_filter.1 ht).1
    exact ⟨m, h1, h2 ▸ tT, h3, fun j ji => lb0_some (mem_rays.2 ⟨t, tT, h2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) (h4 j ji)⟩
  choose m m1 m2 m3 m4 using st
  have tr : ∀ i, Tri fun j => x (m i j) := fun i => tri_of hU (m2 i) (m1 i) fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  have o : ∀ i, One (ab e (x v)) i := by
    intro i
    obtain ⟨j, k, d⟩ := ex_D3 i
    have := (det_step he (tr i) d d (m4 i j d.1.symm).le (m4 i k d.2.1.symm).le).2 (m4 i j d.1.symm) (m4 i k d.2.1.symm)
    simpa only [m3 i] using this
  have low : ∀ i, √2 - 1 < ab e (x v) i := fun i => by
    obtain ⟨j, k, d⟩ := ex_D3 i
    exact one_low gv d (ab_nonneg _ _ _) (row_sum he (hU.ne_zero _) d) (o i)
  have M0 := (L.one g).1
  have := L.Mi_pos 0
  refine ⟨by omega, o, (single_weak hU he hS g).2 low, fun k hk => ⟨_, m2 k, Finset.mem_image.2 ⟨k, Finset.mem_univ _, m3 k⟩, ?_, ?_⟩⟩
  · intro u hu q
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    by_cases jk : j = k
    · subst jk; rw [m3 j] at q; exact (gv j).not_gt q
    · obtain ⟨l, d⟩ := ex_D3' jk
      have := row_sum he (hU.ne_zero (m k j)) d
      have := m4 k j jk; have := sq_nonneg (ab e (x (m k j)) l); unfold Label at *; linarith
  · intro u hu i
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    have p : ∀ i, 0 < ab e (x v) i := fun i => by have := low i; have := s2_gt; linarith
    exact star_planes he (tr k) (k := k) (fun j jk => m4 k j jk) (by simpa only [m3 k] using gv) (by simpa only [m3 k] using p)
      (by simpa only [m3 k] using hk) j i

end FrameCover
