import ManyInOneCap.Rows

/-!
# From the variance to the table, generic poles, and the counting argument for prescribed zeros and ones

`prescribe`: any set `Z` of entries to be zero and any further rays `v k` to be one, as long as the numbers fit.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands OverlapIslands
open StarBases (sh c45 cap un norm_un)

namespace ManyInOneCap

/-! ### The table -/

/-- Contradiction of the two bounds. -/
lemma many_of_row {W m k : ℕ} {lo up : ℝ} (h : Row W m k lo up) (hlu : up ≤ lo) : Many W (m + 1) := by
  intro ι _ x hx hW
  by_contra hn
  push Not at hn
  -- a sublist of exactly `W` entries
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := W) (by rwa [Finset.card_univ])
  let y : {i // i ∈ S} → E := fun i => x i
  have hc : ∀ p, p ≠ 0 → count y p ≤ m := by
    intro p hp
    have h1 := hn (un p) (norm_un hp)
    rw [count_un_left x hp] at h1
    refine le_trans ?_ (Nat.lt_succ_iff.1 h1)
    unfold count
    exact Finset.card_le_card_of_injOn (fun i => i.1) (fun i hi => by
      have := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩)) fun i _ j _ e => Subtype.ext e
  obtain ⟨h1, h2⟩ := h y (fun i => hx i) (by rw [Fintype.card_coe, hS])
  have := (h2 hc).2
  have : up / 10 ^ 6 ≤ lo / 10 ^ 6 := div_le_div_of_nonneg_right hlu (by norm_num)
  linarith

theorem table : Table := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := rows
  exact ⟨many_of_row h1 (by norm_num), many_of_row h2 (by norm_num), many_of_row h3 (by norm_num), many_of_row h4 (by norm_num),
    many_of_row h5 (by norm_num), many_of_row h6 (by norm_num), many_of_row h7 (by norm_num)⟩

/-- `Near` for unit vectors. -/
lemma near_iff {p v : E} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) : StarBases.Near p v ↔ 1 / √2 < |⟪p, v⟫_ℝ| := by
  rw [StarBases.near_unit hv, hp, ← sq_lt_sq₀ (a := 1 / √2) (by positivity) (abs_nonneg _), sq_abs, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

theorem thirtyFour : ThirtyFour := by
  intro x hx
  have x0 : ∀ i, x i ≠ 0 := fun i h => by have := hx i; rw [h] at this; simp at this
  obtain ⟨p, hp, h⟩ := table.2.2.1 x x0 (by simp)
  refine ⟨p, _, hp, h, fun i hi => (near_iff hp (hx i)).1 (Finset.mem_filter.1 hi).2, fun i hi j hj => ?_⟩
  exact StarBases.near_not_orth (x0 i) (x0 j) (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2

/-! ### Generic poles -/

lemma circle_null {v : E} (hv : v ≠ 0) : TenBases.ballMeasure {p : E | p ≠ 0 ∧ OnCircle p v} = 0 := by
  have hu := norm_un hv
  have sub : {p : E | p ≠ 0 ∧ OnCircle p v} ⊆ ht (un v) ⁻¹' {c45} := by
    rintro p ⟨hp, h⟩
    show ht (un v) p = c45
    have n0 := norm_ne_zero_iff.2 hv
    have p0 := norm_ne_zero_iff.2 hp
    have h : 2 * ⟪p, v⟫_ℝ ^ 2 = ‖p‖ ^ 2 * ‖v‖ ^ 2 := h
    have e : ht (un v) p ^ 2 = c45 ^ 2 := by
      rw [ht_sq, StarBases.c45_sq]
      simp only [un, inner_smul_right]
      field_simp; linarith
    exact (sq_eq_sq₀ (ht_nonneg _ _) (by linarith [StarBases.c45_gt])).1 e
  refine measure_mono_null sub ?_
  rw [← Measure.map_apply (ht_meas _) (measurableSet_singleton _), law hu, Measure.smul_apply, smul_eq_mul]
  have : (volume.restrict (Ioc (0:ℝ) 1)) {c45} = 0 := le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
  rw [this, mul_zero]

/-- **A small move** of the pole keeps all strict selections and leaves finitely many circles. -/
lemma move {ι κ : Type} [Fintype ι] [Finite κ] (x : ι → E) (z : κ → E) (hz : ∀ k, z k ≠ 0) {p : E} (hp : p ≠ 0) :
    ∃ q, ‖q‖ = 1 ∧ (∀ i, StarBases.Near p (x i) → StarBases.Near q (x i)) ∧ ∀ k, ¬OnCircle q (z k) := by
  let U : Set E := (⋂ i ∈ {i | StarBases.Near p (x i)}, {q | StarBases.Near q (x i)}) ∩ {q | q ≠ 0}
  have hU : IsOpen U := by
    refine IsOpen.inter (Set.toFinite _ |>.isOpen_biInter fun i _ => ?_) isOpen_ne
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have n0 := norm_pos_iff.2 hp
  let p' : E := (‖p‖⁻¹ / 2) • p
  have r0 : ‖p‖⁻¹ / 2 ≠ 0 := by positivity
  have hp' : p' ∈ U ∩ Metric.ball 0 1 := by
    refine ⟨⟨?_, smul_ne_zero r0 hp⟩, ?_⟩
    · exact mem_iInter₂.2 fun i hi => (near_smul_left r0).2 hi
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp; norm_num
  have pos : 0 < TenBases.ballMeasure U := by
    unfold TenBases.ballMeasure
    rw [Measure.restrict_apply hU.measurableSet]
    exact (hU.inter Metric.isOpen_ball).measure_pos _ ⟨p', hp'⟩
  have null : TenBases.ballMeasure (⋃ k, {p : E | p ≠ 0 ∧ OnCircle p (z k)}) = 0 :=
    measure_iUnion_null fun k => circle_null (hz k)
  obtain ⟨q, hq, hn⟩ : ∃ q ∈ U, q ∉ ⋃ k, {p : E | p ≠ 0 ∧ OnCircle p (z k)} := by
    by_contra h; push Not at h
    exact pos.ne' (measure_mono_null h null)
  have q0 : q ≠ 0 := hq.2
  refine ⟨un q, norm_un q0, fun i hi => (near_un_left q0).2 (mem_iInter₂.1 hq.1 i hi), fun k hk => hn (mem_iUnion.2 ⟨k, q0, ?_⟩)⟩
  have m0 := norm_ne_zero_iff.2 q0
  unfold OnCircle un at hk
  rw [inner_smul_left, norm_smul, norm_inv, norm_norm, conj_trivial] at hk
  unfold OnCircle
  field_simp at hk; linarith

/-! ### Counting -/

variable {T : ℕ} {b : Fin T → Fin 3 → E}

/-- **A cap hits a base at most once.** -/
lemma once (hb : IsBases b) {p : E} {j : Fin T} {i i' : Fin 3} (h : StarBases.Near p (b j i)) (h' : StarBases.Near p (b j i')) :
    i = i' := by
  by_contra hne
  exact StarBases.near_not_orth (hb.ne_zero j i) (hb.ne_zero j i') h h' (hb.orth j i i' hne)

/-- The number of bases hit is the number of entries in the cap. -/
lemma hits_eq (hb : IsBases b) (p : E) : hits b p = count (fun e : Fin T × Fin 3 => b e.1 e.2) p := by
  unfold hits count
  symm
  refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun e he f hf h => ?_) fun j hj => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e.2, (Finset.mem_filter.1 he).2⟩
  · have h1 := (Finset.mem_filter.1 he).2
    have h2 := (Finset.mem_filter.1 hf).2
    refine Prod.ext h (once hb (j := e.1) h1 ?_)
    rw [show e.1 = f.1 from h]; exact h2
  · obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hj).2
    exact ⟨(j, i), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩

lemma hits_le (p : E) : hits b p ≤ T := (Finset.card_filter_le _ _).trans (by simp)

/-- **Prescribed zeros and ones, general form.**  `T` bases; every cap hits at most `h` of them; `Z` a set of entries to be zero,
`v` a list of rays (from anywhere) to be one.  If the `3T - |Z| + |κ|` other entries are enough for `r ≥ h + |κ|` in one cap,
some cap hits exactly `h` bases, contains no entry of `Z` and all `v k`; its pole is generic. -/
theorem prescribe {W r h : ℕ} (hM : Many W r) (hb : IsBases b) (hh : ∀ p, p ≠ 0 → hits b p ≤ h) (Z : Finset (Fin T × Fin 3))
    {κ : Type} [Fintype κ] (v : κ → E) (hv : ∀ k, v k ≠ 0) (hW : W + Z.card ≤ 3 * T + Fintype.card κ)
    (hr : h + Fintype.card κ ≤ r) {n : ℕ} (z : Fin n → E) (hz : ∀ k, z k ≠ 0) :
    ∃ p, Generic b z p ∧ hits b p = h ∧ (∀ e ∈ Z, ¬StarBases.Near p (b e.1 e.2)) ∧ ∀ k, StarBases.Near p (v k) := by
  let ι := {e : Fin T × Fin 3 // e ∈ Zᶜ} ⊕ κ
  let x : ι → E := Sum.elim (fun e => b e.1.1 e.1.2) v
  have hx : ∀ i, x i ≠ 0 := by rintro (e | k); exacts [hb.ne_zero _ _, hv k]
  have card : W ≤ Fintype.card ι := by
    rw [Fintype.card_sum, Fintype.card_coe, Finset.card_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨p0, n0, h0⟩ := hM x hx card
  obtain ⟨p, hp, h1, h2⟩ := move x (Sum.elim (fun e : Fin T × Fin 3 => b e.1 e.2) z)
    (by rintro (e | k); exacts [hb.ne_zero _ _, hz k]) (p := p0) (by rintro rfl; simp at n0)
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have h3 : r ≤ count x p := h0.trans (Finset.card_le_card fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 i (Finset.mem_filter.1 hi).2⟩)
  -- the count splits
  have s1 : count x p = ((Zᶜ).filter fun e => StarBases.Near p (b e.1 e.2)).card + (Finset.univ.filter fun k => StarBases.Near p (v k)).card := by
    unfold count
    simp only [Finset.card_filter]
    rw [Fintype.sum_sum_type]
    congr 1
    exact Finset.sum_coe_sort Zᶜ fun e => if StarBases.Near p (b e.1 e.2) then 1 else 0
  have s2 : hits b p = (Z.filter fun e => StarBases.Near p (b e.1 e.2)).card + ((Zᶜ).filter fun e => StarBases.Near p (b e.1 e.2)).card := by
    rw [hits_eq hb]; unfold count
    simp only [Finset.card_filter]
    exact (Finset.sum_add_sum_compl Z _).symm
  have s3 : (Finset.univ.filter fun k => StarBases.Near p (v k)).card ≤ Fintype.card κ := Finset.card_filter_le _ _
  have s4 := hh p hp0
  have z0 : (Z.filter fun e => StarBases.Near p (b e.1 e.2)).card = 0 := by omega
  have k0 : (Finset.univ.filter fun k => StarBases.Near p (v k)).card = (Finset.univ : Finset κ).card := by rw [Finset.card_univ]; omega
  refine ⟨p, ⟨hp, fun j i => h2 (Sum.inl (j, i)), fun k => h2 (Sum.inr k)⟩, by omega, fun e he hn => ?_, fun k => ?_⟩
  · exact Finset.notMem_empty e (Finset.card_eq_zero.1 z0 ▸ Finset.mem_filter.2 ⟨he, hn⟩)
  · exact Finset.card_filter_eq_iff.1 k0 k (Finset.mem_univ k)

/-- No prescription. -/
lemma many_hits {W r : ℕ} (hM : Many W r) (hb : IsBases b) (hW : W ≤ 3 * T) : ∃ p, ‖p‖ = 1 ∧ r ≤ hits b p := by
  obtain ⟨p, hp, h⟩ := hM (fun e : Fin T × Fin 3 => b e.1 e.2) (fun e => hb.ne_zero _ _) (by simp; omega)
  exact ⟨p, hp, by rwa [hits_eq hb]⟩

end ManyInOneCap
