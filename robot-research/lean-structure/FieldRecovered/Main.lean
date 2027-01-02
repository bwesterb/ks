import FieldRecovered.Statement
import FieldRecovered.Special
import FieldRecovered.NoTurn
import InteriorChoice.Main

/-!
# When an interior removes the last square root (math-model 107k): main theorems

READ THIS.  No hypothesis: the field results of 064i and the second placement of 049d are theorems of `SignField`, `RealEmbeddings`, `EveryDeletion`.  Only the corollary for seven-ray classes
at thirteen bases uses 107j, and with it the run of 107j (`InteriorChoice.Run`).
-/

open scoped InnerProductSpace
open TriangleRules OneFailure

namespace FieldRecovered

variable {V : Type} {x y : V → E} {S : Set V} {F : Fin 3 → V}

/-- The coordinates of the unit vector on the ray `v`. -/
noncomputable def co (f : Fin 3 → E) (x : V → E) (v : V) (i : Fin 3) : ℝ := ⟪f i, x v⟫_ℝ / ‖x v‖

theorem dt_co {f : Fin 3 → E} (hf : Orthonormal ℝ f) (v w : V) : dt (co f x v) (co f x w) = ⟪x v, x w⟫_ℝ / (‖x v‖ * ‖x w‖) := by
  rw [SignField.dot (x := x) hf v w, Fin.sum_univ_three]
  simp only [dt, co, SignField.coord, div_mul_div_comm]
  ring

theorem cosSq_co {f : Fin 3 → E} (hf : Orthonormal ℝ f) (v w : V) : dt (co f x v) (co f x w) ^ 2 = CosineField.cosSq (x v) (x w) := by
  rw [dt_co hf, CosineField.cosSq, div_pow, mul_pow]

theorem sg_abs {d : ℝ} (h : d ^ 2 = 1) : |d| = 1 := by rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs, h, one_pow]

/-- The unit vectors along the base `F`. -/
theorem exists_axes (h0 : ∀ v, x v ≠ 0) (hF : ∀ i j, i ≠ j → ⟪x (F i), x (F j)⟫_ℝ = 0) : ∃ f : Fin 3 → E, Orthonormal ℝ f ∧ ∀ i, ∃ r : ℝ, r ≠ 0 ∧ x (F i) = r • f i := by
  have n : ∀ i, ‖x (F i)‖ ≠ 0 := fun i => norm_ne_zero_iff.2 (h0 _)
  refine ⟨fun i => (‖x (F i)‖)⁻¹ • x (F i), ⟨fun i => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (n i)], fun i j ij => ?_⟩, fun i => ⟨‖x (F i)‖, n i, by rw [smul_smul, mul_inv_cancel₀ (n i), one_smul]⟩⟩
  show ⟪_, _⟫_ℝ = 0
  rw [real_inner_smul_left, real_inner_smul_right, hF i j ij]; ring

theorem co_of {f : Fin 3 → E} (hf : Orthonormal ℝ f) {G : SimpleGraph V} (h0 : ∀ v, x v ≠ 0) (np : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (adj : ∀ v w, v ≠ w → (G.Adj v w ↔ ⟪x v, x w⟫_ℝ = 0))
    (ax : ∀ i, ∃ r : ℝ, r ≠ 0 ∧ x (F i) = r • f i) : Co G F (co f x) := by
  have n : ∀ v, ‖x v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (h0 v)
  refine ⟨fun v => by rw [dt_co hf, real_inner_self_eq_norm_mul_norm, div_self (mul_ne_zero (n v) (n v))], fun v w vw => ?_, fun v w vw r h => ?_, fun i j ij => ?_⟩
  · rw [dt_co hf, div_eq_zero_iff, or_iff_left (mul_ne_zero (n v) (n w))]; exact adj v w vw
  · refine np v w vw (r * ‖x w‖ / ‖x v‖) ?_
    -- equal coordinates
    have e : ∀ i, ⟪f i, x w - (r * ‖x w‖ / ‖x v‖) • x v⟫_ℝ = 0 := fun i => by
      have := h i
      simp only [co] at this
      have a1 := n v; have a2 := n w
      rw [inner_sub_right, real_inner_smul_right]
      field_simp at this ⊢
      linear_combination this
    have z := SignField.dot (x := fun _ : Unit => x w - (r * ‖x w‖ / ‖x v‖) • x v) hf () ()
    simp only [SignField.coord, e, mul_zero, Finset.sum_const_zero] at z
    exact sub_eq_zero.1 (inner_self_eq_zero.1 z)
  · obtain ⟨r, -, h⟩ := ax i
    show ⟪f j, x (F i)⟫_ℝ / _ = 0
    rw [h, real_inner_smul_right, hf.2 ij]; simp

/-- **Two placements**: if `K ≠ L` and there is an interior, then the second placement keeps the squared coordinates of all blockers, and does not differ from the first by an isometry. -/
theorem exists_second [Fintype V] (hc : OneCut.RayCritical x) (n : Fintype.card V ≤ 31) (h : IsOneFailure (orthGraph x) S F) (hr : SevenPairs.reached x S = Set.univ) (ex : (interiors x S F).Nonempty)
    (hF : CosineField.cosField x ≠ LinearRelations.partField x S) : ∃ (f : Fin 3 → E) (b : V → Fin 3 → ℝ), Orthonormal ℝ f ∧ (∀ i, ∃ r : ℝ, r ≠ 0 ∧ x (F i) = r • f i) ∧
      Two (orthGraph x) F S (co f x) b ∧ Kept S (co f x) b ∧ ¬Same S (co f x) b ∧ ints S (co f x) = interiors x S F := by
  have hx := hc.ks
  obtain ⟨y, hy, sq, -, mv⟩ := EveryDeletion.second_placement hx hr hF (SignField.field_of_alone hx h hr).2
  have ad : ∀ v w, v ≠ w → ((orthGraph x).Adj v w ↔ ⟪x v, x w⟫_ℝ = 0) := fun v w vw => by rw [orthGraph_adj]; exact ⟨fun k => k.2, fun k => ⟨vw, k⟩⟩
  have ad' : ∀ v w, v ≠ w → ((orthGraph x).Adj v w ↔ ⟪y v, y w⟫_ℝ = 0) := fun v w vw => (ad v w vw).trans (hy.orth v w).symm
  obtain ⟨f, hf, af⟩ := exists_axes (F := F) hx.ne_zero fun i j ij => (ad _ _ (h.base i j ij).ne).1 (h.base i j ij)
  obtain ⟨g, hg, ag⟩ := exists_axes (F := F) hy.ne_zero fun i j ij => (ad' _ _ (h.base i j ij).ne).1 (h.base i j ij)
  have two : ∀ i, ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ (orthGraph x).Adj (F i) s ∧ (orthGraph x).Adj (F i) t := fun i => by
    obtain ⟨s, hs, hs'⟩ := blockers_nonempty (square_of_ks hx) h (noColouring_of_ks hx) i
    by_contra k
    push Not at k
    refine hF (SignField.field_eq_of_single hx h hr (i := i) (s := s) fun a => ⟨fun ⟨ha, ha'⟩ => ?_, fun e => e ▸ ⟨hs, hs'⟩⟩)
    by_contra n; exact k a ha s hs n ha' hs'
  have T : Two (orthGraph x) F S (co f x) (co g y) := ⟨co_of hf hx.ne_zero hx.not_parallel ad af, co_of hg hy.ne_zero hy.not_parallel ad' ag, noColouring_of_ks hx, h,
    fun v hv w hw => by rw [cosSq_co hf, cosSq_co hg]; exact sq v hv w hw, two⟩
  have z0 : ∀ v i, co f x v i = 0 ↔ ⟪f i, x v⟫_ℝ = 0 := fun v i => by
    show _ / _ = _ ↔ _
    rw [div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.2 (hx.ne_zero v))]
  have zF : ∀ v i, ⟪x (F i), x v⟫_ℝ = 0 ↔ ⟪f i, x v⟫_ℝ = 0 := fun v i => by
    obtain ⟨r, r0, e⟩ := af i
    rw [e, real_inner_smul_left, mul_eq_zero, or_iff_right r0]
  have iI : ints S (co f x) = interiors x S F := by
    ext t; exact and_congr_right fun _ => forall_congr' fun i => not_congr ((z0 t i).trans (zF t i).symm)
  -- the two placements of `S` do not differ by an isometry
  have mov : ¬Same S (co f x) (co g y) := by
    rintro ⟨d, d2, hd⟩
    have sp : ∀ {e : Fin 3 → E}, Orthonormal ℝ e → ∃ b : OrthonormalBasis (Fin 3) ℝ E, ⇑b = e := fun {e} he => by
      obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin 3) ℝ E, ⇑b = e := ⟨basisOfLinearIndependentOfCardEqFinrank he.linearIndependent (by simp), by simp⟩
      exact ⟨b.toOrthonormalBasis (by rw [hb]; exact he), by rw [Module.Basis.coe_toOrthonormalBasis, hb]⟩
    have hg' : Orthonormal ℝ fun i => d i • g i := by
      refine ⟨fun i => by rw [norm_smul, hg.1 i, mul_one, Real.norm_eq_abs, sg_abs (d2 i)], fun i j ij => ?_⟩
      show ⟪_, _⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right, hg.2 ij]; ring
    obtain ⟨bf, hbf⟩ := sp hf; obtain ⟨bg, hbg⟩ := sp hg'
    refine mv ⟨bf.equiv bg (Equiv.refl _), fun s hs => ?_⟩
    obtain ⟨r, hr⟩ := hd s hs
    have ns := norm_ne_zero_iff.2 (hx.ne_zero s); have ns' := norm_ne_zero_iff.2 (hy.ne_zero s)
    have e : y s = (r * ‖y s‖ / ‖x s‖) • bf.equiv bg (Equiv.refl _) (x s) := by
      refine bg.repr.injective (PiLp.ext fun i => ?_)
      rw [map_smul, PiLp.smul_apply, bg.repr_apply_apply, bg.repr_apply_apply]
      have e1 : ⟪bg i, bf.equiv bg (Equiv.refl _) (x s)⟫_ℝ = ⟪bf i, x s⟫_ℝ := by
        rw [← (bf.equiv bg (Equiv.refl _)).inner_map_map (bf i) (x s), OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
      rw [e1, hbg, hbf, real_inner_smul_left, smul_eq_mul]
      have := hr i
      simp only [co] at this
      field_simp at this ⊢
      linear_combination (d i) * this + (r * ‖y s‖ * ⟪f i, x s⟫_ℝ) * d2 i
    refine ⟨_, fun k => hy.ne_zero s (by rw [e, k, zero_smul]), e⟩
  refine ⟨f, co g y, hf, af, T, ?_, mov, iI⟩
  by_contra K
  obtain ⟨p, p0, p1, half, D⟩ := exists_turn T K
  have used : ∀ v, ∃ p q, Base (orthGraph x) v p q := fun v => by
    obtain ⟨C, hC⟩ := AnyDeletion.exists_deletion hc v
    obtain ⟨p, q, r, hb, hp, hq, hr⟩ := noColouring_of_ks hx C hC.indep
    by_cases h1 : p = v
    · exact ⟨q, r, h1 ▸ hb⟩
    by_cases h2 : q = v
    · exact ⟨p, r, h2 ▸ ⟨hb.1.symm, hb.2.2, hb.2.1⟩⟩
    by_cases h3 : r = v
    · exact ⟨p, q, h3 ▸ ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩⟩
    rcases hC.met p q r hb h1 h2 h3 with k | k | k
    exacts [absurd k hp, absurd k hq, absurd k hr]
  have ex' : ∃ t ∈ S, ∀ i, co f x t i ≠ 0 := by rw [← iI] at ex; exact ex
  have rs : √p ^ 2 = p := Real.sq_sqrt p0.le
  have rt : √(1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  rcases lt_or_gt_of_ne half with l | l
  · exact no_turn T n used (Real.sqrt_pos.2 p0) (Real.sqrt_lt_sqrt p0.le (by linarith : p < 1 - p)) (by rw [rs, rt]; ring) (by rw [rs]; exact D) ex'
  · exact no_turn T.symm n used (Real.sqrt_pos.2 (by linarith : 0 < 1 - p)) (Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 - p < p)) (by rw [rs, rt]; ring) (by rw [rt]; exact D.symm T)
      (by obtain ⟨t, ht, k⟩ := ex'; exact ⟨t, ht, fun i z => k i ((T.zero ht i).1 z)⟩)

/-- **The theorem of 107k.** -/
theorem theorem107k : Theorem107k := by
  intro V _ x S F hc n h hr ex
  by_contra no
  push Not at no
  obtain ⟨hF, none⟩ := no
  have hx := hc.ks
  obtain ⟨f, b, hf, af, T, K, mov, iI⟩ := exists_second hc n h hr ex hF
  obtain ⟨c, e, e2, α, α', β, β', γ, γ', X⟩ := kept_case T K mov (by rw [iI]; exact ex)
  have en : ∀ i, e i ≠ 0 := fun i k => by have := e2 i; rw [k] at this; norm_num at this
  have iJ : ints S (fun v i => e i * co f x v (i + c)) = interiors x S F := by
    rw [← iI]; ext t
    refine and_congr_right fun _ => ⟨fun k i => ?_, fun k i => mul_ne_zero (en i) (k _)⟩
    have := k (i - c); simp only [sub_add_cancel] at this; exact right_ne_zero_of_mul this
  have on : ∀ {v : V} {q : Fin 3 → ℝ}, Ray (fun i => e i * co f x v (i + c)) q → On x (fun i => e i • f (i + c)) v q := fun {v q} ⟨r, r0, k⟩ => by
    have nv := norm_ne_zero_iff.2 (hx.ne_zero v)
    refine ⟨‖x v‖ * r, mul_ne_zero nv r0, fun i => ?_⟩
    have := k i
    simp only [co] at this
    rw [real_inner_smul_left, mul_assoc, ← this]
    field_simp
  obtain ⟨s, hs, s', hs', n0, r0, r0', a0⟩ := X.blk0
  obtain ⟨q, hq, q', hq', n1, r1, r1', a1⟩ := X.blk1
  obtain ⟨p, hp, p', hp', n2, r2, r2', a2⟩ := X.blk2
  refine none (fun i => e i • f (i + c)) α α' β β' γ γ' ⟨?_, ⟨c, fun i => ?_⟩, X.pos, X.neg, X.prod, X.rel, ⟨s, s', q, q', p, p', ?_, n0, n1, n2, on r0, on r0', on r1, on r1', on r2, on r2'⟩, fun t ht => ?_, by rw [← iJ]; exact X.number⟩
  · refine ⟨fun i => by rw [norm_smul, hf.1, mul_one, Real.norm_eq_abs, sg_abs (e2 i)], fun i j ij => ?_⟩
    show ⟪_, _⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right, hf.2 fun k => ij (add_right_cancel k)]; ring
  · obtain ⟨r, -, k⟩ := af (i + c)
    refine ⟨r * e i, ?_⟩
    rw [smul_smul, mul_assoc, ← pow_two, e2, mul_one]; exact k
  · ext t
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro ht
      by_cases k : ∀ i, e i * co f x t (i + c) ≠ 0
      · right; rw [← iJ]; exact ⟨ht, k⟩
      left
      push Not at k
      obtain ⟨i, k⟩ := k
      fin_cases i
      · rcases a0 t ht k with k | k <;> tauto
      · rcases a1 t ht k with k | k <;> tauto
      · rcases a2 t ht k with k | k <;> tauto
    · rintro ((rfl | rfl | rfl | rfl | rfl | rfl) | k)
      exacts [hs, hs', hq, hq', hp, hp', k.1]
  · rw [← iJ] at ht
    obtain ⟨b, b', c, h1, h2, h3⟩ := X.four t ht
    exact ⟨b, b', c, h1, h2, on h3⟩
section
variable [Fintype V] (hc : OneCut.RayCritical x) (n : Fintype.card V ≤ 31) (h : IsOneFailure (orthGraph x) S F) (hr : SevenPairs.reached x S = Set.univ) (ex : (interiors x S F).Nonempty)
include hc n h hr ex

/-- If `K ≠ L`, then `S` has six blockers and two to four interiors: eight to ten rays. -/
theorem eight_of_ne (hF : CosineField.cosField x ≠ LinearRelations.partField x S) : 8 ≤ S.ncard ∧ S.ncard ≤ 10 := by
  classical
  obtain ⟨f, α, α', β, β', γ, γ', X⟩ := (theorem107k V x S F hc n h hr ex).resolve_left hF
  obtain ⟨s, s', q, q', p, p', e, n0, n1, n2, r0, r0', r1, r1', r2, r2'⟩ := X.blockers
  have on : ∀ {v w : V} {a b : Fin 3 → ℝ}, On x f v a → On x f w b → ∀ i, a i = 0 → b i ≠ 0 → v ≠ w := by
    rintro v w a b ⟨r, r0, h⟩ ⟨t, t0, k⟩ i ai bi rfl
    exact mul_ne_zero t0 bi (by rw [← k, h, ai, mul_zero])
  have b0 : β ≠ 0 ∧ β' ≠ 0 := by constructor <;> rintro rfl <;> simpa using X.neg.1
  have g0 : γ ≠ 0 ∧ γ' ≠ 0 := by constructor <;> rintro rfl <;> simpa using X.neg.2
  have six : ({s, s', q, q', p, p'} : Finset V).card = 6 := by
    have o1 := on r0 r1 0 rfl b0.1; have o2 := on r0 r1' 0 rfl b0.2; have o3 := on r0' r1 0 rfl b0.1; have o4 := on r0' r1' 0 rfl b0.2
    have o5 := on r0 r2 0 rfl one_ne_zero; have o6 := on r0 r2' 0 rfl one_ne_zero; have o7 := on r0' r2 0 rfl one_ne_zero; have o8 := on r0' r2' 0 rfl one_ne_zero
    have o9 := on r1 r2 1 rfl g0.1; have o10 := on r1 r2' 1 rfl g0.2; have o11 := on r1' r2 1 rfl g0.1; have o12 := on r1' r2' 1 rfl g0.2
    repeat rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)]
    rw [Finset.card_singleton]
  have dj : Disjoint ({s, s', q, q', p, p'} : Set V) (interiors x S F) := by
    obtain ⟨c, hax⟩ := X.axes
    have z : ∀ {v : V} {a : Fin 3 → ℝ}, On x f v a → ∀ i, a i = 0 → v ∉ interiors x S F := by
      rintro v a ⟨r, -, h⟩ i ai ⟨-, k⟩
      obtain ⟨t, e⟩ := hax i
      exact k (i + c) (by rw [e, real_inner_smul_left, h, ai]; ring)
    rw [Set.disjoint_left]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [z r0 0 rfl, z r0' 0 rfl, z r1 1 rfl, z r1' 1 rfl, z r2 2 rfl, z r2' 2 rfl]
  have c : S.ncard = 6 + (interiors x S F).ncard := by
    conv_lhs => rw [e]
    rw [Set.ncard_union_eq dj (Set.toFinite _) (Set.toFinite _), ← six, ← Set.ncard_coe_finset]
    simp
  have := X.number; omega

/-- **One interior suffices when `|S| ≤ 7`.** -/
theorem recovered_of_seven (c : S.ncard ≤ 7) : CosineField.cosField x = LinearRelations.partField x S := by
  by_contra k; have := (eight_of_ne hc n h hr ex k).1; omega

/-- **A single interior suffices** (for any number of blockers). -/
theorem recovered_of_one (c : (interiors x S F).ncard = 1) : CosineField.cosField x = LinearRelations.partField x S := by
  rcases theorem107k V x S F hc n h hr ex with k | ⟨f, α, α', β, β', γ, γ', X⟩
  exacts [k, by have := X.number.1; omega]

/-- **A third blocker of one axis suffices.** -/
theorem recovered_of_three {i : Fin 3} {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : a ∈ blockers (orthGraph x) S (F i)) (hb : b ∈ blockers (orthGraph x) S (F i))
    (hc' : c ∈ blockers (orthGraph x) S (F i)) : CosineField.cosField x = LinearRelations.partField x S := by
  rcases theorem107k V x S F hc n h hr ex with k | ⟨f, α, α', β, β', γ, γ', X⟩
  · exact k
  exfalso
  obtain ⟨d, hax⟩ := X.axes
  obtain ⟨s, s', q, q', p, p', e, n0, n1, n2, r0, r0', r1, r1', r2, r2'⟩ := X.blockers
  have b0 : β ≠ 0 ∧ β' ≠ 0 := by constructor <;> rintro rfl <;> simpa using X.neg.1
  have g0 : γ ≠ 0 ∧ γ' ≠ 0 := by constructor <;> rintro rfl <;> simpa using X.neg.2
  have a0 : α ≠ 0 ∧ α' ≠ 0 := ⟨X.pos.1.ne', (X.pos.1.trans X.pos.2).ne'⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + d := ⟨i - d, (sub_add_cancel i d).symm⟩
  obtain ⟨t, ht⟩ := hax j
  have t0 : t ≠ 0 := fun k => hc.ks.ne_zero (F (j + d)) (by rw [ht, k, zero_smul])
  -- a blocker of the axis is one of two
  have key : ∀ v ∈ blockers (orthGraph x) S (F (j + d)), ⟪f j, x v⟫_ℝ = 0 := fun v hv => by
    have := hv.2; rw [orthGraph_adj, ht, real_inner_smul_left] at this
    exact (mul_eq_zero.1 this.2).resolve_left t0
  have no : ∀ {v : V} {q : Fin 3 → ℝ}, On x f v q → q j ≠ 0 → ⟪f j, x v⟫_ℝ ≠ 0 := fun ⟨r, r0, h⟩ hq => by rw [h]; exact mul_ne_zero r0 hq
  have al : ∀ v ∈ blockers (orthGraph x) S (F (j + d)), v = (![s, q, p] : Fin 3 → V) j ∨ v = (![s', q', p'] : Fin 3 → V) j := fun v hv => by
    have z := key v hv
    have m := hv.1
    rw [e] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl) | m
    · fin_cases j; exacts [Or.inl rfl, absurd z (no r0 one_ne_zero), absurd z (no r0 a0.1)]
    · fin_cases j; exacts [Or.inr rfl, absurd z (no r0' one_ne_zero), absurd z (no r0' a0.2)]
    · fin_cases j; exacts [absurd z (no r1 b0.1), Or.inl rfl, absurd z (no r1 one_ne_zero)]
    · fin_cases j; exacts [absurd z (no r1' b0.2), Or.inr rfl, absurd z (no r1' one_ne_zero)]
    · fin_cases j; exacts [absurd z (no r2 one_ne_zero), absurd z (no r2 g0.1), Or.inl rfl]
    · fin_cases j; exacts [absurd z (no r2' one_ne_zero), absurd z (no r2' g0.2), Or.inr rfl]
    · exact absurd (by rw [ht, real_inner_smul_left, z, mul_zero]) (m.2 (j + d))
  rcases al a ha with k | k <;> rcases al b hb with l | l <;> rcases al c hc' with r | r <;> first | exact ab (k.trans l.symm) | exact ac (k.trans r.symm) | exact bc (l.trans r.symm)

end

/-- **Seven rays at thirteen bases on 29 rays** (with the run of 107j): the field is recovered whenever the seven rays generate. -/
theorem thirteen [Fintype V] (R : InteriorChoice.Run) (hx : InteriorChoice.Family x) {S₀ F₀ : Finset V} (c : InteriorChoice.Choice x S₀ F₀) (hr : SevenPairs.reached x (S₀ : Set V) = Set.univ) :
    CosineField.cosField x = LinearRelations.partField x S₀ := by
  classical
  obtain ⟨s, hs, int⟩ := InteriorChoice.hasInterior R V x hx S₀ F₀ c
  have cl := SimpleGraph.mem_cliqueFinset_iff.1 c.base
  obtain ⟨p, q, r, pq, pr, qr, e⟩ := Finset.card_eq_three.1 cl.2
  have ad : ∀ {u v}, u ∈ F₀ → v ∈ F₀ → u ≠ v → (orthGraph x).Adj u v := fun hu hv k => cl.1 hu hv k
  have hp : p ∈ F₀ := by rw [e]; simp
  have hq : q ∈ F₀ := by rw [e]; simp
  have hr' : r ∈ F₀ := by rw [e]; simp
  have m : ∀ i, (![p, q, r] : Fin 3 → V) i ∈ F₀ := fun i => by fin_cases i; exacts [hp, hq, hr']
  refine recovered_of_seven (F := ![p, q, r]) hx.crit (by rw [hx.order]; norm_num) ⟨fun i j ij => ad (m i) (m j) fun k => ij ?_, fun v hv w hw => c.indep v hv w hw, fun i k => c.misses _ k (m i), fun a b d hb => ?_⟩ hr
    ⟨s, hs, fun i => int _ (m i)⟩ (by rw [Set.ncard_coe_finset, c.seven])
  · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd k pq | exact absurd k pr | exact absurd k qr | exact absurd k.symm pq | exact absurd k.symm pr | exact absurd k.symm qr
  · by_cases k : ({a, b, d} : Finset V) = F₀
    · right; right; right
      intro i
      have := m i; rw [← k] at this
      simpa using this
    · obtain ⟨v, hv, hv'⟩ := c.meets {a, b, d} (by rw [TwoThreefold.bases]; convert tri_of_adj hb.1 hb.2.1 hb.2.2) k
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl
      exacts [Or.inl hv, Or.inr (Or.inl hv), Or.inr (Or.inr (Or.inl hv))]

end FieldRecovered
