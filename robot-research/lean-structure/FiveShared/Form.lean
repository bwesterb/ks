import FiveShared.Main
import OneFailure.Pairs
import EvenBases.Once
import IntegralRank.Components
import ParityBlocks.Statement

/-! # Few rays with many bases carry a quadratic form without trace (057zzbl, section 1) -/

open TriangleRules BowTies BalancedCuts
open scoped InnerProductSpace
open EvenBases (mult used EvenFamily OnePattern)
open ParityBlocks (Bases)
open ModularRank (rel Indep)

namespace FiveShared

/-! ### Independence over the real numbers -/

section
variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

/-- At most 26 rays carry no even family (057zzam), so their bases are independent over two elements, **hence over the real numbers**. -/
theorem real_indep (one : OnePattern) (hx : IsRays x) (hT : Bases x T) (n : (used T).card ≤ 26) : Indep ℝ T := by
  intro c hc t ht
  by_contra ct
  -- a rational relation
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ →ₗ[ℚ] ℚ, φ (c t) ≠ 0 := by
    by_contra k
    push Not at k
    exact ct ((Module.forall_dual_apply_eq_zero_iff ℚ (c t)).1 k)
  have r1 : ∀ v, ∑ s ∈ T.filter (fun s => v ∈ s), φ (c s) = 0 := fun v => by rw [← map_sum]; exact (congrArg φ (hc v)).trans (map_zero φ)
  -- a whole number relation
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) (T.image fun s => φ (c s))
  have m0 : ((m : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero m
  have hm' : ∀ s ∈ T, ∃ z : ℤ, (z : ℚ) = (m : ℤ) * φ (c s) := fun s hs => by
    obtain ⟨z, hz⟩ := hm _ (Finset.mem_image_of_mem _ hs)
    refine ⟨z, ?_⟩
    have := hz
    simpa [Algebra.smul_def] using this
  choose! z hz using hm'
  have r2 : ∀ v, ∑ s ∈ T.filter (fun s => v ∈ s), z s = 0 := fun v => by
    have : ((∑ s ∈ T.filter (fun s => v ∈ s), z s : ℤ) : ℚ) = 0 := by
      rw [Int.cast_sum, Finset.sum_congr rfl fun s hs => hz s (Finset.mem_filter.1 hs).1, ← Finset.mul_sum, r1, mul_zero]
    exact_mod_cast this
  have zt : z t ≠ 0 := fun k => by
    have := hz t ht
    rw [k, Int.cast_zero] at this
    exact (mul_ne_zero m0 hφ) this.symm
  -- without common factor
  obtain ⟨g, hg, g1⟩ := Finset.extract_gcd z ⟨t, ht⟩
  have d0 : T.gcd z ≠ 0 := fun k => zt (Finset.gcd_eq_zero_iff.1 k t ht)
  have r3 : ∀ v, ∑ s ∈ T.filter (fun s => v ∈ s), g s = 0 := fun v => by
    have := r2 v
    rw [Finset.sum_congr rfl fun s hs => hg s (Finset.mem_filter.1 hs).1, ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left d0
  -- the odd terms are an even family
  have ev : EvenFamily x (T.filter fun s => ¬Even (g s)) := by
    refine ⟨?_, fun s hs => hT s (Finset.mem_filter.1 hs).1, fun v => ?_⟩
    · by_contra k
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at k
      have : (2 : ℤ) ∣ T.gcd g := Finset.dvd_gcd fun s hs => even_iff_two_dvd.1 (not_not.1 (k hs))
      rw [g1] at this
      norm_num at this
    · have e2 := congrArg (Int.cast : ℤ → ZMod 2) (r3 v)
      rw [Int.cast_sum, Int.cast_zero, Finset.sum_congr rfl fun s _ => (show ((g s : ℤ) : ZMod 2) = if ¬Even (g s) then 1 else 0 from ?_)] at e2
      · rw [Finset.sum_boole] at e2
        have := (ZMod.natCast_eq_zero_iff_even).1 e2
        rwa [Finset.filter_filter, Finset.filter_congr fun s _ => and_comm, ← Finset.filter_filter] at this
      · by_cases k : Even (g s)
        · rw [if_neg (not_not.2 k)]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (even_iff_two_dvd.1 k)
        · rw [if_pos k]; exact (ZMod.intCast_eq_one_iff_odd).2 (Int.not_even_iff_odd.1 k)
  have le : (used (T.filter fun s => ¬Even (g s))).card ≤ (used T).card := Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _))
  obtain ⟨f, inj, e⟩ := one V x _ (real_of hx) ev (le.trans (n.trans (by norm_num))) (EvenBases.twiceThrough29 V x _ (real_of hx) ev (le.trans (n.trans (by norm_num))))
  have := EvenBases.card_used_pattern inj
  rw [← e] at this
  omega
end

/-! ### The forms -/

/-- The symmetric bilinear form with the coefficients `a` and trace zero. -/
def bil (a : Fin 5 → ℝ) (u v : E) : ℝ := a 0 * (u 0 * v 0 - u 2 * v 2) + a 1 * (u 1 * v 1 - u 2 * v 2) + a 2 * (u 0 * v 1 + u 1 * v 0) + a 3 * (u 0 * v 2 + u 2 * v 0) + a 4 * (u 1 * v 2 + u 2 * v 1)

/-- The vector with `bil a v u = ⟪v, vec a u⟫`. -/
noncomputable def vec (a : Fin 5 → ℝ) (u : E) : E := !₂[a 0 * u 0 + a 2 * u 1 + a 3 * u 2, a 1 * u 1 + a 2 * u 0 + a 4 * u 2, -(a 0 + a 1) * u 2 + a 3 * u 0 + a 4 * u 1]

theorem inner3 (u v : E) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

variable {a : Fin 5 → ℝ}

theorem bil_vec (u v : E) : bil a v u = ⟪v, vec a u⟫_ℝ := by
  rw [inner3]; simp only [bil, vec, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem bil_symm (u v : E) : bil a u v = bil a v u := by unfold bil; ring

/-- **The sum over a base is the trace**, zero. -/
theorem base_sum {u v w : E} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (uv : ⟪u, v⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0) (vw : ⟪v, w⟫_ℝ = 0) :
    bil a u u / ⟪u, u⟫_ℝ + bil a v v / ⟪v, v⟫_ℝ + bil a w w / ⟪w, w⟫_ℝ = 0 := by
  have P := OneFailure.parseval hu hv hw uv uw vw
  have l : ∀ (i : Fin 3) (z : E), ⟪(EuclideanSpace.single i 1 : E), z⟫_ℝ = z i := fun i z => by simp [EuclideanSpace.inner_single_left]
  have r : ∀ (i : Fin 3) (z : E), ⟪z, (EuclideanSpace.single i 1 : E)⟫_ℝ = z i := fun i z => by rw [real_inner_comm, l]
  have H : ∀ i j : Fin 3, (if i = j then (1 : ℝ) else 0) = u i * u j / ⟪u, u⟫_ℝ + v i * v j / ⟪v, v⟫_ℝ + w i * w j / ⟪w, w⟫_ℝ := fun i j => by
    have := P (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [l, l, l, l, r, r, r] at this
    rw [← this]
    simp [eq_comm]
  have h00 := H 0 0
  have h11 := H 1 1
  have h22 := H 2 2
  have h01 := H 0 1
  have h02 := H 0 2
  have h12 := H 1 2
  simp only [if_true, show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 2) = False by decide, if_false] at h00 h11 h22 h01 h02 h12
  unfold bil
  linear_combination a 0 * (h22 - h00) + a 1 * (h22 - h11) - 2 * a 2 * h01 - 2 * a 3 * h02 - 2 * a 4 * h12

/-- A form that is zero everywhere has coefficients zero. -/
theorem coeff_zero (h : ∀ v : E, bil a v v = 0) : a = 0 := by
  have h0 := h !₂[1, 0, 0]
  have h1 := h !₂[0, 1, 0]
  have h2 := h !₂[1, 1, 0]
  have h3 := h !₂[1, 0, 1]
  have h4 := h !₂[0, 1, 1]
  simp only [bil, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
  funext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;> linarith

/-- In the plane at right angles to `p`, with the right angle `e`, `f` in it, a vector at a right angle to `e` is a multiple of `f`. -/
theorem along {p e f g : E} (hp : p ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (pe : ⟪p, e⟫_ℝ = 0) (pf : ⟪p, f⟫_ℝ = 0) (ef : ⟪e, f⟫_ℝ = 0) (gp : ⟪g, p⟫_ℝ = 0) (ge : ⟪g, e⟫_ℝ = 0) : ∃ r : ℝ, g = r • f := by
  refine ⟨⟪g, f⟫_ℝ / ⟪f, f⟫_ℝ, ext_inner_right ℝ fun z => ?_⟩
  rw [OneFailure.parseval hp he hf pe pf ef g z, gp, ge, real_inner_smul_left]; ring

/-- **The linear factor**: a form that vanishes at the base `p`, `e`, `f` and at one more ray `g` of the plane of `e` and `f` is, up to a factor, the product of `⟪p, v⟫` and another linear form. -/
theorem factor {p e f g : E} (hp : p ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (pe : ⟪p, e⟫_ℝ = 0) (pf : ⟪p, f⟫_ℝ = 0) (ef : ⟪e, f⟫_ℝ = 0) (gp : ⟪g, p⟫_ℝ = 0) (ne : ∀ r : ℝ, g ≠ r • e) (nf : ∀ r : ℝ, g ≠ r • f)
    (qp : bil a p p = 0) (qe : bil a e e = 0) (qf : bil a f f = 0) (qg : bil a g g = 0) (v : E) : bil a v v = 2 * (⟪v, p⟫_ℝ / ⟪p, p⟫_ℝ) * ⟪v, vec a p⟫_ℝ := by
  have P := OneFailure.parseval hp he hf pe pf ef
  have X : ∀ v z : E, bil a v z = ⟪v, p⟫_ℝ / ⟪p, p⟫_ℝ * bil a p z + ⟪v, e⟫_ℝ / ⟪e, e⟫_ℝ * bil a e z + ⟪v, f⟫_ℝ / ⟪f, f⟫_ℝ * bil a f z := fun v z => by
    rw [bil_vec, P v (vec a z), ← bil_vec, ← bil_vec, ← bil_vec]; ring
  have e2 : ∀ v : E, bil a v v = 2 * (⟪v, p⟫_ℝ / ⟪p, p⟫_ℝ) * (⟪v, e⟫_ℝ / ⟪e, e⟫_ℝ * bil a e p + ⟪v, f⟫_ℝ / ⟪f, f⟫_ℝ * bil a f p) + 2 * (⟪v, e⟫_ℝ / ⟪e, e⟫_ℝ) * (⟪v, f⟫_ℝ / ⟪f, f⟫_ℝ) * bil a e f := fun v => by
    have h1 := X v p
    have h2 := X v e
    have h3 := X v f
    rw [X v v, bil_symm p v, bil_symm e v, bil_symm f v, h1, h2, h3, qp, qe, qf, bil_symm p e, bil_symm p f, bil_symm f e]; ring
  have ee : ⟪e, e⟫_ℝ ≠ 0 := inner_self_ne_zero.2 he
  have ff : ⟪f, f⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hf
  have ge : ⟪g, e⟫_ℝ ≠ 0 := fun k => (along hp he hf pe pf ef gp k).elim nf
  have gf : ⟪g, f⟫_ℝ ≠ 0 := fun k => (along hp hf he pf pe (by rwa [real_inner_comm]) gp k).elim ne
  have z : bil a e f = 0 := by
    have := e2 g
    rw [qg, gp, zero_div, mul_zero, zero_mul, zero_add] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero (div_ne_zero ge ee)) (div_ne_zero gf ff))
  rw [e2 v, z, ← bil_vec, X v p, qp]; ring

/-- **Three planes** of zeros through no common normal: the form is zero. -/
theorem three_planes {p q r l : E} {s : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (qp : ∀ t : ℝ, p ≠ t • q) (rp : ∀ t : ℝ, p ≠ t • r) (qr : ∀ t : ℝ, r ≠ t • q) (s0 : s ≠ 0)
    (F : ∀ v : E, bil a v v = s * ⟪v, p⟫_ℝ * ⟪v, l⟫_ℝ) (Q : ∀ v : E, ⟪v, q⟫_ℝ = 0 → bil a v v = 0) (R : ∀ v : E, ⟪v, r⟫_ℝ = 0 → bil a v v = 0) : a = 0 := by
  have key : ∀ q : E, q ≠ 0 → (∀ t : ℝ, p ≠ t • q) → (∀ v : E, ⟪v, q⟫_ℝ = 0 → bil a v v = 0) → ∃ t : ℝ, l = t • q := fun q hq n Q => by
    by_contra k
    push Not at k
    obtain ⟨w, wq, wl⟩ := IntegralRank.off hq k
    obtain ⟨u, uq, up⟩ := IntegralRank.off hq n
    have split : ∀ v : E, ⟪v, q⟫_ℝ = 0 → ⟪v, p⟫_ℝ ≠ 0 → ⟪v, l⟫_ℝ = 0 := fun v h1 h2 => by
      have := F v
      rw [Q v h1] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero s0 h2)
    have ul := split u uq up
    by_cases wp : ⟪w, p⟫_ℝ = 0
    · have := split (w + u) (by rw [inner_add_left, wq, uq, add_zero]) (by rwa [inner_add_left, wp, zero_add])
      rw [inner_add_left, ul, add_zero] at this
      exact wl this
    · exact wl (split w wq wp)
  obtain ⟨t, ht⟩ := key q hq qp Q
  obtain ⟨t', ht'⟩ := key r hr rp R
  refine coeff_zero fun v => ?_
  by_cases t0 : t' = 0
  · rw [F v, ht', t0, zero_smul, inner_zero_right, mul_zero]
  · refine absurd ?_ (qr (t'⁻¹ * t))
    rw [← smul_smul, ← ht, ht', smul_smul, inv_mul_cancel₀ t0, one_smul]

/-! ### The form of a set of rays with many bases -/

section
variable {V : Type} [DecidableEq V] {x : V → E} {R : Finset V} {T : Finset (Finset V)}

theorem base_of (hT : Bases x T) {t : Finset V} (ht : t ∈ T) : ∃ a b c, Base x a b c ∧ t = {a, b, c} := by
  obtain ⟨a, b, c, h1, h2, h3, e⟩ := SimpleGraph.is3Clique_iff.1 (hT t ht)
  exact ⟨a, b, c, ⟨h1.2, h2.2, h3.2⟩, e⟩

theorem base_at (hT : Bases x T) {t : Finset V} (ht : t ∈ T) {v : V} (hv : v ∈ t) : ∃ b c, Base x v b c ∧ t = {v, b, c} := by
  obtain ⟨a, b, c, h, rfl⟩ := base_of hT ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨b, c, h, rfl⟩
  · exact ⟨a, c, h.rot, Finset.insert_comm _ _ _⟩
  · exact ⟨a, b, h.swap.rot, by ext w; simp; tauto⟩

/-- Two bases with two common rays are equal. -/
theorem base_eq (hx : IsRays x) (hT : Bases x T) {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) {u v : V} (uv : u ≠ v) (us : u ∈ s) (vs : v ∈ s) (ut : u ∈ t) (vt : v ∈ t) : s = t := by
  have third : ∀ s ∈ T, u ∈ s → v ∈ s → ∃ w, Orth x w u ∧ Orth x w v ∧ s = {u, v, w} := fun s hs us vs => by
    obtain ⟨b, c, B, rfl⟩ := base_at hT hs us
    simp only [Finset.mem_insert, Finset.mem_singleton] at vs
    rcases vs with rfl | rfl | rfl
    · exact absurd rfl uv
    · exact ⟨c, orth_symm B.2.1, orth_symm B.2.2, rfl⟩
    · exact ⟨b, orth_symm B.1, B.2.2, by rw [Finset.pair_comm]⟩
  obtain ⟨w, w1, w2, rfl⟩ := third s hs us vs
  obtain ⟨w', w1', w2', rfl⟩ := third t ht ut vt
  rw [normal_unique hx uv w1 w2 w1' w2']

/-- **A nonzero form vanishes on all marks**, if there are at most four more marks than independent bases among them. -/
theorem exists_form (hx : IsRays x) (hT : Bases x T) (sub : ∀ t ∈ T, t ⊆ R) (ind : Indep ℝ T) (n : R.card ≤ T.card + 4) : ∃ a : Fin 5 → ℝ, a ≠ 0 ∧ ∀ v ∈ R, bil a (x v) (x v) = 0 := by
  let F : ((Fin 5 → ℝ) × (T → ℝ)) →ₗ[ℝ] (R → ℝ) :=
    { toFun := fun p v => bil p.1 (x v) (x v) / ⟪x v, x v⟫_ℝ + ∑ t : T, if v.1 ∈ t.1 then p.2 t else 0
      map_add' := fun p q => by
        funext v
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, bil]
        rw [show (∑ t : T, if v.1 ∈ t.1 then p.2 t + q.2 t else 0) = (∑ t : T, if v.1 ∈ t.1 then p.2 t else 0) + ∑ t : T, if v.1 ∈ t.1 then q.2 t else 0 by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp]
        ring
      map_smul' := fun r p => by
        funext v
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, bil, mul_add, Finset.mul_sum, mul_ite, mul_zero]
        ring }
  have big : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]; omega)
  obtain ⟨⟨a, c⟩, hk, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot big
  let g : R → ℝ := fun v => bil a (x v) (x v) / ⟪x v, x v⟫_ℝ
  let h : R → ℝ := fun v => ∑ t : T, if v.1 ∈ t.1 then c t else 0
  have gh : ∀ v, g v + h v = 0 := fun v => congrFun (LinearMap.mem_ker.1 hk) v
  -- the sum of `g` over a base is zero
  have g0 : ∀ t : T, ∑ v : R, (if v.1 ∈ t.1 then g v else 0) = 0 := fun t => by
    obtain ⟨p, q, r, B, e⟩ := base_of hT t.2
    have hp : p ∈ R := sub _ t.2 (by rw [e]; simp)
    have hq : q ∈ R := sub _ t.2 (by rw [e]; simp)
    have hr : r ∈ R := sub _ t.2 (by rw [e]; simp)
    have pq := hx.ne_of_orth B.1
    have pr := hx.ne_of_orth B.2.1
    have qr := hx.ne_of_orth B.2.2
    rw [← Finset.sum_filter, show (Finset.univ.filter fun v : R => v.1 ∈ t.1) = {⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩} by ext v; simp [e, Subtype.ext_iff],
      Finset.sum_insert (by simp [pq, pr]), Finset.sum_insert (by simp [qr]), Finset.sum_singleton, ← add_assoc]
    exact base_sum (hx.ne_zero p) (hx.ne_zero q) (hx.ne_zero r) B.1 B.2.1 B.2.2
  have gg : ∑ v, g v * h v = 0 := by
    simp only [h, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have := congrArg (c t * ·) (g0 t)
    simp only [Finset.mul_sum, mul_zero] at this
    exact (Finset.sum_congr rfl fun v _ => by split_ifs <;> ring).trans this
  have sq : ∑ v, g v * g v = 0 := by
    have : ∑ v, g v * (g v + h v) = 0 := Finset.sum_eq_zero fun v _ => by rw [gh, mul_zero]
    simp only [mul_add, Finset.sum_add_distrib, gg, add_zero] at this
    exact this
  have gz : ∀ v, g v = 0 := fun v => mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_self_nonneg _).1 sq v (Finset.mem_univ v))
  have hz : ∀ v, h v = 0 := fun v => by have := gh v; rwa [gz, zero_add] at this
  refine ⟨a, fun a0 => ne ?_, fun v hv => ?_⟩
  · refine Prod.ext a0 (funext fun t => ?_)
    have := ind (fun s => if hs : s ∈ T then c ⟨s, hs⟩ else 0) (fun v => ?_) t.1 t.2
    · simpa using this
    · by_cases hv : v ∈ R
      · have := hz ⟨v, hv⟩
        simp only [h] at this
        rw [rel, Finset.sum_filter, ← Finset.sum_coe_sort T]
        exact (Finset.sum_congr rfl fun t _ => by simp).trans this
      · exact Finset.sum_eq_zero fun s hs => absurd (sub s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2) hv
  · exact (div_eq_zero_iff.1 (gz ⟨v, hv⟩)).resolve_right (inner_self_ne_zero.2 (hx.ne_zero v))

/-- **At most two marks are in several bases.** -/
theorem two_multiple (hx : IsRays x) (hT : Bases x T) (sub : ∀ t ∈ T, t ⊆ R) {a : Fin 5 → ℝ} (a0 : a ≠ 0) (ha : ∀ v ∈ R, bil a (x v) (x v) = 0) : (R.filter fun v => 2 ≤ mult T v).card ≤ 2 := by
  by_contra k
  obtain ⟨p, q, r, hp, hq, hr, pq, pr, qr⟩ := Finset.two_lt_card_iff.1 (not_le.1 k)
  have fac : ∀ p, p ∈ R.filter (fun v => 2 ≤ mult T v) → ∀ v : E, bil a v v = 2 * (⟪v, x p⟫_ℝ / ⟪x p, x p⟫_ℝ) * ⟪v, vec a (x p)⟫_ℝ := fun p hp => by
    obtain ⟨-, hp⟩ := Finset.mem_filter.1 hp
    obtain ⟨s, hs, t, ht, st⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le one_lt_two hp)
    obtain ⟨hs, ps⟩ := Finset.mem_filter.1 hs
    obtain ⟨ht, pt⟩ := Finset.mem_filter.1 ht
    obtain ⟨e, f, B, rfl⟩ := base_at hT hs ps
    obtain ⟨g, g', B', rfl⟩ := base_at hT ht pt
    have pg := hx.ne_of_orth B'.1
    have ge : e ≠ g := fun k => st (base_eq hx hT hs ht pg ps (by simp [k]) pt (by simp))
    have gf : f ≠ g := fun k => st (base_eq hx hT hs ht pg ps (by simp [k]) pt (by simp))
    exact factor (hx.ne_zero p) (hx.ne_zero e) (hx.ne_zero f) B.1 B.2.1 B.2.2 (orth_symm B'.1) (hx.not_parallel _ _ ge) (hx.not_parallel _ _ gf) (ha p (sub _ hs ps))
      (ha e (sub _ hs (by simp))) (ha f (sub _ hs (by simp))) (ha g (sub _ ht (by simp)))
  have pp : ⟪x p, x p⟫_ℝ ≠ 0 := inner_self_ne_zero.2 (hx.ne_zero p)
  refine a0 (three_planes (s := 2 / ⟪x p, x p⟫_ℝ) (l := vec a (x p)) (hx.ne_zero p) (hx.ne_zero q) (hx.ne_zero r) (hx.not_parallel _ _ pq.symm) (hx.not_parallel _ _ pr.symm) (hx.not_parallel _ _ qr) (div_ne_zero two_ne_zero pp)
    (fun v => by rw [fac p hp v]; ring) (fun v o => by rw [fac q hq v, o]; ring) fun v o => by rw [fac r hr v, o]; ring)

/-- **`r ≥ 2 t + 1`.** -/
theorem twice_le (one : OnePattern) (hx : IsRays x) (hT : Bases x T) (sub : ∀ t ∈ T, t ⊆ R) (ne : T.Nonempty) (n : R.card ≤ T.card + 4) (n26 : R.card ≤ 26) : 2 * T.card + 1 ≤ R.card := by
  have us : used T ⊆ R := Finset.biUnion_subset.2 sub
  obtain ⟨a, a0, ha⟩ := exists_form hx hT sub (real_indep one hx hT ((Finset.card_le_card us).trans n26)) n
  have D2 := two_multiple hx hT sub a0 ha
  have pos := Finset.card_pos.2 ne
  have tot : ∑ v ∈ R, mult T v = 3 * T.card := by
    simp only [mult, Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun t ht => (?_ : _ = 3), Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (sub t ht)]
    exact (hT t ht).card_eq
  have up : ∑ v ∈ R, mult T v ≤ R.card + ∑ v ∈ R.filter (fun v => 2 ≤ mult T v), (mult T v - 1) := by
    rw [Finset.sum_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by split_ifs <;> omega
  have le : ∀ v, mult T v ≤ T.card := fun v => Finset.card_filter_le _ _
  generalize eD : R.filter (fun v => 2 ≤ mult T v) = D at D2 up
  have exc : ∑ v ∈ D, (mult T v - 1) ≤ T.card - 1 := by
    rcases Nat.lt_or_ge D.card 2 with h | h
    · rcases Nat.lt_or_ge D.card 1 with h | h'
      · have D0 : D = ∅ := Finset.card_eq_zero.1 (by omega)
        rw [D0, Finset.sum_empty]; omega
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (by omega : D.card = 1)
        rw [Finset.sum_singleton]; have := le p; omega
    · obtain ⟨p, q, pq, rfl⟩ := Finset.card_eq_two.1 (by omega : D.card = 2)
      have h1 : 2 ≤ mult T p := (Finset.mem_filter.1 (eD.symm ▸ Finset.mem_insert_self p {q} : p ∈ R.filter (fun v => 2 ≤ mult T v))).2
      have h2 : 2 ≤ mult T q := (Finset.mem_filter.1 (eD.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q) : q ∈ R.filter (fun v => 2 ≤ mult T v))).2
      rw [Finset.sum_pair pq]
      have i1 : ((T.filter fun t => p ∈ t) ∩ T.filter fun t => q ∈ t).card ≤ 1 := Finset.card_le_one.2 fun s hs t ht => by
        simp only [Finset.mem_inter, Finset.mem_filter] at hs ht
        exact base_eq hx hT hs.1.1 ht.1.1 pq hs.1.2 hs.2.2 ht.1.2 ht.2.2
      have i2 := Finset.card_union_add_card_inter (T.filter fun t => p ∈ t) (T.filter fun t => q ∈ t)
      have i3 : ((T.filter fun t => p ∈ t) ∪ T.filter fun t => q ∈ t).card ≤ T.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      change _ = mult T p + mult T q at i2
      omega
  omega
end

end FiveShared
