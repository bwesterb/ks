import SeparatedIslands.Arc
import SeparatedIslands.Distance

/-! # 038e, section 2: the diameter of an island -/

open scoped InnerProductSpace Topology
open Classical TriangleRules OneMistake TouchingIslands MeasureTheory
open FrameRings (lineAngle SameLine IsAxes)
open Real (arccos arcsin sin cos tan arctan pi)

namespace SeparatedIslands

/-! ### Axes as an orthonormal basis -/

/-- Three axes, made unit vectors, are an orthonormal basis. -/
theorem axes_basis {f : Fin 3 → E} (hf : IsAxes f) : ∃ e : OrthonormalBasis (Fin 3) ℝ E, ∀ i, e i = StarBases.un (f i) := by
  have on : Orthonormal ℝ fun i => StarBases.un (f i) :=
    ⟨fun i => StarBases.norm_un (hf.ne_zero i), fun i j h => StarBases.inner_un (hf.orth i j h)⟩
  have c : Fintype.card (Fin 3) = Module.finrank ℝ E := by simp
  refine ⟨(basisOfOrthonormalOfCardEqFinrank on c).toOrthonormalBasis (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact on), fun i => ?_⟩
  simp

lemma openGap_un {f : Fin 3 → E} (hf : IsAxes f) {e : OrthonormalBasis (Fin 3) ℝ E} (he : ∀ i, e i = StarBases.un (f i)) :
    openGap (e : Fin 3 → E) = openGap f := by
  ext p
  refine forall_congr' fun i => ?_
  have n := norm_pos_iff.2 (hf.ne_zero i)
  have k : ⟪p, f i⟫_ℝ = ‖f i‖ * ⟪p, e i⟫_ℝ := by
    rw [he, StarBases.un, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ n.ne', one_mul]
  rw [k, e.norm_eq_one, mul_pow]
  have n2 : 0 < ‖f i‖ ^ 2 := by positivity
  constructor
  · intro h; nlinarith
  · intro h; by_contra hn; nlinarith [not_lt.1 hn]

/-! ### Intersections of caps -/

section Caps
variable {V : Type} {x : V → E} {S : Set V}

/-- Two directions in the same open caps: the products with the rays have the same signs, up to one sign for all. -/
lemma same_side (h0 : ∀ v ∈ S, x v ≠ 0) {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (p1 : p ∈ openCaps x S) (q1 : q ∈ openCaps x S) {v w : V}
    (hv : v ∈ S) (hw : w ∈ S) : 0 < (⟪p, ray x v⟫_ℝ * ⟪q, ray x v⟫_ℝ) * (⟪p, ray x w⟫_ℝ * ⟪q, ray x w⟫_ℝ) := by
  have uv : ‖ray x v‖ = 1 := StarBases.norm_un (h0 v hv)
  have uw : ‖ray x w‖ = 1 := StarBases.norm_un (h0 w hw)
  have a1 := (near_iff (h0 v hv) hp).1 (p1 v hv)
  have a2 := (near_iff (h0 w hw) hp).1 (p1 w hw)
  have b1 := (near_iff (h0 v hv) hq).1 (q1 v hv)
  have b2 := (near_iff (h0 w hw) hq).1 (q1 w hw)
  have ne : ⟪ray x v, ray x w⟫_ℝ ≠ 0 := fun e => by
    have := (orth_ties hp uv uw a1.le a2.le e).1
    change 1 / 2 < ⟪p, ray x v⟫_ℝ ^ 2 at a1
    linarith
  have k := mul_pos (tri_pos hp uv uw a1.le a2.le ne) (tri_pos hq uv uw b1.le b2.le ne)
  have k' : 0 < ⟪ray x v, ray x w⟫_ℝ ^ 2 := by positivity
  exact (mul_pos_iff_of_pos_left k').1 (k.trans_eq (by ring))

/-- **An intersection of open caps in the gap of a base has diameter below 45 degrees.**  `S` any set of rays (any number, not a selection). -/
theorem caps_diameter {f : Fin 3 → E} (hf : IsAxes f) (hg : openCaps x S ⊆ openGap f) {p q : E} (hp : p ∈ openCaps x S) (hq : q ∈ openCaps x S) :
    lineAngle p q < pi / 4 := by
  obtain ⟨v0, hv0⟩ : S.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty] at hn
    have : f 0 ∈ openCaps x S := by rw [hn]; exact fun v hv => absurd hv (Set.notMem_empty _)
    have k := hg this 0
    rw [real_inner_self_eq_norm_sq] at k
    nlinarith [sq_nonneg (‖f 0‖ ^ 2)]
  have x0 : ∀ v ∈ S, x v ≠ 0 := fun v hv e => by
    have k := hp v hv; unfold StarBases.Near at k; rw [e] at k; simp at k
  have p0 := near_ne (hp v0 hv0)
  have q0 := near_ne (hq v0 hv0)
  -- unit vectors, on the same side
  wlog H : ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ∀ v ∈ S, 0 < ⟪p, ray x v⟫_ℝ * ⟪q, ray x v⟫_ℝ generalizing p q
  · have hp' : StarBases.un p ∈ openCaps x S := fun v hv => smul_near (inv_ne_zero (norm_ne_zero_iff.2 p0)) (hp v hv)
    have hq' : StarBases.un q ∈ openCaps x S := fun v hv => smul_near (inv_ne_zero (norm_ne_zero_iff.2 q0)) (hq v hv)
    have np := StarBases.norm_un p0
    have nq := StarBases.norm_un q0
    rw [lineAngle_congr2 (sameLine_un p0) (sameLine_un q0) p0 q0]
    have two := fun v hv => same_side x0 np nq hp' hq' hv0 (w := v) hv
    rcases lt_trichotomy (⟪StarBases.un p, ray x v0⟫_ℝ * ⟪StarBases.un q, ray x v0⟫_ℝ) 0 with s | s | s
    · have hn : -StarBases.un q ∈ openCaps x S := fun v hv => by
        have := smul_near (r := -1) (by norm_num) (hq' v hv); rwa [neg_one_smul] at this
      have := this hp' hn (near_ne (hp' v0 hv0)) (near_ne (hn v0 hv0)) ⟨np, by rw [norm_neg, nq], fun v hv => by
        rw [inner_neg_left]; nlinarith [two v hv]⟩
      rwa [lineAngle_congr2 (FrameRings.SameLine.refl _) (b' := StarBases.un q) ⟨-1, by norm_num, by simp⟩ (near_ne (hp' v0 hv0))
        (near_ne (hn v0 hv0))] at this
    · have := two v0 hv0; rw [s] at this; simp at this
    · exact this hp' hq' (near_ne (hp' v0 hv0)) (near_ne (hq' v0 hv0)) ⟨np, nq, fun v hv => (mul_pos_iff_of_pos_left s).1 (two v hv)⟩
  obtain ⟨np, nq, sg⟩ := H
  set t := ⟪p, q⟫_ℝ with ht
  have t1 : t ≤ 1 := by have := real_inner_le_norm p q; rwa [np, nq, one_mul] at this
  have t2 : -1 ≤ t := by have := abs_le.1 (abs_le_one np nq); exact this.1
  rcases t1.eq_or_lt with e | t1
  · rw [(inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) np nq).1 e, SameLine.lineAngle (FrameRings.SameLine.refl _) q0]; positivity
  have t2 : -1 < t := by
    refine lt_of_le_of_ne t2 fun e => ?_
    have h1 : ⟪p, -q⟫_ℝ = 1 := by rw [inner_neg_right, ← ht, ← e]; norm_num
    have h2 := (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) np (by rw [norm_neg, nq])).1 h1
    have := sg v0 hv0
    rw [h2, inner_neg_left] at this
    nlinarith [sq_nonneg ⟪q, ray x v0⟫_ℝ]
  set d := arccos t with hd
  have cd : cos d = t := Real.cos_arccos t2.le t1.le
  have d0 : 0 ≤ d := Real.arccos_nonneg _
  have dpi : d < pi := by
    refine lt_of_le_of_ne (Real.arccos_le_pi _) fun e => ?_
    rw [e, Real.cos_pi] at cd; linarith
  have d1 : 0 < d := by
    refine lt_of_le_of_ne d0 fun e => ?_
    rw [← e, Real.cos_zero] at cd; linarith
  have sd : 0 < sin d := Real.sin_pos_of_pos_of_lt_pi d1 dpi
  have s2 : sin d ^ 2 = 1 - t ^ 2 := by rw [← cd]; linarith [Real.sin_sq_add_cos_sq d]
  let w := (sin d)⁻¹ • (q - t • p)
  have w0 : ⟪p, w⟫_ℝ = 0 := by
    simp only [w, real_inner_smul_right, inner_sub_right, self_inner np, ← ht]; ring
  have nw : ‖w‖ = 1 := by
    have : ‖w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w, real_inner_smul_right, real_inner_smul_left, inner_sub_right, inner_sub_left, self_inner np, self_inner nq, ← ht,
        real_inner_comm p q]
      field_simp; rw [s2]; ring
    rcases sq_eq_one_iff_of_side this with e | e
    · exact e
    · linarith [norm_nonneg w]
  obtain ⟨e, he⟩ := axes_basis hf
  have key := arc_general e (L := pi / 4) eighth_leaves np nw w0 (s := 0) (t := d) fun u hu => by
    rw [openGap_un hf he]
    refine hg fun v hv => ?_
    have nc := circ_norm np nw w0 u
    refine (near_iff (x0 v hv) nc).2 ?_
    change 1 / 2 < ⟪circ p w u, ray x v⟫_ℝ ^ 2
    -- a nonnegative combination of the ends
    have e1 : circ p w u = (sin (d - u) / sin d) • p + (sin u / sin d) • q := by
      simp only [circ, w, Real.sin_sub, cd]
      match_scalars <;> field_simp
      ring
    have a0 : 0 ≤ sin (d - u) / sin d := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.2]) (by linarith [hu.1])) sd.le
    have b0 : 0 ≤ sin u / sin d := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2])) sd.le
    set a := sin (d - u) / sin d
    set b := sin u / sin d
    have n1 : a ^ 2 + b ^ 2 + 2 * (a * b) * t = 1 := by
      have := self_inner nc
      rw [e1] at this
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, self_inner np, self_inner nq, ← ht,
        real_inner_comm p q] at this
      linarith
    have A := (near_iff (x0 v hv) np).1 (hp v hv)
    have B := (near_iff (x0 v hv) nq).1 (hq v hv)
    change 1 / 2 < ⟪p, ray x v⟫_ℝ ^ 2 at A
    change 1 / 2 < ⟪q, ray x v⟫_ℝ ^ 2 at B
    have C := sg v hv
    rw [e1, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    set A' := ⟪p, ray x v⟫_ℝ
    set B' := ⟪q, ray x v⟫_ℝ
    have AB : 1 / 2 ≤ A' * B' := by
      have : (1 / 2 : ℝ) ^ 2 ≤ (A' * B') ^ 2 := by rw [mul_pow]; nlinarith
      exact (sq_le_sq₀ (by norm_num) C.le).1 this
    have ab : 0 ≤ a * b := mul_nonneg a0 b0
    have pos : 0 < a ^ 2 ∨ 0 < b ^ 2 := by
      by_contra hn; push Not at hn
      have ha : a = 0 := by nlinarith [sq_nonneg a]
      rw [ha] at n1; nlinarith
    have m1 : a * b * t ≤ a * b * (2 * (A' * B')) := mul_le_mul_of_nonneg_left (by linarith) ab
    have : 1 / 2 * (a ^ 2 + b ^ 2) < a ^ 2 * A' ^ 2 + b ^ 2 * B' ^ 2 := by
      rcases pos with k | k <;> nlinarith [sq_nonneg a, sq_nonneg b]
    nlinarith
  refine lt_of_le_of_lt ?_ (show d < pi / 4 by linarith)
  rw [line_lang np nq]
  exact Real.antitone_arccos (le_abs_self _)

/-- If every axis has a blocker in `S`, the open caps of `S` lie in the gap. -/
theorem blocked_gap {f : Fin 3 → E} (hf : IsAxes f) (hb : ∀ i, ∃ v ∈ S, ⟪x v, f i⟫_ℝ = 0) : openCaps x S ⊆ openGap f := by
  intro p hp i
  obtain ⟨v, hv, o⟩ := hb i
  have k := hp v hv
  have x0 : x v ≠ 0 := fun e => by unfold StarBases.Near at k; rw [e] at k; simp at k
  have b := BowTies.bessel (v := p) x0 (hf.ne_zero i) o
  unfold StarBases.Near at k
  simp only [real_inner_self_eq_norm_sq] at b
  have := norm_pos_iff.2 x0
  have n := norm_pos_iff.2 (hf.ne_zero i)
  have n1 : 0 < ‖x v‖ ^ 2 := by positivity
  have n2 : 0 < ‖f i‖ ^ 2 := by positivity
  have h1 := mul_lt_mul_of_pos_right k n2
  by_contra hn
  have h2 := mul_le_mul_of_nonneg_right (not_lt.1 hn) n1.le
  nlinarith

/-! ### A quarter of a projective line -/

lemma circ_pi (a b : E) (u : ℝ) (n : ℤ) : ∃ r : ℝ, r ≠ 0 ∧ circ a b (n * pi + u) = r • circ a b u := by
  refine ⟨(-1) ^ n, zpow_ne_zero _ (by norm_num), ?_⟩
  unfold circ
  rw [add_comm (n * pi) u, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]; module

lemma lang_circ {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (o : ⟪a, b⟫_ℝ = 0) {u v : ℝ} (h : |u - v| ≤ pi / 2) :
    lineAngle (circ a b u) (circ a b v) = |u - v| := by
  rw [line_lang (circ_norm ha hb o u) (circ_norm ha hb o v), lang, circ_inner_circ ha hb o, ← Real.cos_abs (u - v),
    abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (u - v), Real.pi_pos], h⟩),
    Real.arccos_cos (abs_nonneg _) (by linarith [Real.pi_pos])]

/-- **A projective line meets the caps in at most a quarter of its length** `π`.  `a`, `b` orthogonal unit vectors; `u` runs over any half-open interval
of length `π`, so every line of the plane of `a`, `b` occurs once. -/
theorem caps_quarter {f : Fin 3 → E} (hf : IsAxes f) (fin : S.Finite) (hg : openCaps x S ⊆ openGap f) {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (o : ⟪a, b⟫_ℝ = 0) (t : ℝ) : volume ({u | circ a b u ∈ openCaps x S} ∩ Set.Ioc t (t + pi)) ≤ ENNReal.ofReal (pi / 4) := by
  set A := {u | circ a b u ∈ openCaps x S} with hA
  have mA : MeasurableSet A := by
    have : A = ⋂ v ∈ S, {u | ‖circ a b u‖ ^ 2 * ‖x v‖ ^ 2 < 2 * ⟪circ a b u, x v⟫_ℝ ^ 2} := by
      ext u; simp only [hA, Set.mem_iInter]; exact Iff.rfl
    rw [this]
    have ct : Continuous (circ a b) := by unfold circ; fun_prop
    exact (fin.isOpen_biInter fun v _ => isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  rcases A.eq_empty_or_nonempty with e | ⟨u0, h0⟩
  · rw [e]; simp
  have inv : ∀ g : AddSubgroup.zmultiples pi, (fun u => g +ᵥ u) ⁻¹' A = A := by
    rintro ⟨g, n, rfl⟩
    have key : ∀ (m : ℤ) u, u ∈ A → m * pi + u ∈ A := fun m u hu v hv => by
      obtain ⟨r, r0, k⟩ := circ_pi a b u m
      change StarBases.Near (circ a b (m * pi + u)) (x v)
      rw [k]; exact smul_near r0 (hu v hv)
    ext u
    change (n • pi) + u ∈ A ↔ u ∈ A
    rw [zsmul_eq_mul]
    refine ⟨fun h => ?_, key n u⟩
    have := key (-n) _ h
    rwa [Int.cast_neg, show -(n:ℝ) * pi + (n * pi + u) = u by ring] at this
  have sh := (isAddFundamentalDomain_Ioc Real.pi_pos t volume).measure_set_eq (isAddFundamentalDomain_Ioc Real.pi_pos (u0 - pi / 2) volume) mA inv
  rw [sh]
  have pi0 := Real.pi_pos
  have near : ∀ u ∈ A, u ∈ Set.Ioc (u0 - pi / 2) (u0 - pi / 2 + pi) → |u - u0| < pi / 4 := fun u hu k => by
    rw [← lang_circ ha hb o (abs_le.2 ⟨by linarith [k.1], by linarith [k.2]⟩)]
    exact caps_diameter hf hg hu h0
  refine (Real.volume_le_diam _).trans (Metric.ediam_le fun u hu v hv => ?_)
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := abs_lt.1 (near u hu.1 hu.2)
  have h2 := abs_lt.1 (near v hv.1 hv.2)
  rw [← lang_circ ha hb o (abs_le.2 ⟨by linarith, by linarith⟩)]
  exact (caps_diameter hf hg hu.1 hv.1).le

end Caps

/-! ### Islands -/

section
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S S' : Set V} {F F' : Finset V} {P Q : Set E}
variable (hU : RaySystem x T)
include hU

/-- An island, its selection finite, lies in the open gap of the axes of its missed base. -/
theorem island_gap (h : IsIsland x T P S F) : ∃ f : Fin 3 → E, IsAxes f ∧ (∀ i, ∃ v ∈ F, f i = x v) ∧ (∀ v ∈ F, ∃ i, f i = x v) ∧ P ⊆ openGap f ∧
    P = openCaps x S ∧ S.Finite := by
  obtain ⟨hS, e, -⟩ := h.spec hU
  obtain ⟨hF, m⟩ := hS.miss
  obtain ⟨a, b, c, ab, ac, bc, eF⟩ := Finset.card_eq_three.1 (hU.sys.tri F hF).card_eq
  have ma : a ∈ F := by rw [eF]; simp
  have mb : b ∈ F := by rw [eF]; simp
  have mc : c ∈ F := by rw [eF]; simp
  have o := fun u hu v hv (n : u ≠ v) => (hU.sys.adj hF (v := u) (w := v) hu hv n).2
  have hf : IsAxes ![x a, x b, x c] := by
    refine ⟨fun i => ?_, fun i j n => ?_⟩
    · fin_cases i <;> exact hU.rays.ne_zero _
    · fin_cases i <;> fin_cases j
      exacts [absurd rfl n, o a ma b mb ab, o a ma c mc ac, o b mb a ma ab.symm, absurd rfl n, o b mb c mc bc, o c mc a ma ac.symm,
        o c mc b mb bc.symm, absurd rfl n]
  have bl : ∀ v ∈ F, ∃ w ∈ S, ⟪x w, x v⟫_ℝ = 0 := fun v hv => by
    obtain ⟨w, hw, k⟩ := hS.blocked hU.sys ⟨F, hF, hv⟩ (m v hv)
    exact ⟨w, hw, k.symm.2⟩
  refine ⟨![x a, x b, x c], hf, fun i => ?_, fun v hv => ?_, ?_, e, ?_⟩
  · fin_cases i; exacts [⟨a, ma, rfl⟩, ⟨b, mb, rfl⟩, ⟨c, mc, rfl⟩]
  · rw [eF] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · rw [e]; refine blocked_gap hf fun i => ?_
    fin_cases i; exacts [bl a ma, bl b mb, bl c mc]
  · refine (Set.finite_mem_finset (T.biUnion id)).subset fun v hv => ?_
    obtain ⟨t, ht, k⟩ := hS.sub hv
    exact Finset.mem_biUnion.2 ⟨t, ht, k⟩

/-- **The diameter of an island is at most 45 degrees**; less for two directions of the island itself. -/
theorem island_diameter (h : IsIsland x T P S F) :
    (∀ p ∈ P, ∀ q ∈ P, lineAngle p q < pi / 4) ∧ ∀ p ∈ border P, ∀ q ∈ border P, lineAngle p q ≤ pi / 4 := by
  obtain ⟨f, hf, -, -, h1, h2, -⟩ := island_gap hU h
  have d : ∀ p ∈ P, ∀ q ∈ P, lineAngle p q < pi / 4 := fun p hp q hq => by
    rw [h2] at hp hq h1; exact caps_diameter hf h1 hp hq
  refine ⟨d, fun p hp q hq => ?_⟩
  have cl : IsClosed {t : ℝ | 1 / √2 ≤ t} := isClosed_Ici
  have ct : Continuous (Function.uncurry fun a b : E => |⟪a, b⟫_ℝ|) := by unfold Function.uncurry; fun_prop
  have k := map_mem_closure₂ ct hp hq (u := {t : ℝ | 1 / √2 ≤ t}) fun a ha b hb => by
    have na : ‖a‖ = 1 := by simpa using ha.2
    have nb : ‖b‖ = 1 := by simpa using hb.2
    have := d a ha.1 b hb.1
    rw [line_lang na nb, lang, ← arccos_c] at this
    by_contra hn
    exact absurd this (not_lt.2 (Real.antitone_arccos (not_le.1 hn).le))
  rw [cl.closure_eq] at k
  rw [h.border hU] at hp hq
  rw [line_lang hp.1 hq.1, ← arccos_c]
  exact Real.antitone_arccos k

omit hU in
lemma angle_lt_iff {p q : E} : InnerProductGeometry.angle p q < pi / 2 ↔ 0 < ⟪p, q⟫_ℝ := by
  rw [InnerProductGeometry.angle, Real.arccos_lt_pi_div_two]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  exact div_pos_iff_of_pos_right (mul_pos (norm_pos_iff.2 hp) (norm_pos_iff.2 hq))

/-- **One lift only.**  `p`, `p'` on one lift of `P` (positive product); `q`, `q'` in `Q` within `ρ` of them, `ρ ≤ 45°` (the `2r` of the text).  Then `q`, `q'`
are on one lift of `Q`. -/
theorem one_lift (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') {p p' q q' : E} (hp : p ∈ P) (hp' : p' ∈ P) (hq : q ∈ Q) (hq' : q' ∈ Q)
    (side : 0 < ⟪p, p'⟫_ℝ) {ρ : ℝ} (hρ : ρ ≤ pi / 4) (h1 : InnerProductGeometry.angle p q ≤ ρ) (h2 : InnerProductGeometry.angle p' q' ≤ ρ) :
    0 < ⟪q, q'⟫_ℝ := by
  have a1 := (island_diameter hU h).1 p hp p' hp'
  have a2 := (island_diameter hU h').1 q hq q' hq'
  have pi0 := Real.pi_pos
  have s1 := angle_lt_iff.2 side
  have t1 := InnerProductGeometry.angle_le_angle_add_angle q p q'
  have t2 := InnerProductGeometry.angle_le_angle_add_angle p p' q'
  rw [InnerProductGeometry.angle_comm q p] at t1
  rw [lineAngle, InnerProductGeometry.angle_neg_right, min_lt_iff] at a1 a2
  have a1 : InnerProductGeometry.angle p p' < pi / 4 := by rcases a1 with k | k <;> linarith
  refine angle_lt_iff.1 ?_
  rcases a2 with k | k <;> linarith

end
end SeparatedIslands
