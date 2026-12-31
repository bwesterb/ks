import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial

/-! # Sign changes of a family of real polynomials of odd degree (072e, section 2)

`P` is a polynomial in `Z` of odd degree whose coefficients are real polynomials in `S`.  Near every real `s₀` the real roots of `P(s, Z)` stay away from
`0` and `∞`; for large `|s|` they are of the exact order `|s|^m` with `m` odd.  This is impossible.

The text counts the positive roots modulo 2.  Here the same parity is read off from the sign of the product of the lowest and the highest coefficient. -/

open Polynomial Filter Topology

namespace RaySign

/-- `P(s, Z)`. -/
noncomputable def at' (P : ℝ[X][X]) (s : ℝ) : ℝ[X] := P.map (evalRingHom s)

theorem at_eval (P : ℝ[X][X]) (s z : ℝ) : (at' P s).eval z = (P.eval (C z)).eval s := by
  rw [at', eval_map, eval₂_evalRingHom]

theorem at_comp (P : ℝ[X][X]) (w : ℝ[X]) (s : ℝ) : (P.eval w).eval s = (at' P s).eval (w.eval s) := by
  rw [at', eval_map]
  have := hom_eval₂ P (RingHom.id _) (evalRingHom s) w
  rw [RingHom.comp_id] at this
  exact this

theorem swap_eval (P : ℝ[X][X]) (s z : ℝ) : ((Bivariate.swap P).eval (C s)).eval z = (P.eval (C z)).eval s := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, eval_mul, eval_C, eval_mul, eval_monomial, eval_mul, eval_pow, eval_X, ← C_pow, eval_C, eval_map]
    congr 1
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval₂_add, eval_add, hp, hq]
    | monomial k r => simp only [eval₂_monomial, eval_monomial, ← C_pow, ← C_mul, eval_C]

/-- No zero between two points: the same sign. -/
theorem same_sign {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (h : ∀ z ∈ Set.uIcc a b, f z ≠ 0) : 0 < f a * f b := by
  have ha := h a Set.left_mem_uIcc; have hb := h b Set.right_mem_uIcc
  by_contra hc
  have : (0 : ℝ) ∈ Set.uIcc (f a) (f b) := by
    rw [Set.mem_uIcc]
    rcases lt_or_gt_of_ne ha with a | a <;> rcases lt_or_gt_of_ne hb with b | b
    · exact absurd (mul_pos_of_neg_of_neg a b) hc
    · exact Or.inl ⟨a.le, b.le⟩
    · exact Or.inr ⟨b.le, a.le⟩
    · exact absurd (mul_pos a b) hc
  obtain ⟨z, hz, e⟩ := intermediate_value_uIcc hf.continuousOn this
  exact h z hz e

/-- For large `z` a polynomial has the sign of its leading coefficient. -/
theorem lead_sign {q : ℝ[X]} (h : q ≠ 0) : ∀ᶠ z in atTop, 0 < q.leadingCoeff * q.eval z := by
  have l0 := leadingCoeff_ne_zero.2 h
  by_cases hd : 0 < q.degree
  · have := tendsto_atTop_of_leadingCoeff_nonneg (C q.leadingCoeff * q) (by rwa [degree_C_mul l0]) (by
      rw [leadingCoeff_mul, leadingCoeff_C]; exact mul_self_nonneg _)
    filter_upwards [this.eventually_gt_atTop 0] with z hz
    simpa using hz
  · rw [eq_C_of_degree_le_zero (not_lt.1 hd)] at l0 ⊢
    simp only [leadingCoeff_C, eval_C] at l0 ⊢
    exact Eventually.of_forall fun _ => mul_self_pos.2 l0

/-- No root from `a` to `+∞`. -/
theorem lead_right {q : ℝ[X]} (h : q ≠ 0) {a : ℝ} (ha : ∀ z, a ≤ z → q.eval z ≠ 0) : 0 < q.leadingCoeff * q.eval a := by
  obtain ⟨b, h1, h2⟩ := ((lead_sign h).and (eventually_ge_atTop a)).exists
  have h3 := same_sign q.continuous (a := b) (b := a) fun z hz => ha z (by rw [Set.uIcc_of_ge h2] at hz; exact hz.1)
  have := mul_pos h1 h3
  by_contra hc
  nlinarith [mul_self_nonneg (q.eval b)]

/-- No root from `a` to `-∞`, for a polynomial of odd degree. -/
theorem lead_left {q : ℝ[X]} (h : q ≠ 0) (hn : Odd q.natDegree) {a : ℝ} (ha : ∀ z, z ≤ a → q.eval z ≠ 0) : q.leadingCoeff * q.eval a < 0 := by
  have h0 : q.comp (-X) ≠ 0 := fun h0 => h (by
    have := congrArg (fun p => p.comp (-X)) h0; simpa [comp_assoc] using this)
  have := lead_right h0 (a := -a) fun z hz => by rw [eval_comp]; simpa using ha (-z) (by linarith)
  rw [comp_neg_X_leadingCoeff_eq, hn.neg_one_pow, eval_comp] at this
  simp at this; linarith

variable {P : ℝ[X][X]} {m : ℕ}

theorem exists_between_ne {q : ℝ[X]} (h : q ≠ 0) {a b : ℝ} (hab : a < b) : ∃ z, a < z ∧ z < b ∧ q.eval z ≠ 0 := by
  obtain ⟨z, hz, h1⟩ := (Set.Ioo_infinite hab).exists_notMem_finset q.roots.toFinset
  exact ⟨z, hz.1, hz.2, fun h2 => h1 (by simpa [h] using h2)⟩

theorem at_coeff (P : ℝ[X][X]) (s : ℝ) (i : ℕ) : (at' P s).coeff i = (P.coeff i).eval s := by simp [at', coeff_map]

theorem at_lead {s : ℝ} (h : P.leadingCoeff.eval s ≠ 0) : (at' P s).natDegree = P.natDegree ∧ (at' P s).leadingCoeff = P.leadingCoeff.eval s ∧ at' P s ≠ 0 := by
  have e : (at' P s).natDegree = P.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ h
  have e2 : (at' P s).leadingCoeff = P.leadingCoeff.eval s := by rw [leadingCoeff, e, at_coeff]; rfl
  exact ⟨e, e2, fun h0 => h (by rw [← e2, h0, leadingCoeff_zero])⟩

/-- Near every parameter the product of the lowest and the highest coefficient has one sign. -/
theorem local_sign (hP : P ≠ 0) {s₀ : ℝ} (prim : at' P s₀ ≠ 0) {δ ε A : ℝ} (δ0 : 0 < δ) (ε0 : 0 < ε)
    (loc : ∀ s, s ≠ s₀ → |s - s₀| < δ → ∀ z, (at' P s).eval z = 0 → ε ≤ |z| ∧ |z| ≤ A) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∃ δ' > 0, ∀ s, s ≠ s₀ → |s - s₀| < δ' → 0 < σ * ((P.coeff 0).eval s * P.leadingCoeff.eval s) := by
  obtain ⟨e, e0, e1, e2⟩ := exists_between_ne prim ε0
  obtain ⟨a, a0, -, a2⟩ := exists_between_ne prim (show max A 0 < max A 0 + 1 by linarith)
  have aA : A < a := (le_max_left _ _).trans_lt a0
  have a0 : 0 < a := (le_max_right _ _).trans_lt a0
  refine ⟨(at' P s₀).eval e * (at' P s₀).eval a, mul_ne_zero e2 a2, ?_⟩
  -- the values at `e` and `a` keep their signs
  have cont : ∀ z, (at' P s₀).eval z ≠ 0 → ∀ᶠ s in 𝓝 s₀, 0 < (at' P s₀).eval z * (at' P s).eval z := fun z hz => by
    have c : Continuous fun s => (at' P s₀).eval z * (at' P s).eval z := by
      simp only [at_eval]; exact continuous_const.mul (P.eval (C z)).continuous
    exact c.continuousAt.eventually (lt_mem_nhds (mul_self_pos.2 hz))
  have lead : ∀ᶠ s in 𝓝[≠] s₀, P.leadingCoeff.eval s ≠ 0 := by
    have h0 := leadingCoeff_ne_zero.2 hP
    have : {s | P.leadingCoeff.eval s = 0}.Finite := by
      refine P.leadingCoeff.roots.toFinset.finite_toSet.subset fun s hs => ?_
      simpa [h0] using hs
    have h1 := (this.subset (Set.diff_subset (t := {s₀}))).isClosed.isOpen_compl.mem_nhds (x := s₀) (by simp)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h1] with s hs hne h2
    exact hs ⟨h2, hne⟩
  have all := ((eventually_nhdsWithin_of_eventually_nhds (s := {s₀}ᶜ) ((cont e e2).and (cont a a2))).and lead)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at all
  obtain ⟨δ', h1, h2⟩ := all
  refine ⟨min δ δ', lt_min δ0 h1, fun s hs hd => ?_⟩
  obtain ⟨⟨b1, b2⟩, b3⟩ := h2 (y := s) (by rw [Real.dist_eq]; exact hd.trans_le (min_le_right _ _)) hs
  have rt := loc s hs (hd.trans_le (min_le_left _ _))
  have c1 := same_sign (at' P s).continuous (a := 0) (b := e) fun z hz h0 => by
    rw [Set.uIcc_of_le e0.le] at hz
    have := (rt z h0).1
    rw [abs_of_nonneg hz.1] at this
    linarith [hz.2]
  have c2 := lead_right (at_lead b3).2.2 (a := a) fun z hz h0 => by
    have := (rt z h0).2
    rw [abs_of_nonneg (a0.le.trans hz)] at this; linarith
  rw [(at_lead b3).2.1] at c2
  rw [← coeff_zero_eq_eval_zero, at_coeff] at c1
  have := mul_pos (mul_pos c1 c2) (mul_pos b1 b2)
  have sq : 0 < ((at' P s).eval e * (at' P s).eval a) ^ 2 := by
    have h1 : (at' P s).eval e ≠ 0 := fun h => by rw [h] at c1; simp at c1
    have h2 : (at' P s).eval a ≠ 0 := fun h => by rw [h] at c2; simp at c2
    positivity
  refine pos_of_mul_pos_left ?_ sq.le
  linarith

/-- **There is no such family.** -/
theorem no_rational_family (hn : Odd P.natDegree) (hm : Odd m) (prim : ∀ s, at' P s ≠ 0)
    (loc : ∀ s₀ : ℝ, ∃ δ > 0, ∃ ε > 0, ∃ A, ∀ s, s ≠ s₀ → |s - s₀| < δ → ∀ z, (at' P s).eval z = 0 → ε ≤ |z| ∧ |z| ≤ A)
    (inf : ∃ S > 0, ∃ ε > 0, ∃ A, ∀ s, S < |s| → ∀ z, (at' P s).eval z = 0 → ε * |s| ^ m ≤ |z| ∧ |z| ≤ A * |s| ^ m) : False := by
  have hP : P ≠ 0 := by rintro rfl; exact prim 0 (by simp [at'])
  set G : ℝ[X] := P.coeff 0 * P.leadingCoeff with hG
  -- one sign on the whole line
  have glob : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ s, 0 ≤ σ * G.eval s := by
    let U : ℝ → Set ℝ := fun σ => {s₀ | ∃ δ > 0, ∀ s, s ≠ s₀ → |s - s₀| < δ → 0 < σ * G.eval s}
    have opn : ∀ σ, IsOpen (U σ) := fun σ => by
      rw [Metric.isOpen_iff]
      rintro s₀ ⟨δ, δ0, h⟩
      refine ⟨δ, δ0, fun s₁ h1 => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at h1
      by_cases e : s₁ = s₀
      · rw [e]; exact ⟨δ, δ0, h⟩
      · refine ⟨min |s₁ - s₀| (δ - |s₁ - s₀|), lt_min (abs_pos.2 (sub_ne_zero.2 e)) (by linarith), fun s _ hs => h s ?_ ?_⟩
        · rintro rfl
          have := hs.trans_le (min_le_left _ _); rw [abs_sub_comm] at this; exact lt_irrefl _ this
        · have := hs.trans_le (min_le_right _ _)
          have := abs_sub_le s s₁ s₀; linarith
    have cov : (Set.univ : Set ℝ) ⊆ U 1 ∪ U (-1) := fun s₀ _ => by
      obtain ⟨δ, δ0, ε, ε0, A, h⟩ := loc s₀
      obtain ⟨σ, σ0, δ', d0, h'⟩ := local_sign hP (prim s₀) δ0 ε0 h
      rcases lt_or_gt_of_ne σ0 with c | c
      · right; refine ⟨δ', d0, fun s h1 h2 => ?_⟩
        have := h' s h1 h2
        rw [hG, eval_mul]; nlinarith
      · left; refine ⟨δ', d0, fun s h1 h2 => ?_⟩
        have := h' s h1 h2
        rw [hG, eval_mul]; nlinarith
    have cl : ∀ σ, (∀ s, s ∈ U σ) → ∀ s, 0 ≤ σ * G.eval s := fun σ h s => by
      obtain ⟨δ, δ0, h⟩ := h s
      have c : Continuous fun s => σ * G.eval s := continuous_const.mul G.continuous
      refine ge_of_tendsto (c.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ))) ?_
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      exact ⟨δ, δ0, fun y hy hne => (h y hne (by rwa [← Real.dist_eq])).le⟩
    have dis : ∀ s, s ∈ U 1 → s ∉ U (-1) := by
      rintro s ⟨δ, δ0, h⟩ ⟨δ', d0, h'⟩
      have m0 : 0 < min δ δ' := lt_min δ0 d0
      have e : |s + min δ δ' / 2 - s| = min δ δ' / 2 := by rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      have h1 := h (s + min δ δ' / 2) (by linarith) (by rw [e]; linarith [min_le_left δ δ'])
      have h2 := h' (s + min δ δ' / 2) (by linarith) (by rw [e]; linarith [min_le_right δ δ'])
      linarith
    by_cases h1 : ∃ s, s ∈ U 1
    · refine ⟨1, one_ne_zero, cl 1 fun s => ?_⟩
      by_contra hc
      have h2 : s ∈ U (-1) := (cov trivial).resolve_left hc
      obtain ⟨s', -, a, b⟩ := isPreconnected_univ (U 1) (U (-1)) (opn _) (opn _) cov (by obtain ⟨t, ht⟩ := h1; exact ⟨t, trivial, ht⟩) ⟨s, trivial, h2⟩
      exact dis s' a b
    · exact ⟨-1, by norm_num, cl (-1) fun s => (cov trivial).resolve_left fun h => h1 ⟨s, h⟩⟩
  -- the ends of the line
  obtain ⟨S, S0, ε, ε0, A, h⟩ := inf
  set P' : ℝ[X][X] := P.comp (C (X ^ m) * X) with hP'
  have ev' : ∀ s z, (P'.eval (C z)).eval s = (at' P s).eval (z * s ^ m) := fun s z => by
    rw [hP', eval_comp, at_comp]; congr 1
    rw [eval_mul, eval_C, eval_X, eval_mul, eval_pow, eval_X, eval_C, mul_comm]
  set Q : ℝ[X][X] := Bivariate.swap P' with hQ
  have evQ : ∀ s z, (at' Q z).eval s = (at' P s).eval (z * s ^ m) := fun s z => by
    rw [← ev', at_eval]
    exact swap_eval P' s z
  have Q0 : Q ≠ 0 := by
    intro h0
    have h1 := evQ (S + 1) (ε / 2)
    rw [h0] at h1
    simp only [at', Polynomial.map_zero, eval_zero] at h1
    have := (h (S + 1) (by rw [abs_of_pos (by linarith)]; linarith) _ h1.symm).1
    rw [abs_of_pos (show 0 < S + 1 by linarith), abs_of_pos (by positivity)] at this
    have : 0 < (S + 1) ^ m := by positivity
    nlinarith
  obtain ⟨e, e0, e1, e2⟩ := exists_between_ne (leadingCoeff_ne_zero.2 Q0) ε0
  obtain ⟨a, a0, -, a2⟩ := exists_between_ne (leadingCoeff_ne_zero.2 Q0) (show max A 0 < max A 0 + 1 by linarith)
  have aA : A < a := (le_max_left _ _).trans_lt a0
  have a0 : 0 < a := (le_max_right _ _).trans_lt a0
  obtain ⟨n1, -, z1⟩ := at_lead e2
  obtain ⟨n2, -, z2⟩ := at_lead a2
  set q := at' Q e * at' Q a with hq
  have q0 : q ≠ 0 := mul_ne_zero z1 z2
  have qn : Even q.natDegree := by rw [hq, natDegree_mul z1 z2, n1, n2]; exact ⟨_, rfl⟩
  have comp0 : ∀ {q : ℝ[X]}, q ≠ 0 → q.comp (-X) ≠ 0 := fun {q} hq h0 => hq (by
    have := congrArg (fun p => p.comp (-X)) h0; simpa [comp_assoc] using this)
  have l0 := leadingCoeff_ne_zero.2 hP
  obtain ⟨s, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := ((((lead_sign q0).and (lead_sign (comp0 q0))).and (lead_sign l0)).and (lead_sign (comp0 l0))).and
    (eventually_gt_atTop S) |>.exists
  rw [comp_neg_X_leadingCoeff_eq, qn.neg_one_pow, one_mul, eval_comp] at h2
  rw [eval_comp] at h4
  simp only [eval_neg, eval_X] at h2 h4
  have s0 : 0 < s := S0.trans h5
  have k3 : P.leadingCoeff.eval s ≠ 0 := fun h => by rw [h] at h3; simp at h3
  have k4 : P.leadingCoeff.eval (-s) ≠ 0 := fun h => by rw [h] at h4; simp at h4
  have sm : 0 < s ^ m := by positivity
  have nm : (-s) ^ m = -s ^ m := hm.neg_pow s
  have r1 := h s (by rwa [abs_of_pos s0])
  have r2 := h (-s) (by rwa [abs_neg, abs_of_pos s0])
  rw [abs_of_pos s0] at r1
  rw [abs_neg, abs_of_pos s0] at r2
  -- the right end
  have c1 := same_sign (at' P s).continuous (a := 0) (b := e * s ^ m) fun z hz h0 => by
    rw [Set.uIcc_of_le (by positivity)] at hz
    have := (r1 z h0).1
    rw [abs_of_nonneg hz.1] at this
    nlinarith [hz.2]
  have c2 := lead_right (at_lead k3).2.2 (a := a * s ^ m) fun z hz h0 => by
    have := (r1 z h0).2
    rw [abs_of_nonneg ((by positivity : 0 ≤ a * s ^ m).trans hz)] at this; nlinarith
  rw [(at_lead k3).2.1, ← evQ] at c2
  rw [← coeff_zero_eq_eval_zero, at_coeff, ← evQ] at c1
  -- the left end
  have c3 := same_sign (at' P (-s)).continuous (a := 0) (b := e * (-s) ^ m) fun z hz h0 => by
    rw [nm, Set.uIcc_of_ge (by nlinarith [mul_pos e0 sm])] at hz
    have := (r2 z h0).1
    rw [abs_of_nonpos hz.2] at this
    nlinarith [hz.1]
  have c4 := lead_left (at_lead k4).2.2 (by rw [(at_lead k4).1]; exact hn) (a := a * (-s) ^ m) fun z hz h0 => by
    rw [nm] at hz
    have p1 := mul_pos a0 sm
    have := (r2 z h0).2
    rw [abs_of_nonpos (by linarith)] at this; nlinarith
  rw [(at_lead k4).2.1, ← evQ] at c4
  rw [← coeff_zero_eq_eval_zero, at_coeff, ← evQ] at c3
  obtain ⟨σ, σ0, hσ⟩ := glob
  have g1 := hσ s
  have g2 := hσ (-s)
  rw [hG, eval_mul] at g1 g2
  rw [hq, eval_mul] at h1 h2
  generalize (at' Q e * at' Q a).leadingCoeff = L at h1 h2
  generalize eval s (at' Q e) = α at *
  generalize eval s (at' Q a) = β at *
  generalize eval (-s) (at' Q e) = α' at *
  generalize eval (-s) (at' Q a) = β' at *
  generalize eval s (P.coeff 0) = c at *
  generalize eval s P.leadingCoeff = d at *
  generalize eval (-s) (P.coeff 0) = c' at *
  generalize eval (-s) P.leadingCoeff = d' at *
  have p1 : 0 < (c * d) * (α * β) := by have := mul_pos c1 c2; linarith
  have p2 : (c' * d') * (α' * β') < 0 := by have := mul_neg_of_pos_of_neg c3 c4; linarith
  generalize c * d = G₁ at *
  generalize c' * d' = G₂ at *
  generalize α * β = q₁ at *
  generalize α' * β' = q₂ at *
  have b1 : 0 < G₁ * L := by
    have := mul_pos p1 h1
    refine pos_of_mul_pos_left (b := q₁ ^ 2) ?_ (sq_nonneg _)
    linarith
  have b2 : G₂ * L < 0 := by
    have := mul_neg_of_neg_of_pos p2 h2
    by_contra hc
    have := mul_nonneg (not_lt.1 hc) (sq_nonneg q₂)
    linarith
  have G10 : G₁ ≠ 0 := by rintro rfl; simp at b1
  have G20 : G₂ ≠ 0 := by rintro rfl; simp at b2
  have L0 : L ≠ 0 := by rintro rfl; simp at b1
  have k1 : 0 ≤ (σ * L) * G₁ ^ 2 := by have := mul_nonneg g1 b1.le; linarith
  have k2 : (σ * L) * G₂ ^ 2 ≤ 0 := by have := mul_nonpos_of_nonneg_of_nonpos g2 b2.le; linarith
  have k3 : 0 ≤ σ * L := nonneg_of_mul_nonneg_left k1 (by positivity)
  have k4 : 0 < σ * L := lt_of_le_of_ne k3 (mul_ne_zero σ0 L0).symm
  have : 0 < G₂ ^ 2 := by positivity
  exact absurd (mul_pos k4 this) (not_lt.2 k2)

end RaySign
