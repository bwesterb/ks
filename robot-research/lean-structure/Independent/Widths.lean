import Independent.Arcs

/-!
# Uniform estimates (note 007)

`W > π/2` for every untouched base, `W > 2π/3` if its three `cos²` are at most `0.45`.  The text moves mass
between the three numbers; here the logarithms are added up, and what is left are polynomial inequalities.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting Interval

namespace Independent

/-- `B(x) + B(y) ≥ 2K + (L/2) log P`, if `xy ≥ P (1-x)(1-y)`. -/
lemma two_widths {x y P : ℝ} (hx : 0 < x) (hy : 0 < y) (hx1 : x < 1) (hy1 : y < 1) (hP : 0 < P)
    (h : P * ((1 - x) * (1 - y)) ≤ x * y) : 2 * 1.18577 + 47 / 80 * Real.log P ≤ halfWidth x + halfWidth y := by
  have a : 0 < x / (1 - x) := div_pos hx (by linarith)
  have b : 0 < y / (1 - y) := div_pos hy (by linarith)
  have l : Real.log P ≤ Real.log (x / (1 - x)) + Real.log (y / (1 - y)) := by
    rw [← Real.log_mul a.ne' b.ne']
    refine Real.log_le_log hP ?_
    rwa [div_mul_div_comm, le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  unfold halfWidth; linarith

lemma three_widths {x y z P : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h1 : x + y + z = 1) (hP : 0 < P)
    (h : P * ((1 - x) * (1 - y) * (1 - z)) ≤ x * y * z) :
    3 * 1.18577 + 47 / 80 * Real.log P ≤ halfWidth x + halfWidth y + halfWidth z := by
  have a : 0 < x / (1 - x) := div_pos hx (by linarith)
  have b : 0 < y / (1 - y) := div_pos hy (by linarith)
  have c : 0 < z / (1 - z) := div_pos hz (by linarith)
  have l : Real.log P ≤ Real.log (x / (1 - x)) + Real.log (y / (1 - y)) + Real.log (z / (1 - z)) := by
    rw [← Real.log_mul a.ne' b.ne', ← Real.log_mul (mul_pos a b).ne' c.ne']
    refine Real.log_le_log hP ?_
    rwa [div_mul_div_comm, div_mul_div_comm,
      le_div_iff₀ (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))]
  unfold halfWidth; linarith

lemma le_clipped {c : ℝ} (h0 : 0 < c) (h1 : c ≤ 0.8) : halfWidth c ≤ clipped c := by
  have h := halfWidth_mono h0 h1 (by norm_num)
  have e : Real.log (0.8 / (1 - 0.8)) = 2 * Real.log 2 := by
    rw [show (0.8:ℝ) / (1 - 0.8) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  have p := Real.pi_gt_d2
  have : halfWidth 0.8 < Real.pi := by unfold halfWidth; rw [e]; linarith
  unfold clipped
  rw [min_eq_right (by linarith)]; exact le_max_right _ _

lemma clipped_big {c : ℝ} (h1 : 0.7654 ≤ c) (h2 : c < 1) : Real.pi / 2 < clipped c := by
  have p := Real.pi_gt_d2
  have p' := Real.pi_lt_d2
  have h := halfWidth_mono (c := 3 / 4) (by norm_num) (by linarith) h2
  have l : (1:ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have : Real.pi / 2 < halfWidth (3 / 4) := by
    unfold halfWidth
    rw [show (3 / 4 / (1 - 3 / 4) : ℝ) = 3 by norm_num]; linarith
  unfold clipped
  exact lt_max_of_lt_right (lt_min (by linarith) (by linarith))

/-- `W > π/2`, three numbers in order. -/
lemma half_aux {x y z : ℝ} (hz : 0 < z) (hzy : z ≤ y) (hyx : y ≤ x) (h1 : x + y + z = 1) :
    Real.pi / 2 < clipped x + clipped y + clipped z := by
  have p' := Real.pi_lt_d2
  have a := clipped_nonneg x
  have b := clipped_nonneg y
  have c := clipped_nonneg z
  by_cases hx : 0.7654 ≤ x
  · linarith [clipped_big hx (by linarith)]
  push Not at hx
  have cx := le_clipped (c := x) (by linarith) (by linarith)
  have cy := le_clipped (c := y) (by linarith) (by linarith)
  have cz := le_clipped hz (by linarith)
  have l3 := Real.log_three_lt_d9
  by_cases hz' : z ≤ 0.1173
  · have hy : 0.1173 ≤ y := by linarith
    have := two_widths (x := x) (y := y) (P := 1 / 3) (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num) (by nlinarith [mul_nonneg (sub_nonneg.2 (hy.trans hyx)) (sub_nonneg.2 hy)])
    rw [one_div, Real.log_inv] at this
    linarith
  · push Not at hz'
    have xy : 0 < x * y := mul_pos (by linarith) (by linarith)
    have yz : 0 < y * z := mul_pos (by linarith) (by linarith)
    have xz : 0 < x * z := mul_pos (by linarith) (by linarith)
    have := three_widths (x := x) (y := y) (z := z) (P := 1 / 27) (by linarith) (by linarith) hz h1
      (by norm_num) (by
        have e : (1 - x) * (1 - y) * (1 - z) = x * y + y * z + x * z - x * y * z := by
          linear_combination (-1 : ℝ) * h1
        rw [e]
        nlinarith [mul_nonneg xy.le (sub_nonneg.2 hz'.le), mul_nonneg yz.le (sub_nonneg.2 (hz'.le.trans (hzy.trans hyx))),
          mul_nonneg xz.le (sub_nonneg.2 (hz'.le.trans hzy))])
    rw [one_div, Real.log_inv, show (27:ℝ) = 3 ^ 3 by norm_num, Real.log_pow] at this
    push_cast at this
    linarith

/-- `W > 2π/3` below `0.45`. -/
lemma third_aux {x y z : ℝ} (hz : 0 < z) (hzy : z ≤ y) (hyx : y ≤ x) (h1 : x + y + z = 1) (hx : x ≤ 0.45) :
    2 * Real.pi / 3 < clipped x + clipped y + clipped z := by
  have p' := Real.pi_lt_d6
  have c := clipped_nonneg z
  have cx := le_clipped (c := x) (by linarith) (by linarith)
  have cy := le_clipped (c := y) (by linarith) (by linarith)
  have cz := le_clipped hz (by linarith)
  have P : -(0.47157:ℝ) ≤ Real.log (0.45 * 0.4327 / (0.55 * 0.5673)) := by
    have h := Real.log_div_le_sum_range_add (x := 3910 / 16891) (by norm_num) (by norm_num) 5
    have e : Real.log (0.45 * 0.4327 / (0.55 * 0.5673)) =
        -Real.log ((1 + 3910 / 16891) / (1 - 3910 / 16891)) := by
      rw [← Real.log_inv]; norm_num
    norm_num [Finset.sum_range_succ] at h
    rw [e]; norm_num; linarith
  have Q : -(2.48985:ℝ) ≤ Real.log (0.45 * 0.4327 * 0.1173 / (0.55 * 0.5673 * 0.8827)) := by
    have h := log_lower (y := 557 / 18211) (by norm_num) (by norm_num) 3
    have e : Real.log (0.45 * 0.4327 * 0.1173 / (0.55 * 0.5673 * 0.8827)) =
        Real.log (0.45 * 0.4327 / (0.55 * 0.5673)) +
          (Real.log ((1 + 557 / 18211) / (1 - 557 / 18211)) - 3 * Real.log 2) := by
      rw [show 3 * Real.log 2 = Real.log (2 ^ 3) by rw [Real.log_pow]; norm_num,
        ← Real.log_div (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have := Real.log_two_lt_d9
    norm_num [Finset.sum_range_succ] at h
    rw [e]; norm_num at P ⊢; linarith
  by_cases hz' : z ≤ 0.1173
  · have := two_widths (x := x) (y := y) (P := 0.45 * 0.4327 / (0.55 * 0.5673)) (by linarith) (by linarith)
      (by linarith) (by linarith) (by norm_num) (by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
        nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 (hyx.trans hx))])
    linarith
  · push Not at hz'
    have := three_widths (x := x) (y := y) (z := z) (P := 0.45 * 0.4327 * 0.1173 / (0.55 * 0.5673 * 0.8827))
      (by linarith) (by linarith) hz h1 (by norm_num) (by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
        nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 (hyx.trans hx))])
    linarith

/-- Three numbers can be put in order. -/
lemma ordered {f : ℝ → ℝ} {m : ℝ} {P : ℝ → Prop}
    (h : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x + y + z = 1 → P x → m < f x + f y + f z)
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h1 : x + y + z = 1) (px : P x) (py : P y) (pz : P z) :
    m < f x + f y + f z := by
  rcases le_total x y with a | a <;> rcases le_total y z with b | b <;> rcases le_total x z with c | c
  · linarith [h z y x hx a b (by linarith) pz]
  · linarith [h z y x hx a b (by linarith) pz]
  · linarith [h y z x hx c b (by linarith) py]
  · linarith [h y x z hz c a (by linarith) py]
  · linarith [h z x y hy a c (by linarith) pz]
  · linarith [h x z y hy b c (by linarith) px]
  · linarith [h x y z hz b a (by linarith) px]
  · linarith [h x y z hz b a (by linarith) px]

section
variable {V : Type} {x : V → E} {F : Set (Finset V)} {v : V}

/-- The three squared cosines of an untouched base. -/
lemma three_csq (hF : Family x F v) {t : Finset V} (hU : Untouched x v t) (hb : IsBase x t) :
    ∃ a b c : V, (a ∈ t ∧ b ∈ t ∧ c ∈ t) ∧ (0 < csq (x a) (x v) ∧ 0 < csq (x b) (x v) ∧ 0 < csq (x c) (x v)) ∧
      csq (x a) (x v) + csq (x b) (x v) + csq (x c) (x v) = 1 ∧
      W x v t = clipped (csq (x a) (x v)) + clipped (csq (x b) (x v)) + clipped (csq (x c) (x v)) := by
  classical
  obtain ⟨c3, o⟩ := isBase_iff.1 hb
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 c3
  have nz := hF.rays.ne_zero
  have pos : ∀ i ∈ ({a, b, c} : Finset V), 0 < csq (x i) (x v) := fun i hi =>
    (csq_facts (nz v) (nz i) (hU i hi) (not_smul hF hU hb hi)).1
  refine ⟨a, b, c, by simp, ⟨pos a (by simp), pos b (by simp), pos c (by simp)⟩, ?_, ?_⟩
  · have := StarBases.norm_sq_frame (StarBases.norm_un (nz a)) (StarBases.norm_un (nz b)) (StarBases.norm_un (nz c))
      (StarBases.inner_un (o a (by simp) b (by simp) ab)) (StarBases.inner_un (o a (by simp) c (by simp) ac))
      (StarBases.inner_un (o b (by simp) c (by simp) bc)) (x v) (x v)
    have na := norm_ne_zero_iff.2 (nz a)
    have nb := norm_ne_zero_iff.2 (nz b)
    have nc := norm_ne_zero_iff.2 (nz c)
    have nv := norm_ne_zero_iff.2 (nz v)
    simp only [StarBases.un, inner_smul_right, real_inner_self_eq_norm_sq] at this
    unfold csq
    rw [real_inner_comm (x v) (x a), real_inner_comm (x v) (x b), real_inner_comm (x v) (x c)]
    field_simp at this ⊢
    linarith
  · unfold W
    rw [Finset.sum_insert (by simp [ab, ac]), Finset.sum_insert (by simp [bc]), Finset.sum_singleton]; ring

/-- `W > π/2` for every untouched base. -/
theorem W_half (hF : Family x F v) {t : Finset V} (hU : Untouched x v t) (hb : IsBase x t) :
    Real.pi / 2 < W x v t := by
  obtain ⟨a, b, c, -, ⟨pa, pb, pc⟩, s, e⟩ := three_csq hF hU hb
  rw [e]
  exact ordered (P := fun _ => True) (fun x y z h1 h2 h3 h4 _ => half_aux h1 h2 h3 h4) pa pb pc s trivial trivial trivial

/-- `W > 2π/3` if the squared cosines are at most `0.45`. -/
theorem W_third (hF : Family x F v) {t : Finset V} (hU : Untouched x v t) (hb : IsBase x t)
    (h : ∀ a ∈ t, csq (x a) (x v) ≤ 0.45) : 2 * Real.pi / 3 < W x v t := by
  obtain ⟨a, b, c, ⟨ma, mb, mc⟩, ⟨pa, pb, pc⟩, s, e⟩ := three_csq hF hU hb
  rw [e]
  exact ordered (P := fun y => y ≤ 0.45) (fun x y z h1 h2 h3 h4 h5 => third_aux h1 h2 h3 h4 h5) pa pb pc s
    (h a ma) (h b mb) (h c mc)

/-- **At most two or three without a high ray.**  General form of the results on three and four
untouched bases: `H` any set of untouched bases that have a ray with `cos² ≥ 0.883`, of any size; the
others are at most two, or at most three with `cos² ≤ 0.45` throughout. -/
theorem few_low (hF : Family x F v) (R : Finset (Finset V)) (hR : ∀ t ∈ R, IsBase x t ∧ Untouched x v t)
    (hcov : ∀ t ∈ F, Untouched x v t → t ∈ R ∨ ∃ a ∈ t, 0.883 ≤ csq (x a) (x v))
    (h : R.card ≤ 2 ∨ R.card ≤ 3 ∧ ∀ t ∈ R, ∀ a ∈ t, csq (x a) (x v) ≤ 0.45) : ¬Forces x F v := by
  have p := Real.pi_pos
  refine arcTest x F v hF R hR hcov ?_
  rcases R.eq_empty_or_nonempty with e | ne
  · rw [e]; simpa using p
  rcases h with h | ⟨h, h'⟩
  · refine lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty ne fun t ht =>
      (by linarith [W_half hF (hR t ht).2 (hR t ht).1] : Real.pi - W x v t < Real.pi / 2)) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (R.card : ℝ) ≤ 2 := by exact_mod_cast h
    nlinarith
  · refine lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty ne fun t ht =>
      (by linarith [W_third hF (hR t ht).2 (hR t ht).1 (h' t ht)] : Real.pi - W x v t < Real.pi / 3)) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (R.card : ℝ) ≤ 3 := by exact_mod_cast h
    nlinarith

/-- A set of untouched bases of bounded size without `k` of them, as a finite list. -/
lemma exists_list (hF : Family x F v) {n : ℕ} (h : {t ∈ F | Untouched x v t}.encard ≤ n)
    (D : Finset (Finset V)) (hD : ∀ t ∈ D, t ∈ F ∧ Untouched x v t) :
    ∃ R : Finset (Finset V), (∀ t ∈ R, (IsBase x t ∧ Untouched x v t) ∧ t ∈ F ∧ t ∉ D) ∧
      (∀ t ∈ F, Untouched x v t → t ∈ R ∨ t ∈ D) ∧ R.card + D.card ≤ n := by
  classical
  have fin : {t ∈ F | Untouched x v t}.Finite := Set.finite_of_encard_le_coe h
  have m : ∀ t, t ∈ fin.toFinset ↔ t ∈ F ∧ Untouched x v t := fun t => by simp
  refine ⟨fin.toFinset \ D, fun t ht => ?_, fun t ht hU => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ht
    exact ⟨⟨(hF.misses t ((m t).1 h1).1).1, ((m t).1 h1).2⟩, ((m t).1 h1).1, h2⟩
  · by_cases hd : t ∈ D
    · exact Or.inr hd
    · exact Or.inl (Finset.mem_sdiff.2 ⟨(m t).2 ⟨ht, hU⟩, hd⟩)
  · rw [Finset.card_sdiff_add_card_eq_card fun t ht => (m t).2 (hD t ht)]
    rw [fin.encard_eq_coe_toFinset_card] at h
    exact_mod_cast h

/-- **Three untouched bases** (math-model 007, second bullet, slightly sharper). -/
theorem threeUntouched : ThreeUntouched := by
  classical
  intro V x F v hF h hf
  constructor
  · by_contra hc
    push Not at hc
    obtain ⟨R, h1, h2, h3⟩ := exists_list hF (n := 3) (by exact_mod_cast h) ∅ (by simp)
    exact few_low hF R (fun t ht => (h1 t ht).1) (fun t ht hU => Or.inl (by simpa using h2 t ht hU))
      (Or.inr ⟨by simpa using h3, fun t ht => hc t (h1 t ht).2.1 (h1 t ht).1.2⟩) hf
  · intro t ht hU a ha
    by_contra hc
    obtain ⟨R, h1, h2, h3⟩ := exists_list hF (n := 3) (by exact_mod_cast h) {t} (by simp [ht, hU])
    refine few_low hF R (fun t ht => (h1 t ht).1) (fun s hs hU => (h2 s hs hU).imp_right fun e => ?_)
      (Or.inl (by rw [Finset.card_singleton] at h3; omega)) hf
    rw [Finset.mem_singleton.1 e]; exact ⟨a, ha, not_lt.1 hc⟩

/-- **Four untouched bases** (math-model 007, third bullet). -/
theorem fourUntouched : FourUntouched := by
  classical
  intro V x F v hF h t ht hU hi hh
  rcases hh with hh | ⟨s, hs, hU', ne, hi'⟩
  · obtain ⟨R, h1, h2, h3⟩ := exists_list hF (n := 4) (by exact_mod_cast h) {t} (by simp [ht, hU])
    exact few_low hF R (fun t ht => (h1 t ht).1)
      (fun s hs hU => (h2 s hs hU).imp_right fun e => by rw [Finset.mem_singleton.1 e]; exact hi)
      (Or.inr ⟨by rw [Finset.card_singleton] at h3; omega, fun s hs => hh s (h1 s hs).2.1 (h1 s hs).1.2 (by simpa using (h1 s hs).2.2)⟩)
  · obtain ⟨R, h1, h2, h3⟩ := exists_list hF (n := 4) (by exact_mod_cast h) {s, t} (by
      rintro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact ⟨hs, hU'⟩
      · rw [Finset.mem_singleton.1 hr]; exact ⟨ht, hU⟩)
    rw [Finset.card_pair ne] at h3
    refine few_low hF R (fun t ht => (h1 t ht).1) (fun r hr hU => (h2 r hr hU).imp_right fun e => ?_)
      (Or.inl (by omega))
    rcases Finset.mem_insert.1 e with rfl | e
    · exact hi'
    · rw [Finset.mem_singleton.1 e]; exact hi

end

end Independent
