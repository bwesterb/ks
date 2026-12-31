import EqualPairs.Checks
import ParityBlocks.Example25

/-!
# The eight configurations exist (057zzbd, the table)

READ THIS.  `described`: from the finite checks to the statements on real rays.  `eightExist`: all eight.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used row)
open ParityBlocks

namespace EqualPairs

variable {D : Config} {g : List (List (Fin 25))} {θ : ℝ}

theorem inner_ray (h : D.Root θ) (v w : Fin 25) : ⟪D.ray θ v, D.ray θ w⟫_ℝ = ev θ (D.dotL v w) := by
  have s0 := Real.mul_self_sqrt h.2.1.le
  have s1 := Real.mul_self_sqrt h.2.2.1.le
  have s2 := Real.mul_self_sqrt h.2.2.2.le
  rw [inner3]; simp only [Config.ray, Config.dotL, ev_rem h.1, ev_addL, ev_mulL]
  simp
  linear_combination (ev θ (D.coord v 0) * ev θ (D.coord w 0)) * s0 + (ev θ (D.coord v 1) * ev θ (D.coord w 1)) * s1 + (ev θ (D.coord v 2) * ev θ (D.coord w 2)) * s2

theorem iff_right (C : Checked D g) (I : Irr D.q) (h : D.Root θ) (v w : Fin 25) (vw : v ≠ w) : ⟪D.ray θ v, D.ray θ w⟫_ℝ = 0 ↔ D.right v w = true := by
  rw [inner_ray h, zero_iff I h.1 (C.short v w), C.dots v w vw]

theorem adj_right (C : Checked D g) (I : Irr D.q) (h : D.Root θ) (v w : Fin 25) : (orthGraph (D.ray θ)).Adj v w ↔ D.right v w = true := by
  constructor
  · exact fun k => (iff_right C I h v w k.1).1 k.2
  · intro k
    have vw : v ≠ w := by
      rintro rfl
      rw [C.loop] at k; exact absurd k (by decide)
    exact ⟨vw, (iff_right C I h v w vw).2 k⟩

/-- **A solution of the homogeneous parity equations** has an even number of 1s on every boundary. -/
theorem even_boundary {V : Type} [DecidableEq V] {T : Finset (Finset V)} {S : Finset V} (h : ∀ t ∈ T, Even (S ∩ t).card) : Even (S ∩ boundary T).card := by
  have e : ∑ v ∈ S, mult T v = ∑ t ∈ T, (S ∩ t).card := by
    simp only [mult, card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => by rw [← card_filter, filter_mem_eq_inter]
  rw [show S ∩ boundary T = S.filter fun v => Odd (mult T v) by ext v; rw [mem_inter, mem_filter, mem_boundary], ← Finset.even_sum_iff_even_card_odd, e]
  exact Finset.even_sum _ fun t ht => h t ht

theorem hom_value {q A B : List ℤ} (hq : ev θ (q ++ [1]) = 0) {c : ℝ} (e : ev θ A = c * ev θ B) : ∀ l, ev θ B * ev θ (Config.hom q A B l).1 = ev θ (Config.hom q A B l).2 * ev c l
  | [] => by simp [Config.hom]
  | a :: l => by
    have := hom_value hq e l
    simp only [Config.hom, ev_rem hq, ev_addL, ev_smL, ev_mulL, ev_cons, e]
    linear_combination c * ev θ B * this

theorem hom_pos {q A B : List ℤ} (hq : ev θ (q ++ [1]) = 0) (hB : ev θ B ≠ 0) : ∀ l, ev θ (Config.hom q A B l).2 ≠ 0
  | [] => by simp [Config.hom]
  | a :: l => by simp only [Config.hom, ev_rem hq, ev_mulL]; exact mul_ne_zero hB (hom_pos hq hB l)

/-- **From the checks to the rays.** -/
theorem described (C : Checked D g) (I : Irr D.q) (n1 : ev 1 D.angle ≠ 0) (uniq : ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → ev a D.angle = 0 → ev b D.angle = 0 → a = b) (h : D.Root θ) : Described D θ := by
  have A := adj_right C I h
  have R : RealRays (D.ray θ) := rays_of (iff_right C I h) C.far C.apart
  have e := colourings_eq C.table A C.ok
  have cl := clique_iff C.table A
  have ev' : ∀ T, Bases (D.ray θ) T → ∀ s ∈ g, Even (s.toFinset ∩ boundary T).card := fun T hT s hs => even_boundary fun t ht => by
    obtain ⟨r, hr, rfl⟩ := mem_fam.1 ((cl t).1 (hT t ht))
    exact Nat.even_iff.2 (C.even s hs r hr)
  have bd : boundary (fam D.bases) = {0, 1} := by
    ext v; rw [mem_boundary, C.once, mem_insert, mem_singleton]
    split_ifs with k <;> simp [k]
  have p0 : 0 < ⟪D.ray θ 0, D.ray θ 0⟫_ℝ := real_inner_self_pos.2 (R.1 0)
  have p1 : 0 < ⟪D.ray θ 1, D.ray θ 1⟫_ℝ := real_inner_self_pos.2 (R.1 1)
  have pp := mul_pos p0 p1
  have c01 := C.zero_one
  have ang : 0 < cosSq (D.ray θ 0) (D.ray θ 1) ∧ cosSq (D.ray θ 0) (D.ray θ 1) < 1 ∧ ev (cosSq (D.ray θ 0) (D.ray θ 1)) D.angle = 0 := by
    set c := cosSq (D.ray θ 0) (D.ray θ 1) with hc
    have n : ⟪D.ray θ 0, D.ray θ 1⟫_ℝ ≠ 0 := fun k => by rw [(iff_right C I h 0 1 (by decide)).1 k] at c01; exact absurd c01 (by decide)
    have num : ev θ D.num = ⟪D.ray θ 0, D.ray θ 1⟫_ℝ ^ 2 := by rw [Config.num, ev_rem h.1, ev_mulL, ← inner_ray h, sq]
    have den : ev θ D.den = ⟪D.ray θ 0, D.ray θ 0⟫_ℝ * ⟪D.ray θ 1, D.ray θ 1⟫_ℝ := by rw [Config.den, ev_rem h.1, ev_mulL, ← inner_ray h, ← inner_ray h]
    have ec : ev θ D.num = c * ev θ D.den := by rw [num, den, hc, cosSq, div_mul_cancel₀ _ pp.ne']
    have r0 : ev c D.angle = 0 := by
      have k := hom_value h.1 ec D.angle
      rw [ev_isZero C.root, mul_zero] at k
      exact (mul_eq_zero.1 k.symm).resolve_left (hom_pos h.1 (by rw [den]; exact pp.ne') _)
    refine ⟨div_pos (by positivity) pp, lt_of_le_of_ne ((div_le_one pp).2 ?_) fun k => n1 (k ▸ r0), r0⟩
    have := real_inner_mul_inner_self_le (D.ray θ 0) (D.ray θ 1)
    rwa [sq]
  refine ⟨R, iff_right C I h, cl, C.sixteen, C.once, ?_, fun T hT c => ?_, fun T hT c => ?_, fun S hS => ?_, ?_, ?_, fun s => ⟨fun ⟨a, b, c⟩ => uniq _ _ a b ang.1 ang.2.1 c ang.2.2, ?_⟩⟩
  · ext v
    rw [Finset.sum_apply]
    have : ∑ t ∈ fam D.bases, row t v = (mult (fam D.bases) v : ZMod 2) := by simp only [row, mult]; rw [sum_boole]
    rw [this, C.once, row]
    simp only [mem_insert, mem_singleton]
    split_ifs
    · simp
    · decide
  · obtain ⟨v, w, vw, k⟩ := card_eq_two.1 c
    rcases C.apart' v w vw with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨s, hs, n⟩
    · exact k
    · rw [k, pair_comm]
    · exfalso
      have := ev' T hT s hs
      rw [k] at this
      by_cases h1 : v ∈ s <;> by_cases h2 : w ∈ s <;> simp [h1, h2, inter_insert_of_mem, inter_insert_of_notMem, inter_singleton_of_mem, inter_singleton_of_notMem] at this n
  · obtain ⟨v, k⟩ := card_eq_one.1 c
    obtain ⟨s, hs, hv⟩ := C.hit v
    have := ev' T hT s hs
    rw [k, inter_singleton_of_mem (by simpa using hv)] at this
    simp at this
  · exact agree (T := fam D.bases) (fun t ht => hS.1 t ((cl t).2 ht)) (by decide) bd (by rw [C.sixteen]; decide)
  · rw [count_part e]; exact C.zeros
  · rw [count_part e]; exact C.ones
  · rintro rfl; exact ang

/-! ### The eight -/

open Polynomial in
theorem poly_append : ∀ q : List ℤ, poly (q ++ [1]) = X ^ q.length + poly q
  | [] => by simp [poly]
  | a :: q => by rw [List.cons_append, poly_cons, poly_append q, poly_cons, List.length_cons]; ring

theorem monic_deg {q : List ℤ} (h : q ≠ []) : (poly (q ++ [1])).Monic ∧ (poly (q ++ [1])).natDegree = q.length := by
  have d := (poly_deg q).resolve_right h
  rw [poly_append]
  refine ⟨Polynomial.monic_X_pow_add d, ?_⟩
  rw [Polynomial.natDegree_eq_of_degree_eq_some]
  rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), Polynomial.degree_X_pow]

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

local macro "irr2" p:term : tactic => `(tactic| exact irr_small $p (monic_deg (by decide)).1 (monic_deg (by decide)).2 (by decide) (by decide) (by decide))

open Polynomial in
theorem irr_quartic {a b c d : ℤ} (h : (a : ZMod 2) = 1 ∧ (b : ZMod 2) = 1 ∧ (c : ZMod 2) = 1 ∧ (d : ZMod 2) = 1) : Irr [a, b, c, d] := by
  have e : poly ([a, b, c, d] ++ [1]) = X ^ 4 + C d * X ^ 3 + C c * X ^ 2 + C b * X + C a := by simp only [List.cons_append, List.nil_append, poly, List.foldr]; simp only [C_1]; ring
  refine irr_of 2 (monic_deg (by simp)).1 (monic_deg (by simp)).2 ?_
  rw [e]
  have k : (X ^ 4 + C d * X ^ 3 + C c * X ^ 2 + C b * X + C a : ℤ[X]).map (Int.castRingHom (ZMod 2)) = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    have h1 : Int.castRingHom (ZMod 2) a = 1 := h.1; have h2 : Int.castRingHom (ZMod 2) b = 1 := h.2.1; have h3 : Int.castRingHom (ZMod 2) c = 1 := h.2.2.1; have h4 : Int.castRingHom (ZMod 2) d = 1 := h.2.2.2
    rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, map_C, map_C, h1, h2, h3, h4]
    simp only [Polynomial.map_pow, map_X, C_1, one_mul]
  rw [k]
  have dg2 : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 4 := by compute_degree!
  have m2 : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by monicity!
  rw [m2.irreducible_iff_natDegree']
  refine ⟨fun k => by rw [k] at dg2; simp at dg2, fun f g hf hg fg hd => ?_⟩
  rw [dg2, Finset.mem_Ioc] at hd
  have sum := hf.natDegree_mul hg
  rw [fg, dg2] at sum
  have coef : ∀ n, (f * g).coeff n = (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).coeff n := fun n => by rw [fg]
  rcases (by omega : g.natDegree = 1 ∨ g.natDegree = 2) with g1 | g2
  · have eg : g = X + C (g.coeff 0) := by rw [hg.eq_X_add_C g1]; simp
    have := congrArg (eval (-(g.coeff 0))) fg
    rw [eval_mul, eg] at this
    simp only [eval_add, eval_X, eval_C, eval_pow, eval_one, coeff_add, coeff_X_zero, coeff_C_zero, zero_add, neg_add_cancel, mul_zero] at this
    generalize g.coeff 0 = r at this
    revert r; decide
  · have f2 : f.natDegree = 2 := by omega
    have eg := hg.as_sum; have ef := hf.as_sum
    rw [g2] at eg; rw [f2] at ef
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one] at eg ef
    generalize g.coeff 0 = r at eg; generalize g.coeff 1 = s at eg; generalize f.coeff 0 = u at ef; generalize f.coeff 1 = v at ef
    have p : (X ^ 4 + C (v + s) * X ^ 3 + C (u + r + v * s) * X ^ 2 + C (u * s + v * r) * X + C (u * r) : (ZMod 2)[X]) = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
      rw [← fg, ef, eg]; simp only [C_add, C_mul]; ring
    have c0 := congrArg (fun p => coeff p 0) p; have c1 := congrArg (fun p => coeff p 1) p; have c2 := congrArg (fun p => coeff p 2) p; have c3 := congrArg (fun p => coeff p 3) p
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one] at c0 c1 c2 c3
    norm_num at c0 c1 c2 c3
    clear eg ef p
    revert r s u v; decide

theorem irr5 : Irr list5.q := by change Irr [-16, 0, 4]; irr2 3
theorem irr6 : Irr list6.q := by change Irr [-147, -49, 1]; irr2 5
theorem irr7 : Irr list7.q := irr_quartic (by decide)
theorem irr8 : Irr list8.q := by change Irr [-48, -4]; irr2 5
theorem irr9 : Irr list9.q := by change Irr [192, -80, -12]; irr2 5
theorem irr10 : Irr list10.q := by change Irr [-3, 5, -4]; irr2 2
theorem irr11 : Irr list11.q := irr_quartic (by decide)
theorem irr16 : Irr list16.q := by change Irr [18, -10]; irr2 5

theorem irr : ∀ i, Irr (config i).q
  | 0 => irr5
  | 1 => irr6
  | 2 => irr7
  | 3 => irr8
  | 4 => irr9
  | 5 => irr10
  | 6 => irr11
  | 7 => irr16

theorem angle_one : ∀ i, ev 1 (config i).angle ≠ 0 := by
  intro i; fin_cases i <;> simp [config, list5, list6, list7, list8, list9, list10, list11, list16, ev] <;> norm_num

/-- Two different roots in (0,1) are impossible. -/
theorem angle_unique : ∀ i, ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → ev a (config i).angle = 0 → ev b (config i).angle = 0 → a = b := by
  intro i a b a0 a1 b0 b1 ea eb
  by_contra n
  have s := sub_ne_zero.2 n
  have ab := mul_pos a0 b0
  have aa := mul_pos a0 a0
  have bb := mul_pos b0 b0
  have la : a * a < 1 := by nlinarith
  have lb : b * b < 1 := by nlinarith
  have lab : a * b < 1 := by nlinarith
  fin_cases i <;> simp [config, list5, list6, list7, list8, list9, list10, list11, list16, ev] at ea eb
  · have : (a - b) * (4899 + 109 * (a + b) + (a * a + a * b + b * b)) = 0 := by linear_combination ea - eb
    have := (mul_eq_zero.1 this).resolve_left s; nlinarith
  · have : (a - b) * (507 - 139 * (a + b) + 9 * (a * a + a * b + b * b)) = 0 := by linear_combination ea - eb
    have := (mul_eq_zero.1 this).resolve_left s; nlinarith
  · have : (a - b) * (-20380 + 2990 * (a + b) - 108 * (a * a + a * b + b * b) + (a + b) * (a * a + b * b)) = 0 := by linear_combination ea - eb
    have := (mul_eq_zero.1 this).resolve_left s
    have : (a + b) * (a * a + b * b) ≤ 4 := by nlinarith [mul_nonneg (add_nonneg a0.le b0.le) (sub_nonneg.2 (add_le_add la.le lb.le))]
    nlinarith
  · have : (a - b) * (-58 + 9 * (a + b)) = 0 := by linear_combination ea - eb
    have := (mul_eq_zero.1 this).resolve_left s; nlinarith
  · have : (a - b) * (835 - 67 * (a + b) + (a * a + a * b + b * b)) = 0 := by linear_combination ea - eb
    have := (mul_eq_zero.1 this).resolve_left s; nlinarith
  · have : (a - b) * (27 + 29 * (a + b) + 9 * (a * a + a * b + b * b)) = 0 := by linear_combination ea - eb
    have := (mul_eq_zero.1 this).resolve_left s; nlinarith
  · have : (a - b) * (-20380 + 2990 * (a + b) - 108 * (a * a + a * b + b * b) + (a + b) * (a * a + b * b)) = 0 := by linear_combination ea - eb
    have := (mul_eq_zero.1 this).resolve_left s
    have : (a + b) * (a * a + b * b) ≤ 4 := by nlinarith [mul_nonneg (add_nonneg a0.le b0.le) (sub_nonneg.2 (add_le_add la.le lb.le))]
    nlinarith
  · exact s (by linarith)

/-- A root between two numbers. -/
theorem root_between (f : ℝ → ℝ) (c : Continuous f) (a b : ℝ) (ab : a ≤ b) (h : f a ≤ 0 ∧ 0 ≤ f b ∨ 0 ≤ f a ∧ f b ≤ 0) : ∃ x, a ≤ x ∧ x ≤ b ∧ f x = 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨x, hx, e⟩ := intermediate_value_Icc ab c.continuousOn ⟨h1, h2⟩; exact ⟨x, hx.1, hx.2, e⟩
  · obtain ⟨x, hx, e⟩ := intermediate_value_Icc' ab c.continuousOn ⟨h2, h1⟩; exact ⟨x, hx.1, hx.2, e⟩

theorem ev_continuous : ∀ l : List ℤ, Continuous fun x : ℝ => ev x l
  | [] => by simp only [ev_nil]; exact continuous_const
  | a :: l => by simp only [ev_cons]; exact continuous_const.add (continuous_id.mul (ev_continuous l))

theorem exists_root : ∀ i, ∃ θ, (config i).Root θ := by
  have rt : ∀ (D : Config) (a b : ℝ), a ≤ b → (ev a (D.q ++ [1]) ≤ 0 ∧ 0 ≤ ev b (D.q ++ [1]) ∨ 0 ≤ ev a (D.q ++ [1]) ∧ ev b (D.q ++ [1]) ≤ 0) → (∀ x, a ≤ x → x ≤ b → 0 < ev x (D.form 0) ∧ 0 < ev x (D.form 1) ∧ 0 < ev x (D.form 2)) →
      ∃ θ, D.Root θ := fun D a b ab h p => by
    obtain ⟨x, h1, h2, h3⟩ := root_between _ (ev_continuous (D.q ++ [1])) a b ab h; exact ⟨x, h3, p x h1 h2⟩
  intro i; fin_cases i
  · refine rt list5 1 2 (by norm_num) (Or.inl ?_) fun x h1 h2 => ?_ <;> simp [list5, Config.form, ev] <;> first | (norm_num; done) | (norm_num; linarith) | (constructor <;> nlinarith)
  · refine rt list6 7 8 (by norm_num) (Or.inl ?_) fun x h1 h2 => ?_ <;> simp [list6, Config.form, ev] <;> first | (norm_num; done) | (norm_num; linarith) | (constructor <;> nlinarith)
  · refine rt list7 (97/10) (972/100) (by norm_num) (Or.inl ?_) fun x h1 h2 => ?_ <;> simp [list7, Config.form, ev] <;> first | (norm_num; done) | (norm_num; linarith) | (constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (by linarith : (0:ℝ) ≤ x), mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2)])
  · refine rt list8 9 10 (by norm_num) (Or.inl ?_) fun x h1 h2 => ?_ <;> simp [list8, Config.form, ev] <;> first | (norm_num; done) | (norm_num; linarith) | (constructor <;> nlinarith)
  · refine rt list9 1 2 (by norm_num) (Or.inr ?_) fun x h1 h2 => ?_ <;> simp [list9, Config.form, ev] <;> first | (norm_num; done) | (norm_num; linarith) | (constructor <;> nlinarith)
  · refine rt list10 2 3 (by norm_num) (Or.inl ?_) fun x h1 h2 => ?_ <;> simp [list10, Config.form, ev] <;> first | (norm_num; done) | (norm_num; linarith) | (constructor <;> nlinarith)
  · refine rt list11 (794/100) 8 (by norm_num) (Or.inl ?_) fun x h1 h2 => ?_ <;> simp [list11, Config.form, ev] <;> first | (norm_num; done) | (norm_num; linarith) | (constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (by linarith : (0:ℝ) ≤ x), mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2)])
  · refine rt list16 7 8 (by norm_num) (Or.inl ?_) fun x h1 h2 => ?_ <;> simp [list16, Config.form, ev] <;> first | (norm_num; done) | linarith

/-- **057zzbd, the table.** -/
theorem eightExist : EightExist := fun i => ⟨exists_root i, fun _ h => described (checked i) (irr i) (angle_one i) (angle_unique i) h⟩

end EqualPairs
