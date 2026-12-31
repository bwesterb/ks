import CubicCurve.Pairs
import CubicCurve.Closest
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Every zero frame has exactly one selected ray

For any number `n` of points: a zero frame is an orthogonal basis of the space of functions of mean
zero (so `n - 1` functions) in which the product of any three different members has mean zero.
Direct proof, without generic frames and limits (section 5 of the text).
-/

set_option linter.unusedSectionVars false

namespace CubicCurve

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ι → ℝ} {o : ι}

/-- A zero frame on any number of points. -/
structure ZeroFrame (p : ι → ℝ) (f : κ → ι → ℝ) : Prop where
  card : Fintype.card κ + 1 = Fintype.card ι
  ne_zero : ∀ a, f a ≠ 0
  mean_zero : ∀ a, mean p (f a) = 0
  orth : ∀ a b, a ≠ b → mean p (f a * f b) = 0
  zero : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → mean p (f a * f b * f c) = 0

theorem mean_sum {α : Type*} (p : ι → ℝ) (s : Finset α) (g : α → ι → ℝ) :
    mean p (∑ a ∈ s, g a) = ∑ a ∈ s, mean p (g a) := by
  simp only [mean, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_sq_pos (hp : IsWeight p) {f : ι → ℝ} (hf : f ≠ 0) : 0 < mean p (f * f) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hp.pos i).le (mul_self_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (hp.pos i) (mul_self_pos.2 hi)⟩

/-- The constant 1 and the members of the frame. -/
def withOne (f : κ → ι → ℝ) : Option κ → ι → ℝ
  | none => 1
  | some a => f a

theorem ZeroFrame.basis_orth (hp : IsWeight p) {f : κ → ι → ℝ} (h : ZeroFrame p f) :
    (∀ a b, a ≠ b → mean p (withOne f a * withOne f b) = 0) ∧
      ∀ a, mean p (withOne f a * withOne f a) ≠ 0 := by
  constructor
  · rintro (_ | a) (_ | b) hab
    · exact absurd rfl hab
    · simpa [withOne] using h.mean_zero b
    · simpa [withOne] using h.mean_zero a
    · exact h.orth a b fun e => hab (by rw [e])
  · rintro (_ | a)
    · simp [withOne, mean, hp.sum_one]
    · exact (mean_sq_pos hp (h.ne_zero a)).ne'

/-- A function of mean zero orthogonal to the frame is 0. -/
theorem ZeroFrame.complete (hp : IsWeight p) {f : κ → ι → ℝ} (h : ZeroFrame p f) {k : ι → ℝ}
    (h0 : mean p k = 0) (h1 : ∀ a, mean p (k * f a) = 0) : k = 0 := by
  classical
  obtain ⟨ho, hn⟩ := h.basis_orth hp
  have li : LinearIndependent ℝ (withOne f) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have e : mean p ((∑ b, c b • withOne f b) * withOne f a) = 0 := by
      rw [hc]; simp [mean]
    rw [Finset.sum_mul, mean_sum, Finset.sum_eq_single a] at e
    · rw [mean_smul_mul] at e
      exact (mul_eq_zero.1 e).resolve_right (hn a)
    · intro b _ hb
      rw [mean_smul_mul, ho b a hb, mul_zero]
    · exact fun ha => absurd (Finset.mem_univ a) ha
  have sp := li.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_option, h.card, Module.finrank_fintype_fun_eq_card])
  have all : ∀ x ∈ Submodule.span ℝ (Set.range (withOne f)), mean p (k * x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rcases a with _ | a
      · simpa [withOne] using h0
      · exact h1 a
    | zero => simp [mean]
    | add x y _ _ hx hy => rw [mul_add, mean_add, hx, hy, add_zero]
    | smul t x _ hx => rw [mean_mul_smul, hx, mul_zero]
  by_contra hk
  exact (mean_sq_pos hp hk).ne' (all k (sp ▸ Submodule.mem_top))

/-- At every other point some member has the sign opposite to its sign at `o`. -/
theorem ZeroFrame.exists_neg (hp : IsWeight p) {f : κ → ι → ℝ} (h : ZeroFrame p f) {i : ι}
    (hi : i ≠ o) : ∃ a, f a o * f a i < 0 := by
  classical
  have key : (∑ a, (f a o / mean p (f a * f a)) • f a) - (Pi.single o (1 / p o) - 1) = 0 := by
    refine h.complete hp ?_ fun b => ?_
    · rw [sub_eq_add_neg, ← neg_one_smul ℝ, mean_add, mean_smul, mean_sum]
      have e1 : ∀ a ∈ Finset.univ, mean p ((f a o / mean p (f a * f a)) • f a) = 0 := fun a _ => by
        rw [mean_smul, h.mean_zero, mul_zero]
      rw [Finset.sum_eq_zero e1]
      have : mean p (Pi.single o (1 / p o) - 1) = 0 := by
        simp only [mean, Pi.sub_apply, Pi.one_apply, mul_sub, mul_one, Finset.sum_sub_distrib,
          hp.sum_one, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        field_simp [(hp.pos o).ne']
        ring
      rw [this]; ring
    · rw [sub_mul, sub_eq_add_neg, ← neg_one_smul ℝ, mean_add, mean_smul, Finset.sum_mul, mean_sum,
        Finset.sum_eq_single b]
      · have : mean p ((Pi.single o (1 / p o) - 1) * f b) = f b o := by
          have hb := h.mean_zero b
          unfold mean at hb
          simp only [mean, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, sub_mul, one_mul, mul_sub,
            Finset.sum_sub_distrib, hb, Pi.single_apply, mul_ite, ite_mul, zero_mul, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          field_simp [(hp.pos o).ne']
          ring
        rw [this, mean_smul_mul]
        field_simp [(mean_sq_pos hp (h.ne_zero b)).ne']
        ring
      · intro a _ hab
        rw [mean_smul_mul, h.orth a b hab, mul_zero]
      · exact fun hb => absurd (Finset.mem_univ b) hb
  have e := congrFun key i
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hi,
    ite_false, Pi.one_apply, Pi.zero_apply] at e
  by_contra hn
  push Not at hn
  have : 0 ≤ ∑ a, f a o / mean p (f a * f a) * f a i := Finset.sum_nonneg fun a _ => by
    rw [div_mul_eq_mul_div]
    exact div_nonneg (hn a) (mean_sq_pos hp (h.ne_zero a)).le
  linarith

/-- The member `a`, scaled to the value 1 at `o`. -/
noncomputable def scaled (o : ι) (f : κ → ι → ℝ) (a : κ) : ι → ℝ := (f a o)⁻¹ • f a

/-- The coefficient of `b` in the product of `a` and `b`. -/
noncomputable def coeff (p : ι → ℝ) (o : ι) (f : κ → ι → ℝ) (a b : κ) : ℝ :=
  mean p (scaled o f a * scaled o f b * scaled o f b) / mean p (scaled o f b * scaled o f b)

section
variable {f : κ → ι → ℝ}

theorem scaled_o {a : κ} (ha : f a o ≠ 0) : scaled o f a o = 1 := by
  simp [scaled, ha]

theorem scaled_sq_pos (hp : IsWeight p) {a : κ} (ha : f a o ≠ 0) :
    0 < mean p (scaled o f a * scaled o f a) :=
  mean_sq_pos hp fun e => by simpa [scaled_o ha] using congrFun e o

theorem ZeroFrame.scaled_mean (h : ZeroFrame p f) (a : κ) : mean p (scaled o f a) = 0 := by
  rw [scaled, mean_smul, h.mean_zero, mul_zero]

theorem ZeroFrame.scaled_orth (h : ZeroFrame p f) {a b : κ} (hab : a ≠ b) :
    mean p (scaled o f a * scaled o f b) = 0 := by
  rw [scaled, scaled, mean_smul_mul, mean_mul_smul, h.orth a b hab, mul_zero, mul_zero]

/-- The product of two members lies in their span. -/
theorem ZeroFrame.product (hp : IsWeight p) (h : ZeroFrame p f) {a b : κ} (hab : a ≠ b) :
    scaled o f a * scaled o f b =
      coeff p o f b a • scaled o f a + coeff p o f a b • scaled o f b := by
  by_cases ha : f a o = 0
  · simp [coeff, scaled, ha, mean]
  by_cases hb : f b o = 0
  · simp [coeff, scaled, hb, mean]
  refine sub_eq_zero.1 (h.complete hp ?_ fun c => ?_)
  · rw [sub_eq_add_neg, ← neg_one_smul ℝ, mean_add, mean_smul, mean_add, mean_smul, mean_smul,
      h.scaled_orth hab, h.scaled_mean, h.scaled_mean]
    ring
  · have ex : mean p ((scaled o f a * scaled o f b - (coeff p o f b a • scaled o f a +
        coeff p o f a b • scaled o f b)) * f c) = mean p (scaled o f a * scaled o f b * f c) -
        (coeff p o f b a * mean p (scaled o f a * f c) +
          coeff p o f a b * mean p (scaled o f b * f c)) := by
      rw [sub_mul, sub_eq_add_neg, ← neg_one_smul ℝ, mean_add, mean_smul, add_mul, mean_add,
        mean_smul_mul, mean_smul_mul]
      ring
    rw [ex]
    have sc : ∀ k : ι → ℝ, ∀ d, f d o ≠ 0 → mean p (k * f d) = f d o * mean p (k * scaled o f d) := by
      intro k d hd
      rw [scaled, mean_mul_smul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    by_cases hca : c = a
    · subst hca
      have hq := (scaled_sq_pos hp ha).ne'
      have e : mean p (scaled o f c * scaled o f b * scaled o f c) =
          coeff p o f b c * mean p (scaled o f c * scaled o f c) := by
        rw [coeff, div_mul_cancel₀ _ hq, mul_comm (scaled o f c) (scaled o f b)]
      rw [sc _ c ha, sc _ c ha, sc _ c ha, h.scaled_orth hab.symm, e]
      ring
    by_cases hcb : c = b
    · subst hcb
      have hq := (scaled_sq_pos hp hb).ne'
      have e : mean p (scaled o f a * scaled o f c * scaled o f c) =
          coeff p o f a c * mean p (scaled o f c * scaled o f c) := by
        rw [coeff, div_mul_cancel₀ _ hq]
      rw [sc _ c hb, sc _ c hb, sc _ c hb, h.scaled_orth hab, e]
      ring
    · have e1 : mean p (scaled o f a * f c) = 0 := by
        rw [scaled, mean_smul_mul, h.orth a c (Ne.symm hca), mul_zero]
      have e2 : mean p (scaled o f b * f c) = 0 := by
        rw [scaled, mean_smul_mul, h.orth b c (Ne.symm hcb), mul_zero]
      have e3 : mean p (scaled o f a * scaled o f b * f c) = 0 := by
        rw [scaled, scaled, smul_mul_smul_comm, mean_smul_mul,
          h.zero a b c hab (Ne.symm hca) (Ne.symm hcb), mul_zero]
      rw [e1, e2, e3]; ring

theorem ZeroFrame.coherent (hp : IsWeight p) (h : ZeroFrame p f) (S : Finset κ)
    (hS : ∀ a ∈ S, f a o ≠ 0) : Coherent S (coeff p o f) := by
  have fl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → coeff p o f a b + coeff p o f b a = 1 := by
    intro a ha b hb hab
    have e := congrFun (h.product (o := o) hp hab) o
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, scaled_o (hS a ha),
      scaled_o (hS b hb), mul_one] at e
    linarith
  refine ⟨fl, fun a ha b hb c hc hab hac hbc => ?_⟩
  -- two ways to compute the mean of `a a b c`
  have e1 : mean p ((scaled o f a * scaled o f b) * (scaled o f a * scaled o f c)) =
      coeff p o f b a * coeff p o f c a * mean p (scaled o f a * scaled o f a) := by
    rw [h.product hp hab, h.product hp hac]
    simp only [add_mul, mul_add, mean_add, mean_smul_mul, mean_mul_smul, h.scaled_orth hac,
      h.scaled_orth hab.symm, h.scaled_orth hbc]
    ring
  have sq : ∀ x, x ≠ a → mean p (scaled o f a * scaled o f a * scaled o f x) =
      coeff p o f x a * mean p (scaled o f a * scaled o f a) := by
    intro x hx
    rw [mul_assoc, h.product hp hx.symm]
    simp only [mul_add, mean_add, mean_mul_smul, h.scaled_orth hx.symm]
    ring
  have e2 : mean p ((scaled o f a * scaled o f a) * (scaled o f b * scaled o f c)) =
      (coeff p o f c b * coeff p o f b a + coeff p o f b c * coeff p o f c a) *
        mean p (scaled o f a * scaled o f a) := by
    rw [h.product hp hbc]
    simp only [mul_add, mean_add, mean_mul_smul, sq b hab.symm, sq c hac.symm]
    ring
  have e3 : (scaled o f a * scaled o f b) * (scaled o f a * scaled o f c) =
      (scaled o f a * scaled o f a) * (scaled o f b * scaled o f c) := by ring
  rw [e3, e2] at e1
  have e4 := mul_right_cancel₀ (scaled_sq_pos hp (hS a ha)).ne' e1
  have f1 := fl a ha b hb hab
  have f2 := fl b hb c hc hbc
  have e5 : coeff p o f b a = 1 - coeff p o f a b := by linarith
  have e6 : coeff p o f c b = 1 - coeff p o f b c := by linarith
  rw [e5, e6] at e4
  linarith

/-- **Existence**: some member of a zero frame is selected. -/
theorem ZeroFrame.exists_selected [LinearOrder ι] [Nontrivial ι] (hp : IsWeight p)
    (h : ZeroFrame p f) (o : ι) : ∃ a, Selected p o (f a) := by
  classical
  set S : Finset κ := Finset.univ.filter fun a => f a o ≠ 0 with hSdef
  have hS : ∀ a ∈ S, f a o ≠ 0 := fun a ha => (Finset.mem_filter.1 ha).2
  -- at every other point some member of `S` is negative
  have neg : ∀ i, i ≠ o → ∃ a ∈ S, scaled o f a i < 0 := by
    intro i hi
    obtain ⟨a, ha⟩ := h.exists_neg hp hi
    have h0 : f a o ≠ 0 := left_ne_zero_of_mul ha.ne
    refine ⟨a, by simp [hSdef, h0], ?_⟩
    have : scaled o f a i = (f a o * f a i) / (f a o * f a o) := by
      simp only [scaled, Pi.smul_apply, smul_eq_mul]; field_simp
    rw [this]
    exact div_neg_of_neg_of_pos ha (mul_self_pos.2 h0)
  have ne : S.Nonempty := by
    obtain ⟨i, hi⟩ := exists_ne o
    obtain ⟨a, ha, -⟩ := neg i hi
    exact ⟨a, ha⟩
  have coh := h.coherent (o := o) hp S hS
  -- a member nearer than `b` and positive at `i` makes `b` positive at `i`
  have spread : ∀ a ∈ S, ∀ b ∈ S, b ≠ a → coeff p o f a b ≤ 0 → ∀ i, 0 < scaled o f a i →
      0 ≤ scaled o f b i := by
    intro a ha b hb hba hd i hpos
    have e := congrFun (h.product (o := o) hp hba.symm) i
    have fl := coh.flip a ha b hb hba.symm
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    by_contra hn
    push Not at hn
    nlinarith [mul_pos (show 0 < coeff p o f b a by linarith) hpos,
      mul_pos hpos (neg_pos.2 hn), mul_nonneg (neg_nonneg.2 hd) (neg_nonneg.2 hn.le)]
  rcases coh.closest ne with ⟨a, ha, hmin⟩ | ⟨a, ha, b, hb, hab, h0, h1, hmin⟩
  · -- one member has the sign at `o` opposite to all others
    have le : ∀ i, i ≠ o → scaled o f a i ≤ 0 := by
      intro i hi
      by_contra hn
      push Not at hn
      obtain ⟨b, hb, hb'⟩ := neg i hi
      by_cases hba : b = a
      · rw [hba] at hb'; linarith
      · linarith [spread a ha b hb hba (hmin b hb hba) i hn]
    refine ⟨a, Or.inl ⟨3 * (f a o)⁻¹, ?_, ?_⟩⟩
    · rw [mul_smul]
      change Isolates o ((3 : ℝ) • scaled o f a)
      refine ⟨by simp [scaled_o (hS a ha)], fun i hi => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith [le i hi]
    · rw [mul_smul]
      change 0 < potential p ((3 : ℝ) • scaled o f a)
      refine Finset.sum_pos' (fun i _ => ?_) ⟨o, Finset.mem_univ o, ?_⟩
      · refine mul_nonneg (hp.pos i).le (Real.log_nonneg ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hi : i = o
        · rw [hi, scaled_o (hS a ha)]; norm_num
        · rw [abs_of_neg (by linarith [le i hi])]; linarith [le i hi]
      · refine mul_pos (hp.pos o) (Real.log_pos ?_)
        simp only [Pi.smul_apply, smul_eq_mul, scaled_o (hS a ha)]
        norm_num
  · -- two members isolate `o`, and they are partners
    set d := coeff p o f a b with hd
    have fl := coh.flip a ha b hb hab
    have ec : coeff p o f b a = 1 - d := by rw [hd]; linarith
    have pr : ∀ i, (scaled o f a i - d) * (scaled o f b i - (1 - d)) = d * (1 - d) := by
      intro i
      have e := congrFun (h.product (o := o) hp hab) i
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ec, ← hd] at e
      linear_combination e
    have h1' : 0 < 1 - d := by linarith
    have hdd := mul_pos h0 h1'
    have lt : ∀ i, i ≠ o → scaled o f a i < d := by
      intro i hi
      by_contra hn
      push Not at hn
      have k1 : 0 < scaled o f a i - d := by
        rcases hn.eq_or_lt with q | q
        · have := pr i; rw [← q, sub_self, zero_mul] at this; linarith
        · linarith
      have k2 : 0 < scaled o f b i - (1 - d) := by
        have := pr i
        by_contra hle
        push Not at hle
        nlinarith [mul_nonneg k1.le (neg_nonneg.2 hle)]
      obtain ⟨c, hc, hc'⟩ := neg i hi
      by_cases hca : c = a
      · rw [hca] at hc'; linarith
      by_cases hcb : c = b
      · rw [hcb] at hc'; linarith
      rcases hmin c hc hca hcb with q | q
      · linarith [spread a ha c hc hca q i (by linarith)]
      · linarith [spread b hb c hc hcb q i (by linarith)]
    have lt' : ∀ i, i ≠ o → scaled o f b i < 1 - d := by
      intro i hi
      have := pr i
      have := lt i hi
      by_contra hn
      push Not at hn
      nlinarith [mul_nonneg (sub_nonneg.2 this.le) (sub_nonneg.2 hn)]
    set F : ι → ℝ := (d⁻¹ * (f a o)⁻¹) • f a with hF
    set G : ι → ℝ := ((1 - d)⁻¹ * (f b o)⁻¹) • f b with hG
    have F' : ∀ i, F i = scaled o f a i / d := fun i => by
      simp only [hF, scaled, Pi.smul_apply, smul_eq_mul]; ring
    have G' : ∀ i, G i = scaled o f b i / (1 - d) := fun i => by
      simp only [hG, scaled, Pi.smul_apply, smul_eq_mul]; ring
    have iF : Isolates o F := ⟨by rw [F', scaled_o (hS a ha), lt_div_iff₀ h0]; linarith,
      fun i hi => by rw [F', div_lt_iff₀ h0]; linarith [lt i hi]⟩
    have iG : Isolates o G := ⟨by rw [G', scaled_o (hS b hb), lt_div_iff₀ h1']; linarith,
      fun i hi => by rw [G', div_lt_iff₀ h1']; linarith [lt' i hi]⟩
    have FG : ∀ i, (F i - 1) * (G i - 1) = 1 := by
      intro i
      rw [F', G']
      field_simp
      linear_combination pr i
    have mF : mean p F = 0 := by rw [hF, mean_smul, h.mean_zero, mul_zero]
    have mG : mean p G = 0 := by rw [hG, mean_smul, h.mean_zero, mul_zero]
    have pF : partner F = G := by
      funext i
      have : F i - 1 ≠ 0 := left_ne_zero_of_mul (by rw [FG i]; exact one_ne_zero)
      rw [partner, div_eq_iff this]
      linarith [FG i]
    have pG : partner G = F := by
      funext i
      have : G i - 1 ≠ 0 := right_ne_zero_of_mul (by rw [FG i]; exact one_ne_zero)
      rw [partner, div_eq_iff this]
      linarith [FG i]
    have pot : potential p F + potential p G = 0 := by
      rw [potential, potential, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← mul_add, ← Real.log_mul, ← abs_mul, FG i]
      · simp
      · exact abs_ne_zero.2 (left_ne_zero_of_mul (by rw [FG i]; exact one_ne_zero))
      · exact abs_ne_zero.2 (right_ne_zero_of_mul (by rw [FG i]; exact one_ne_zero))
    rcases lt_trichotomy 0 (potential p F) with q | q | q
    · exact ⟨a, Or.inl ⟨_, iF, q⟩⟩
    · rcases first_or hp mF iF FG with c | c
      · exact ⟨a, Or.inr ⟨_, ⟨iF, q.symm, by rw [pF]; exact mG⟩, c⟩⟩
      · exact ⟨b, Or.inr ⟨_, ⟨iG, by linarith, by rw [pG]; exact mF⟩, c⟩⟩
    · exact ⟨b, Or.inl ⟨_, iG, by linarith⟩⟩

/-- **Exactly one member of every zero frame is selected**, for any number of points. -/
theorem ZeroFrame.existsUnique_selected [LinearOrder ι] [Nontrivial ι] (hp : IsWeight p)
    (h : ZeroFrame p f) (o : ι) : ∃! a, Selected p o (f a) := by
  obtain ⟨a, ha⟩ := h.exists_selected hp o
  refine ⟨a, ha, fun b hb => ?_⟩
  by_contra hba
  exact pair_rule hp (h.mean_zero b) (h.mean_zero a) hb ha (h.orth b a hba)

end

end CubicCurve
