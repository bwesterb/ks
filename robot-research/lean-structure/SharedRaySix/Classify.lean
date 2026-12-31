import SharedRaySix.Shapes

/-! Every figure with four bases avoiding `X` is one of the four arrangements. -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree

namespace SharedRaySix

/-- The equations of the cycle. -/
structure Cyc (h x y z w : ℝ) : Prop where
  h0 : 0 < h
  x0 : 0 < x
  y0 : 0 < y
  z0 : 0 < z
  w0 : 0 < w
  k1 : Kind h x z
  k2 : Kind h y w
  s1 : StepE h x y
  s2 : StepE h y z
  s3 : StepE h z w
  s4 : StepE h w x

variable {h k x y z w : ℝ}

theorem Cyc.turn (c : Cyc h x y z w) : Cyc h w x y z :=
  ⟨c.h0, c.w0, c.x0, c.y0, c.z0, c.k2.symm, c.k1, c.s4, c.s1, c.s2, c.s3⟩

theorem Kind.reflect (hk : 0 < k) (e : k ^ 2 = 1 + h ^ 2) (hx : 0 < x) (hz : 0 < z) (o : Kind h x z) :
    Kind h (1 / (k * x)) (1 / (k * z)) := by
  unfold Kind Opp at *
  rw [← e] at o ⊢
  rcases o with o | o | o
  · right; left; field_simp; linarith
  · left; field_simp; linarith
  · right; right; field_simp
    have e' : h ^ 2 = k ^ 2 - 1 := by linarith
    rw [e'] at o ⊢
    linear_combination k ^ 2 * o

theorem StepE.reflect (hk : 0 < k) (e : k ^ 2 = 1 + h ^ 2) (hx : 0 < x) (hy : 0 < y) (s : StepE h x y) :
    StepE h (1 / (k * y)) (1 / (k * x)) := by
  unfold StepE I1 I2 I3 at *
  rw [← e] at s ⊢
  rcases s with (s | s) | s | s
  · left; left; field_simp; linarith
  · left; right; field_simp; linarith
  · right; right; field_simp; linarith
  · right; left; field_simp; linarith

theorem Cyc.reflect (hk : 0 < k) (e : k ^ 2 = 1 + h ^ 2) (c : Cyc h x y z w) :
    Cyc h (1 / (k * x)) (1 / (k * w)) (1 / (k * z)) (1 / (k * y)) := by
  have := c.x0
  have := c.y0
  have := c.z0
  have := c.w0
  exact ⟨c.h0, by positivity, by positivity, by positivity, by positivity, c.k1.reflect hk e c.x0 c.z0,
    c.k2.symm.reflect hk e c.w0 c.y0, c.s4.reflect hk e c.w0 c.x0, c.s3.reflect hk e c.z0 c.w0,
    c.s2.reflect hk e c.y0 c.z0, c.s1.reflect hk e c.x0 c.y0⟩

theorem Same.refl (A B : Fin 3 → E) (C : Fin 4 → Fin 3 → E) : Same A B C A B C :=
  ⟨LinearIsometryEquiv.refl ℝ E, 1, Or.inl ⟨SameLines.refl _, SameLines.refl _⟩, fun _ => SameLines.refl _⟩

theorem eq_sqrt {a c : ℝ} (ha : 0 < a) (e : a ^ 2 = c) : a = √c := by rw [← e, Real.sqrt_sq ha.le]

/-- Two pairs of type P. -/
theorem good_PP (c : Cyc h x y z w) (p : x * z = 1) (p' : y * w = 1) : Good h x y z w := by
  have last : ∀ {h x y z w : ℝ}, 0 < h → 0 < x → 0 < z → h ^ 2 = 1 / 2 → x ^ 2 = 2 → y = 1 → z ^ 2 = 1 / 2 → w = 1 →
      Good h x y z w := by
    intro h x y z w hh hx hz e1 e2 e3 e4 e5
    subst e3 e5
    rw [eq_sqrt hh e1, eq_sqrt hx e2, eq_sqrt hz e4]
    exact ⟨3, Same.refl _ _ _⟩
  rcases two_P c.h0 c.x0 c.y0 c.z0 c.w0 p p' c.s1 c.s2 c.s3 c.s4 with
    ⟨h1 | h1, rfl, rfl, rfl, rfl⟩ | ⟨h1, e | e | e | e⟩
  · subst h1; exact ⟨1, Same.refl _ _ _⟩
  · subst h1; exact ⟨2, Same.refl _ _ _⟩
  · exact last c.h0 c.x0 c.z0 h1 e.1 e.2.1 e.2.2.1 e.2.2.2
  · exact good_turn (good_turn (good_turn (last c.h0 c.y0 c.w0 h1 e.1 e.2.1 e.2.2.1 e.2.2.2)))
  · exact good_turn (good_turn (last c.h0 c.z0 c.x0 h1 e.1 e.2.1 e.2.2.1 e.2.2.2))
  · exact good_turn (last c.h0 c.w0 c.y0 h1 e.1 e.2.1 e.2.2.1 e.2.2.2)

/-- One pair of type P. -/
theorem good_P (c : Cyc h x y z w) (p : x * z = 1) : Good h x y z w := by
  rcases c.k2 with q | q | q
  · exact good_PP c p q
  · exact (no_PQ c.h0 c.x0 c.y0 c.z0 c.w0 p q c.s2 c.s4).elim
  · exact (no_PR c.h0 c.x0 c.y0 c.z0 c.w0 p q c.s1 c.s2 c.s3 c.s4).elim

/-- **Every cycle is good.** -/
theorem Cyc.good (c : Cyc h x y z w) : Good h x y z w := by
  have hk : 0 < √(1 + h ^ 2) := Real.sqrt_pos.2 (by positivity)
  have e : √(1 + h ^ 2) ^ 2 = 1 + h ^ 2 := Real.sq_sqrt (by positivity)
  have x0 := c.x0
  have z0 := c.z0
  have back := good_reflect hk e c.x0 c.y0 c.z0 c.w0
  rcases c.k1 with p | p | p
  · exact good_P c p
  · refine back (good_P (c.reflect hk e) ?_)
    rw [← e] at p
    field_simp; linarith
  rcases c.k2 with q | q | q
  · exact good_turn (good_P c.turn (by linarith))
  · refine good_turn (good_reflect hk e c.w0 c.x0 c.y0 c.z0 (good_P (c.turn.reflect hk e) ?_))
    have y0 := c.y0
    have w0 := c.w0
    rw [← e] at q
    field_simp; linarith
  · obtain ⟨h3, e1, e2, e3, e4⟩ := cycle c.h0 c.x0 c.y0 c.z0 c.w0 p q (c.s1.step c.x0 c.y0) (c.s2.step c.y0 c.z0)
      (c.s3.step c.z0 c.w0) (c.s4.step c.w0 c.x0)
    have y0 := c.y0
    have base : ∀ {a : ℝ}, 0 < a → a ^ 2 = 1 / 2 → Good 3 a a a a := fun ha e => by
      rw [eq_sqrt ha e]; exact ⟨0, Same.refl _ _ _⟩
    subst h3 e1 e2 e3
    rcases e4 with e4 | e4
    · exact base y0 e4
    · refine back (base (by positivity) ?_)
      rw [div_pow, mul_pow, e, e4]; norm_num

/-! ### Contacts give the equations -/

theorem kind0 (hh : 0 < h) (hx : 0 < x) (hz : 0 < z) (H : ∃ a b, ⟪base0 h x a, base0 h (-z) b⟫_ℝ = 0) :
    Kind h x z := by
  obtain ⟨a, b, H⟩ := H
  have := mul_pos hx hz
  have := mul_pos hh hx
  have := mul_pos hh hz
  have := mul_pos hh (mul_pos hx hz)
  have := mul_pos hh (mul_pos hx hx)
  have := mul_pos hh (mul_pos hz hz)
  fin_cases a <;> fin_cases b <;> change ⟪vec _ _ _, vec _ _ _⟫_ℝ = 0 at H <;> rw [inner_vec] at H
  · left; linarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · right; left; linarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · right; right; unfold Opp; linarith

theorem kind1 (hh : 0 < h) (hx : 0 < x) (hz : 0 < z) (H : ∃ a b, ⟪base1 h x a, base1 h (-z) b⟫_ℝ = 0) :
    Kind h x z := by
  obtain ⟨a, b, H⟩ := H
  have := mul_pos hx hz
  have := mul_pos hh hx
  have := mul_pos hh hz
  have := mul_pos hh (mul_pos hx hz)
  have := mul_pos hh (mul_pos hx hx)
  have := mul_pos hh (mul_pos hz hz)
  fin_cases a <;> fin_cases b <;> change ⟪vec _ _ _, vec _ _ _⟫_ℝ = 0 at H <;> rw [inner_vec] at H
  · left; linarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · right; left; linarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · right; right; unfold Opp; linarith

theorem step01 {e : ℝ} (he : e = 1 ∨ e = -1) (hh : 0 < h) (hx : 0 < x) (hy : 0 < y)
    (H : ∃ a b, ⟪base0 h (e * x) a, base1 h (e * y) b⟫_ℝ = 0) : StepE h x y := by
  obtain ⟨a, b, H⟩ := H
  have := mul_pos hx hy
  have := mul_pos hh hx
  have := mul_pos hh hy
  have := mul_pos hh (mul_pos hx hy)
  have := mul_pos (mul_pos hh hh) (mul_pos hx (mul_pos hy hy))
  have := mul_pos hx (mul_pos hy hy)
  unfold StepE I1 I2 I3
  rcases he with rfl | rfl <;> fin_cases a <;> fin_cases b <;> change ⟪vec _ _ _, vec _ _ _⟫_ℝ = 0 at H <;>
    rw [inner_vec] at H
  · exfalso; nlinarith
  · exfalso; nlinarith
  · right; left; linarith
  · left; left; linarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · right; right; linarith
  · left; right
    have : h * (y ^ 2 - (h * (x * y) + x ^ 2)) = 0 := by linear_combination -H
    linarith [(mul_eq_zero.1 this).resolve_left hh.ne']
  · exfalso; nlinarith
  · exfalso; nlinarith
  · right; left; linarith
  · left; left; linarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · right; right; linarith
  · left; right
    have : h * (y ^ 2 - (h * (x * y) + x ^ 2)) = 0 := by linear_combination -H
    linarith [(mul_eq_zero.1 this).resolve_left hh.ne']

theorem step10 {e : ℝ} (he : e = 1 ∨ e = -1) (hh : 0 < h) (hx : 0 < x) (hy : 0 < y)
    (H : ∃ a b, ⟪base1 h (e * x) a, base0 h (-e * y) b⟫_ℝ = 0) : StepE h x y := by
  obtain ⟨a, b, H⟩ := H
  have := mul_pos hx hy
  have := mul_pos hh hx
  have := mul_pos hh hy
  have := mul_pos hh (mul_pos hx hy)
  have := mul_pos (mul_pos hh hh) (mul_pos hx (mul_pos hy hy))
  have := mul_pos hx (mul_pos hy hy)
  unfold StepE I1 I2 I3
  rcases he with rfl | rfl <;> fin_cases a <;> fin_cases b <;> change ⟪vec _ _ _, vec _ _ _⟫_ℝ = 0 at H <;>
    rw [inner_vec] at H
  · exfalso; nlinarith
  · exfalso; nlinarith
  · right; left; linarith
  · left; left; linarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · right; right; linarith
  · left; right
    have : h * (y ^ 2 - (h * (x * y) + x ^ 2)) = 0 := by linear_combination H
    linarith [(mul_eq_zero.1 this).resolve_left hh.ne']
  · exfalso; nlinarith
  · exfalso; nlinarith
  · right; left; linarith
  · left; left; linarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · right; right; linarith
  · left; right
    have : h * (y ^ 2 - (h * (x * y) + x ^ 2)) = 0 := by linear_combination H
    linarith [(mul_eq_zero.1 this).resolve_left hh.ne']

/-! ### From the figure to the cycle -/

variable {V : Type} {v : V → E} {U : E ≃ₗᵢ[ℝ] E}

theorem Line.smul {a : V} {p q r : ℝ} (l : Line v U a p q r) :
    ∃ s : ℝ, s ≠ 0 ∧ v a = s • U.symm (vec p q r) := by
  obtain ⟨s, hs, h0, h1, h2⟩ := l
  refine ⟨s, hs, U.injective ?_⟩
  rw [map_smul, U.apply_symm_apply, smul_vec]
  exact ext3 (by simp [h0]) (by simp [h1]) (by simp [h2])

theorem sameLines_perm (f : Fin 3 → E) (τ : Equiv.Perm (Fin 3)) : SameLines f (fun a => f (τ a)) :=
  ⟨τ.symm, fun a => ⟨1, one_ne_zero, by simp⟩⟩

theorem form0 {D : Fin 3 → V} {t s : ℝ} (f : LForm v U h D 0 0 t s) :
    SameLines (fun a => v (D a)) (fun a => U.symm (base0 h t a)) := by
  obtain ⟨t0, s0, p, τ, l0, l1, l2⟩ := f
  simp only [ax, ay, bx, by', Matrix.cons_val_zero] at p l0 l1 l2
  refine (sameLines_perm _ τ).trans (sameLines_of fun a => ?_)
  fin_cases a
  · exact (l0.scale (p' := 0) (q' := 1) (r' := t) 1 one_ne_zero (by ring) (by ring) (by ring)).smul
  · exact (l1.scale (p' := -(h * t)) (q' := t) (r' := -1) (1 / t) (by simpa using t0) (by field_simp)
      (by field_simp) (by field_simp; linarith)).smul
  · exact (l2.scale (p' := -1 - t ^ 2) (q' := -(h * t ^ 2)) (r' := h * t) (1 / t) (by simpa using t0)
      (by field_simp; linarith) (by field_simp; ring) (by field_simp; ring)).smul

theorem form1 {D : Fin 3 → V} {t s : ℝ} (f : LForm v U h D 1 1 t s) :
    SameLines (fun a => v (D a)) (fun a => U.symm (base1 h t a)) := by
  obtain ⟨t0, s0, p, τ, l0, l1, l2⟩ := f
  simp only [ax, ay, bx, by', Matrix.cons_val_one, Matrix.cons_val_zero] at p l0 l1 l2
  refine (sameLines_perm _ τ).trans (sameLines_of fun a => ?_)
  fin_cases a
  · exact (l0.scale (p' := -1) (q' := 0) (r' := t) 1 one_ne_zero (by ring) (by ring) (by ring)).smul
  · exact (l1.scale (p' := -t) (q' := -(h * t)) (r' := -1) (1 / t) (by simpa using t0) (by field_simp)
      (by field_simp) (by field_simp; linarith)).smul
  · exact (l2.scale (p' := h * t ^ 2) (q' := -1 - t ^ 2) (r' := h * t) (1 / t) (by simpa using t0)
      (by field_simp; ring) (by field_simp; linarith) (by field_simp; ring)).smul

/-- The mates of `X` in the two bases, and the four bases avoiding `X`. -/
structure Four (v : V → E) (a b : Fin 2 → V) (X : V) (C : Fin 4 → Fin 3 → V) : Prop where
  rays : RealRays v
  av : ∀ i, Avoids v X (C i)
  apart : ∀ i j, i ≠ j → Apart (C i) (C j)
  meet : ∀ i j, i ≠ j → Meet v (C i) (C j)

theorem code_inj (t : Fin 4 → ℝ) (γ : Fin 4 → Fin 2) (ht : ∀ i j, i ≠ j → γ i = γ j → t i * t j < 0) :
    ∃ σ : Equiv.Perm (Fin 4), γ (σ 0) = 0 ∧ 0 < t (σ 0) ∧ γ (σ 1) = 1 ∧ 0 < t (σ 1) ∧ γ (σ 2) = 0 ∧ t (σ 2) < 0 ∧
      γ (σ 3) = 1 ∧ t (σ 3) < 0 := by
  classical
  let c : Fin 4 → Fin 2 × Bool := fun i => (γ i, decide (0 < t i))
  have hc : Function.Injective c := by
    intro i j hij
    by_contra hne
    have h1 : γ i = γ j := congrArg Prod.fst hij
    have h2 : (0 < t i ↔ 0 < t j) := decide_eq_decide.1 (congrArg Prod.snd hij)
    rcases mul_neg_iff.1 (ht i j hne h1) with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact absurd (h2.1 h4) (by linarith)
    · exact absurd (h2.2 h5) (by linarith)
  have hb : Function.Bijective c := (Fintype.bijective_iff_injective_and_card c).2 ⟨hc, by simp⟩
  have nz : ∀ i, t i ≠ 0 := by
    intro i h0
    obtain ⟨j, hj⟩ := hb.2 (γ i, !decide (0 < t i))
    have h1 : γ j = γ i := congrArg Prod.fst hj
    have hne : j ≠ i := by rintro rfl; have := congrArg Prod.snd hj; simp [c] at this
    have := ht j i hne h1
    rw [h0, mul_zero] at this; exact lt_irrefl _ this
  let f := Equiv.ofBijective c hb
  let g : Fin 4 → Fin 2 × Bool := ![(0, true), (1, true), (0, false), (1, false)]
  obtain ⟨σ, hσ⟩ := perm_fin4 (fun i => f.symm (g i)) (f.symm.injective.comp (by decide))
  have key : ∀ i, c (σ i) = g i := fun i => by rw [hσ]; exact f.apply_symm_apply _
  have pos : ∀ i, (g i).2 = true → 0 < t (σ i) := fun i h => by
    have := congrArg Prod.snd (key i); rw [h] at this; exact of_decide_eq_true this
  have neg : ∀ i, (g i).2 = false → t (σ i) < 0 := fun i h => by
    have := congrArg Prod.snd (key i); rw [h] at this
    exact lt_of_le_of_ne (not_lt.1 (of_decide_eq_false this)) (nz _)
  have lab : ∀ i, γ (σ i) = (g i).1 := fun i => congrArg Prod.fst (key i)
  exact ⟨σ, lab 0, pos 0 rfl, lab 1, pos 1 rfl, lab 2, neg 2 rfl, lab 3, neg 3 rfl⟩

/-- **Aligned labels.** -/
theorem aligned {a b : Fin 2 → V} {X : V} {C : Fin 4 → Fin 3 → V} (F : Four v a b X C) (N : Norm v U h a b X)
    (γ : Fin 4 → Fin 2) (hA : ∀ i, ∃ k, ⟪v (a (γ i)), v (C i k)⟫_ℝ = 0)
    (hB : ∀ i, ∃ k, ⟪v (b (γ i)), v (C i k)⟫_ℝ = 0) :
    ∃ k, Same ![v (a 0), v (a 1), v X] ![v (b 0), v (b 1), v X] (fun i j => v (C i j)) axes (second (slope k))
      (further k) := by
  have hf := fun i => N.form F.rays (F.av i) (hA i) (hB i)
  choose t s f using hf
  have ht : ∀ i j, i ≠ j → γ i = γ j → t i * t j < 0 := fun i j hij e => by
    have fi := f i
    have fj := f j
    rw [← e] at fj
    exact label_A F.rays N.pos fi fj (F.meet i j hij) (F.apart i j hij)
  obtain ⟨σ, g0, p0, g1, p1, g2, p2, g3, p3⟩ := code_inj t γ ht
  have f0 := f (σ 0)
  have f1 := f (σ 1)
  have f2 := f (σ 2)
  have f3 := f (σ 3)
  rw [g0] at f0
  rw [g1] at f1
  rw [g2] at f2
  rw [g3] at f3
  have l0 := form0 f0
  have l1 := form1 f1
  have l2 := form0 f2
  have l3 := form1 f3
  have mt : ∀ {i j : Fin 4} {p q : Fin 3 → E}, i ≠ j → SameLines (fun a => v (C (σ i) a)) (fun a => U.symm (p a)) →
      SameLines (fun a => v (C (σ j) a)) (fun a => U.symm (q a)) → ∃ a b, ⟪p a, q b⟫_ℝ = 0 := by
    intro i j p q hij h1 h2
    obtain ⟨a, b, H⟩ := h1.meet h2 (F.meet _ _ (σ.injective.ne hij))
    exact ⟨a, b, by rwa [U.symm.inner_map_map] at H⟩
  obtain ⟨x, hx⟩ : ∃ x, x = t (σ 0) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = t (σ 1) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, -z = t (σ 2) := ⟨-t (σ 2), by ring⟩
  obtain ⟨w, hw⟩ : ∃ w, -w = t (σ 3) := ⟨-t (σ 3), by ring⟩
  rw [← hx] at p0 l0
  rw [← hy] at p1 l1
  rw [← hz] at p2 l2
  rw [← hw] at p3 l3
  have z0 : 0 < z := by linarith
  have w0 : 0 < w := by linarith
  have hh := N.pos
  have c : Cyc h x y z w := by
    refine ⟨hh, p0, p1, z0, w0, kind0 hh p0 z0 (mt (by decide) l0 l2), kind1 hh p1 w0 (mt (by decide) l1 l3),
      step01 (Or.inl rfl) hh p0 p1 ?_, step10 (Or.inl rfl) hh p1 z0 ?_, step01 (Or.inr rfl) hh z0 w0 ?_,
      step10 (Or.inr rfl) hh w0 p0 ?_⟩
    · simpa using mt (by decide) l0 l1
    · simpa using mt (by decide) l1 l2
    · simpa using mt (by decide) l2 l3
    · simpa using mt (by decide) l3 l0
  obtain ⟨k, g⟩ := c.good
  refine ⟨k, Same.trans ⟨U.symm, σ.symm, Or.inl ⟨sameLines_of fun c => ?_, sameLines_of fun c => ?_⟩, fun i => ?_⟩ g⟩
  · fin_cases c
    · exact (N.la 0).smul
    · exact (N.la 1).smul
    · exact N.lX.smul
  · fin_cases c
    · exact (N.lb 0).smul
    · exact (N.lb 1).smul
    · exact N.lX.smul
  · obtain ⟨j, rfl⟩ := σ.surjective i
    rw [σ.symm_apply_apply]
    fin_cases j
    · exact l0
    · exact l1
    · exact l2
    · exact l3

theorem fin2 (a : Fin 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- Exchange of the two mates in `A`. -/
theorem Norm.flip {a b : Fin 2 → V} {X : V} (N : Norm v U h a b X) :
    ∃ U' : E ≃ₗᵢ[ℝ] E, Norm v U' h⁻¹ (fun i => a (1 - i)) b X := by
  obtain ⟨F, hF⟩ := exists_flip
  have hh := N.pos
  have lf : ∀ {w p q r}, Line v U w p q r → Line v (U.trans F) w q p r := by
    rintro w p q r ⟨s, hs, h0, h1, h2⟩
    have := hF (U (v w))
    exact ⟨s, hs, this.1.trans h1, this.2.1.trans h0, this.2.2.trans h2⟩
  refine ⟨U.trans F, ⟨inv_pos.2 hh, fun α => ?_, fun β => ?_, lf N.lX⟩⟩
  · rcases fin2 α with rfl | rfl
    · exact lf (N.la 1)
    · exact lf (N.la 0)
  · rcases fin2 β with rfl | rfl
    · refine (lf (N.lb 0)).scale h hh.ne' ?_ ?_ (by ring)
      · show h = h * 1; ring
      · show 1 = h * h⁻¹; field_simp
    · refine (lf (N.lb 1)).scale (-h) (by simp [hh.ne']) ?_ ?_ (by ring)
      · show 1 = -h * -h⁻¹; field_simp
      · show -h = -h * 1; ring

/-- The matching of the signed labels is aligned or crossed. -/
theorem matching : ∀ (a : Fin 4 → Fin 2) (T : Fin 4 → Bool), (∀ i j, i ≠ j → a i = a j → T i ≠ T j) →
    ∀ b : Fin 4 → Fin 2, (∀ i j, i ≠ j → b i = b j →
      (if a i = 0 ∧ b i = 1 then T i else !T i) ≠ (if a j = 0 ∧ b j = 1 then T j else !T j)) →
    (∀ i, b i = a i) ∨ ∀ i, 1 - b i = a i := by
  decide

theorem SameLines.of_mates {A : Fin 3 → V} {a : Fin 2 → V} (h : Mates A a) :
    SameLines (fun i => v (A i)) ![v (a 0), v (a 1), v (A 2)] := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine sameLines_of fun i => ⟨1, one_ne_zero, ?_⟩
    rw [h0, h1, one_smul]; fin_cases i <;> rfl
  · rw [h0, h1]
    exact swap01 ⟨1, one_ne_zero, by simp⟩ ⟨1, one_ne_zero, by simp⟩ ⟨1, one_ne_zero, by simp⟩

/-- **The classification**, existence. -/
theorem arrangement {A B : Fin 3 → V} (hS : SharedPair v A B) {C : Fin 4 → Fin 3 → V} (hC : Further v A B C)
    (hav : ∀ i, ¬UsesX v A (C i)) : ∃ k, Arrangement v A B C k := by
  obtain ⟨U, h, b, N, hb⟩ := exists_norm hS
  have av : ∀ i, Avoids v (A 2) (C i) := fun i => hC.avoids (hav i)
  have hA := fun i => targets (a := ![A 0, A 1]) (Or.inl ⟨rfl, rfl⟩) (av i) (hC.meetA i)
  have hB := fun i => targets hb (hS.common ▸ av i) (hC.meetB i)
  choose α hA using hA
  choose β hB using hB
  have F : ∀ a : Fin 2 → V, Four v a b (A 2) C := fun a => ⟨hS.rays, av, hC.apart, hC.meet⟩
  -- it is enough to have the mates in some order
  have fin : ∀ a : Fin 2 → V, Mates A a → (∃ k, Same ![v (a 0), v (a 1), v (A 2)] ![v (b 0), v (b 1), v (A 2)]
      (fun i j => v (C i j)) axes (second (slope k)) (further k)) → ∃ k, Arrangement v A B C k := by
    rintro a ha ⟨k, H⟩
    refine ⟨k, Same.trans ⟨LinearIsometryEquiv.refl ℝ E, 1, Or.inl ⟨SameLines.of_mates ha, ?_⟩,
      fun i => SameLines.refl _⟩ H⟩
    have := SameLines.of_mates (v := v) hb
    rw [← hS.common] at this; exact this
  have hf := fun i => N.form hS.rays (av i) (hA i) (hB i)
  choose t s f using hf
  classical
  have sg : ∀ {p q : ℝ}, p * q < 0 → decide (0 < p) ≠ decide (0 < q) := by
    intro p q hpq e
    have := decide_eq_decide.1 e
    rcases mul_neg_iff.1 hpq with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact absurd (this.1 h4) (by linarith)
    · exact absurd (this.2 h5) (by linarith)
  have hs : ∀ i, decide (0 < s i) = if α i = 0 ∧ β i = 1 then decide (0 < t i) else !decide (0 < t i) := by
    intro i
    have p := (f i).prod
    have t0 := (f i).t0
    have s0 := (f i).s0
    have hh := N.pos
    have opp : t i * s i < 0 → decide (0 < s i) = !decide (0 < t i) := by
      intro h
      have := sg h
      revert this
      cases decide (0 < t i) <;> cases decide (0 < s i) <;> simp
    rcases fin2 (α i) with ha | ha <;> rcases fin2 (β i) with hb | hb <;> rw [ha, hb] at p ⊢ <;>
      simp only [ax, ay, bx, by', Matrix.cons_val_zero, Matrix.cons_val_one] at p
    · simpa using opp (by linarith)
    · have : 0 < t i * s i := by linarith
      simp only [and_self, ite_true, decide_eq_decide]
      constructor
      · intro h; exact pos_of_mul_pos_left this h.le
      · intro h; exact pos_of_mul_pos_right this h.le
    · simpa using opp (by linarith)
    · simpa using opp (by linarith)
  rcases matching α (fun i => decide (0 < t i)) (fun i j hij e => sg (by
      have fj := f j
      rw [← e] at fj
      exact label_A hS.rays N.pos (f i) fj (hC.meet i j hij) (hC.apart i j hij))) β (fun i j hij e => by
      have fj := f j
      rw [← e] at fj
      rw [← hs i, ← hs j]
      exact sg (label_B hS.rays N.pos (f i) fj (hC.meet i j hij) (hC.apart i j hij))) with H | H
  · exact fin _ (Or.inl ⟨rfl, rfl⟩) (aligned (F _) N α hA (fun i => by rw [← H i]; exact hB i))
  · obtain ⟨U', N'⟩ := N.flip
    exact fin _ (Or.inr ⟨rfl, rfl⟩) (aligned (F _) N' β (fun i => by
      show ∃ k, ⟪v ((![A 0, A 1] : Fin 2 → V) (1 - β i)), v (C i k)⟫_ℝ = 0
      rw [H i]; exact hA i) hB)

end SharedRaySix
