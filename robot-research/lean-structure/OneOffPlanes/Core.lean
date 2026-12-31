import OneOffPlanes.Statement
import LinearRelations.Global

/-! # If all right angles hold for every parameter, two labels fall together (072d, section 2)

The text takes limits at the finitely many parameters where a formula gives 0.  Here the formula is divided by a power of the
distance to that parameter. -/

open scoped InnerProductSpace
open TriangleRules LinearRelations

namespace OneOffPlanes

variable {V : Type} {x y : V → E}

/-- Near every parameter `(s₀ : t₀)` the vector is a power of the distance times a continuous vector that is not 0 there. -/
def Sweep (f : ℝ → ℝ → E) : Prop := ∀ s₀ t₀ : ℝ, (s₀ ≠ 0 ∨ t₀ ≠ 0) →
  ∃ (k : ℕ) (g : ℝ → E), Continuous g ∧ g 0 ≠ 0 ∧ ∀ X : ℝ, f (s₀ - X * t₀) (t₀ + X * s₀) = X ^ k • g X

/-- `f` depends linearly on `(s,t)` and vanishes only at `(0,0)`. -/
def LinForm (f : ℝ → ℝ → E) : Prop := ∃ a d : E, Indep a d ∧ ∀ s t, f s t = s • a + t • d

theorem LinForm.ne {f : ℝ → ℝ → E} (h : LinForm f) {s t : ℝ} (hst : s ≠ 0 ∨ t ≠ 0) : f s t ≠ 0 := by
  obtain ⟨a, d, hi, hf⟩ := h
  rw [hf]; intro h
  obtain ⟨h1, h2⟩ := hi s t h
  exact hst.elim (fun g => g h1) fun g => g h2

/-- Some parameter brings a linear ray to a right angle with a given vector. -/
theorem LinForm.meet {f : ℝ → ℝ → E} (h : LinForm f) (q : E) : ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ ⟪f s t, q⟫_ℝ = 0 := by
  obtain ⟨a, d, -, hf⟩ := h
  by_cases h : ⟪a, q⟫_ℝ = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hf]; simpa using h⟩
  · refine ⟨-⟪d, q⟫_ℝ, ⟪a, q⟫_ℝ, Or.inr h, ?_⟩
    rw [hf, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring

theorem LinForm.sweep {f : ℝ → ℝ → E} (h : LinForm f) : Sweep f := by
  intro s₀ t₀ h0
  have hn := h.ne h0
  obtain ⟨a, d, -, hf⟩ := h
  refine ⟨0, fun X => f (s₀ - X * t₀) (t₀ + X * s₀), ?_, by simpa using hn, fun X => by simp⟩
  simp only [hf]; fun_prop

/-- A right angle for all parameters survives the division. -/
theorem lead_orth {f f' g g' : ℝ → E} {k k' : ℕ} (hg : Continuous g) (hg' : Continuous g') (h : ∀ X, f X = X ^ k • g X)
    (h' : ∀ X, f' X = X ^ k' • g' X) (o : ∀ X, ⟪f X, f' X⟫_ℝ = 0) : ⟪g 0, g' 0⟫_ℝ = 0 := by
  have ne : ∀ X : ℝ, X ≠ 0 → ⟪g X, g' X⟫_ℝ = 0 := fun X hX => by
    have := o X
    rw [h, h', real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero, or_iff_right (pow_ne_zero _ hX),
      or_iff_right (pow_ne_zero _ hX)] at this
    exact this
  have c : Continuous fun X => ⟪g X, g' X⟫_ℝ := hg.inner hg'
  have cl : IsClosed {X : ℝ | ⟪g X, g' X⟫_ℝ = 0} := isClosed_eq c continuous_const
  have : (Set.univ : Set ℝ) ⊆ {X : ℝ | ⟪g X, g' X⟫_ℝ = 0} := by
    rw [← (dense_compl_singleton (0 : ℝ)).closure_eq]
    exact cl.closure_subset_iff.2 fun X hX => ne X hX
  exact this (Set.mem_univ 0)

/-- **A placement at every parameter**, also where some of the formulas give 0. -/
theorem exists_limit {C : Set V} {F : V → ℝ → ℝ → E} (hy : RealEmbeddings.Assignment x y) (hF : ∀ w ∈ C, Sweep (F w))
    (inside : ∀ w ∈ C, ∀ w' ∈ C, (orthGraph x).Adj w w' → ∀ s t, ⟪F w s t, F w' s t⟫_ℝ = 0)
    (outside : ∀ w ∈ C, ∀ q ∉ C, (orthGraph x).Adj w q → ∀ s t, ⟪F w s t, y q⟫_ℝ = 0) {s₀ t₀ : ℝ} (h0 : s₀ ≠ 0 ∨ t₀ ≠ 0) :
    ∃ z : V → E, RealEmbeddings.Assignment x z ∧ (∀ w ∉ C, z w = y w) ∧ ∀ w ∈ C, F w s₀ t₀ ≠ 0 → z w = F w s₀ t₀ := by
  classical
  have ex : ∀ w, ∃ (k : ℕ) (g : ℝ → E), w ∈ C → Continuous g ∧ g 0 ≠ 0 ∧ ∀ X : ℝ, F w (s₀ - X * t₀) (t₀ + X * s₀) = X ^ k • g X :=
    fun w => by
      by_cases hw : w ∈ C
      · obtain ⟨k, g, h⟩ := hF w hw s₀ t₀ h0
        exact ⟨k, g, fun _ => h⟩
      · exact ⟨0, 0, fun h => absurd h hw⟩
  choose k g hg using ex
  refine ⟨fun w => if w ∈ C then g w 0 else y w, ⟨fun w => ?_, fun w w' hne o => ?_⟩, fun w hw => ite_eq_right hw, fun w hw hn => ?_⟩
  · split_ifs with hw
    · exact (hg w hw).2.1
    · exact hy.ne_zero w
  · have cr : ∀ w ∈ C, ∀ q ∉ C, (orthGraph x).Adj w q → ⟪g w 0, y q⟫_ℝ = 0 := fun w hw q hq a =>
      lead_orth (f' := fun _ => y q) (g' := fun _ => y q) (k' := 0) (hg w hw).1 continuous_const (hg w hw).2.2 (fun X => by simp)
        fun X => outside w hw q hq a _ _
    split_ifs with hw hw' hw'
    · exact lead_orth (hg w hw).1 (hg w' hw').1 (hg w hw).2.2 (hg w' hw').2.2 fun X => inside w hw w' hw' ⟨hne, o⟩ _ _
    · exact cr w hw w' hw' ⟨hne, o⟩
    · rw [real_inner_comm]; exact cr w' hw' w hw ⟨hne.symm, by rw [real_inner_comm]; exact o⟩
    · exact hy.orth w w' hne o
  · have h := (hg w hw).2.2 0
    simp only [zero_mul, sub_zero, add_zero] at h
    have k0 : k w = 0 := by
      by_contra hk
      exact hn (by rw [h, zero_pow hk, zero_smul])
    rw [h, k0, pow_zero, one_smul]; exact ite_eq_left hw

/-- Two vectors at right angles to two orthogonal vectors lie on one line. -/
theorem parallel_orth {p q a w : E} (p0 : p ≠ 0) (q0 : q ≠ 0) (o : ⟪p, q⟫_ℝ = 0) (w0 : w ≠ 0) (h1 : ⟪a, p⟫_ℝ = 0) (h2 : ⟪a, q⟫_ℝ = 0)
    (h3 : ⟪w, p⟫_ℝ = 0) (h4 : ⟪w, q⟫_ℝ = 0) : ∃ r : ℝ, a = r • w :=
  parallel p0 (fun r h => q0 (inner_self_eq_zero (𝕜 := ℝ).1 (by nth_rw 1 [h]; rw [real_inner_smul_left, o, mul_zero]))) w0 h1 h2 h3 h4

/-- Three rays of a base whose formulas are all linear: impossible. -/
theorem no_linear_base {f g h : ℝ → ℝ → E} (hf : LinForm f) (hg : LinForm g) (hh : LinForm h) (h1 : ∀ s t, ⟪f s t, g s t⟫_ℝ = 0)
    (h2 : ∀ s t, ⟪f s t, h s t⟫_ℝ = 0) (h3 : ∀ s t, ⟪g s t, h s t⟫_ℝ = 0) : False := by
  have nf := @LinForm.ne _ hf; have ng := @LinForm.ne _ hg; have nh := @LinForm.ne _ hh
  obtain ⟨a, d, -, ef⟩ := hf
  obtain ⟨a', d', -, eg⟩ := hg
  obtain ⟨a'', d'', -, eh⟩ := hh
  simp only [ef, eg, eh] at *
  exact no_moving_base a d a' d' a'' d'' (fun s t hst => ⟨nf hst, ng hst, nh hst⟩) h1 h2 h3

/-- The rays of `C` move with the formulas `F`, all right angles hold for all parameters, and the rays outside `C` keep the places `y`. -/
structure Flex (x y : V → E) (C : Set V) (F : V → ℝ → ℝ → E) : Prop where
  sweep : ∀ w ∈ C, Sweep (F w)
  inside : ∀ w ∈ C, ∀ w' ∈ C, (orthGraph x).Adj w w' → ∀ s t, ⟪F w s t, F w' s t⟫_ℝ = 0
  outside : ∀ w ∈ C, ∀ q ∉ C, (orthGraph x).Adj w q → ∀ s t, ⟪F w s t, y q⟫_ℝ = 0

/-- **Section 2 of the text.**  `v` is the exception, without a neighbour outside `C`; `P` is the piece of the two other rays of a base through
`v`, and its formulas are linear.  Then two labels fall together. -/
theorem no_flex_one (hx : ∀ v, x v ≠ 0) (nc : NoCollision x) (h3 : ∀ v, Third x v) (hy : RealEmbeddings.Assignment x y) {C P : Set V}
    {F : V → ℝ → ℝ → E} (hF : Flex x y C F) {v p q : V} (hv : v ∈ C) (vC : ∀ w, (orthGraph x).Adj v w → w ∈ C) (hPC : P ⊆ C)
    (hP : ∀ w ∈ P, ∀ w' ∈ C, w' ≠ v → (orthGraph x).Adj w w' → w' ∈ P) (lin : ∀ w ∈ P, LinForm (F w))
    (one : ∀ w ∈ P, ∀ q ∉ C, ∀ q' ∉ C, (orthGraph x).Adj w q → (orthGraph x).Adj w q' → q = q')
    (hp : p ∈ P) (hq : q ∈ P) (vp : (orthGraph x).Adj v p) (vq : (orthGraph x).Adj v q) (pq : (orthGraph x).Adj p q) : False := by
  have place := fun {s t : ℝ} (h : s ≠ 0 ∨ t ≠ 0) => exists_limit hy hF.sweep hF.inside hF.outside h
  -- `p` and `q` have no neighbour outside `C`
  have key : ∀ p ∈ P, ∀ q ∈ P, (orthGraph x).Adj v p → (orthGraph x).Adj v q → (orthGraph x).Adj p q →
      ∀ h, (orthGraph x).Adj p h → h ∈ C := by
    intro p hp q hq vp vq pq h ph
    by_contra hh
    obtain ⟨s, t, hst, h0⟩ := (lin q hq).meet (y h)
    obtain ⟨z, hz, zo, zi⟩ := place hst
    have zp := zi p (hPC hp) ((lin p hp).ne hst)
    have zq := zi q (hPC hq) ((lin q hq).ne hst)
    obtain ⟨r, hr⟩ := parallel_orth (hz.ne_zero p) (hz.ne_zero q) (hz.orth p q pq.1 pq.2) (hz.ne_zero h) (hz.orth v p vp.1 vp.2)
      (hz.orth v q vq.1 vq.2) (hz.orth h p ph.symm.1 ph.symm.2) (by rw [zq, zo h hh, real_inner_comm]; exact h0)
    exact nc z hz h v (fun e => hh (e ▸ hv)) r hr
  have pC := key p hp q hq vp vq pq
  -- a third neighbour `w` of `p`
  obtain ⟨w, pw, wv, wq⟩ : ∃ w, (orthGraph x).Adj p w ∧ w ≠ v ∧ w ≠ q := by
    obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6⟩ := h3 p
    by_contra hcon
    push Not at hcon
    have ha := hcon a h1; have hb := hcon b h2; have hc := hcon c h4; have hab := h3.ne
    by_cases av : a = v
    · have bq := hb fun e => hab (av.trans e.symm)
      exact h6 ((hc fun e => h5 (e.trans av.symm)).trans bq.symm)
    · have bv : b = v := by by_contra h; exact hab ((ha av).trans (hb h).symm)
      exact h5 ((hc fun e => h6 (e.trans bv.symm)).trans (ha av).symm)
  have wP : w ∈ P := hP p hp w (pC w pw) wv pw
  have vw : ¬(orthGraph x).Adj w v := fun a => by
    obtain ⟨r, hr⟩ := parallel_orth (hx p) (hx v) vp.symm.2 (hx q) pw.symm.2 a.2 pq.symm.2 vq.symm.2
    exact nc x ⟨hx, fun _ _ _ h => h⟩ q w wq.symm r hr
  -- a base through `w` with one ray `h` outside and one ray `a` in `P`
  have main : ∀ a ∈ C, ∀ h ∉ C, (orthGraph x).Adj w a → (orthGraph x).Adj w h → (orthGraph x).Adj a h → False := by
    intro a ha h hh wa wh ah
    have ap : a ≠ p := fun e => hh (pC h (e ▸ ah))
    obtain ⟨s, t, hst, h0⟩ := (lin p hp).meet (y h)
    obtain ⟨z, hz, zo, zi⟩ := place hst
    have zp := zi p (hPC hp) ((lin p hp).ne hst)
    obtain ⟨r, hr⟩ := parallel_orth (hz.ne_zero w) (hz.ne_zero h) (hz.orth w h wh.1 wh.2) (hz.ne_zero p) (hz.orth a w wa.symm.1 wa.symm.2)
      (hz.orth a h ah.1 ah.2) (hz.orth p w pw.1 pw.2) (by rw [zp, zo h hh]; exact h0)
    exact nc z hz p a ap.symm r hr
  obtain ⟨a, c, -, wa, wc, ac, -⟩ := h3 w
  by_cases ha : a ∈ C <;> by_cases hc : c ∈ C
  · have aP := hP w wP a ha (fun e => vw (e ▸ wa)) wa
    have cP := hP w wP c hc (fun e => vw (e ▸ wc)) wc
    exact no_linear_base (lin w wP) (lin a aP) (lin c cP) (hF.inside w (hPC wP) a ha wa) (hF.inside w (hPC wP) c hc wc)
      (hF.inside a ha c hc ac)
  · exact main a ha c hc wa wc ac
  · exact main c hc a ha wc wa ac.symm
  · exact ac.ne (one w wP a ha c hc wa wc)

/-- **No exception** (049h, section 2, for any placement `y`): all formulas are linear. -/
theorem no_flex_all (nc : NoCollision x) (h3 : ∀ v, Third x v) (hy : RealEmbeddings.Assignment x y) {C : Set V}
    {F : V → ℝ → ℝ → E} (hF : Flex x y C F) (lin : ∀ w ∈ C, LinForm (F w))
    (one : ∀ w ∈ C, ∀ q ∉ C, ∀ q' ∉ C, (orthGraph x).Adj w q → (orthGraph x).Adj w q' → q = q') {v : V} (hv : v ∈ C) : False := by
  -- a base through `v` with one ray `h` outside
  have main : ∀ a ∈ C, ∀ h ∉ C, ∀ w, (orthGraph x).Adj v a → (orthGraph x).Adj v h → (orthGraph x).Adj a h → (orthGraph x).Adj v w →
      w ≠ a → w ≠ h → False := by
    intro a ha h hh w va vh ah vw wa wh
    have hw : w ∈ C := by by_contra hw; exact wh (one v hv w hw h hh vw vh)
    obtain ⟨s, t, hst, h0⟩ := (lin w hw).meet (y h)
    obtain ⟨z, hz, zo, zi⟩ := exists_limit hy hF.sweep hF.inside hF.outside hst
    have zw := zi w hw ((lin w hw).ne hst)
    obtain ⟨r, hr⟩ := parallel_orth (hz.ne_zero v) (hz.ne_zero h) (hz.orth v h vh.1 vh.2) (hz.ne_zero w) (hz.orth a v va.symm.1 va.symm.2)
      (hz.orth a h ah.1 ah.2) (hz.orth w v vw.symm.1 vw.symm.2) (by rw [zw, zo h hh]; exact h0)
    exact nc z hz w a wa r hr
  obtain ⟨a, c, w, va, vc, ac, vw, wa, wc⟩ := h3 v
  by_cases ha : a ∈ C <;> by_cases hc : c ∈ C
  · exact no_linear_base (lin v hv) (lin a ha) (lin c hc) (hF.inside v hv a ha va) (hF.inside v hv c hc vc) (hF.inside a ha c hc ac)
  · exact main a ha c hc w va vc ac vw wa wc
  · exact main c hc a ha w vc va ac.symm vw wc wa
  · exact ac.ne (one v hv a ha c hc va vc)

end OneOffPlanes
