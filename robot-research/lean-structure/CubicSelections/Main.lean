import CubicSelections.Diag
import CubicSelections.StarHit
import CubicSelections.NormalForm
import CubicCurve.Main
import FrameCubics.Systems

/-!
# Main theorems: 067g, 067h, 067i, 067j without hypotheses

* `three_coherent_selections`: the zero frames of every nonzero harmonic cubic have three coherent
  selections without a common ray.  Hence `three_selections` and `zero_frames_colourable`, the two
  hypotheses of the library `FrameCubics`.
* `seven_listed_bases`, `ks_seven_listed` (067i); `forced_one_full`, `coherent_omitting`, `third_of_weight`,
  `bases_missing_full` (067j).
-/

open scoped InnerProductSpace
open TriangleRules (E IsKS)
open FrameCubics

namespace CubicSelections

variable {C : E → E → E → ℝ}

/-- Of three points at most two can be a strict maximum or a strict minimum. -/
theorem not_three (r f : Fin 3 → ℝ) (h : ∀ o i, i ≠ o → r o * f i < r o * f o) : False := by
  have a := h 0 1 (by decide)
  have a' := h 0 2 (by decide)
  have b := h 1 0 (by decide)
  have b' := h 1 2 (by decide)
  have d := h 2 0 (by decide)
  have d' := h 2 1 (by decide)
  have pos : ∀ r x y : ℝ, 0 < r → r * x < r * y → x < y := fun r x y hr h => lt_of_mul_lt_mul_left h hr.le
  have neg : ∀ r x y : ℝ, r < 0 → r * x < r * y → y < x := fun r x y hr h => by
    by_contra hn
    push Not at hn
    linarith [mul_le_mul_of_nonpos_left hn hr.le]
  have n : ∀ o, r o ≠ 0 := by
    intro o e
    obtain ⟨j, -, jo, -⟩ := others o
    have := h o j jo
    rw [e] at this; linarith
  rcases lt_or_gt_of_ne (n 0) with p0 | p0 <;> rcases lt_or_gt_of_ne (n 1) with p1 | p1 <;>
    rcases lt_or_gt_of_ne (n 2) with p2 | p2
  · linarith [neg _ _ _ p0 a, neg _ _ _ p1 b]
  · linarith [neg _ _ _ p0 a, neg _ _ _ p1 b]
  · linarith [neg _ _ _ p0 a', neg _ _ _ p2 d]
  · linarith [pos _ _ _ p1 b', pos _ _ _ p2 d']
  · linarith [neg _ _ _ p1 b', neg _ _ _ p2 d']
  · linarith [pos _ _ _ p0 a', pos _ _ _ p2 d]
  · linarith [pos _ _ _ p0 a, pos _ _ _ p1 b]
  · linarith [pos _ _ _ p0 a, pos _ _ _ p1 b]

/-- **The star.** -/
theorem star_three (hC : IsCubic C) {p : Fin 3 → ℝ} {e : Fin 3 → E} {τ : E} {A : ℝ} (h : Star C p e τ A) : HasThree C := by
  obtain ⟨b0, b1⟩ := abs_lt.1 h.bound
  set φ := Real.arccos (A / 2) with hφ
  have hA : A = 2 * Real.cos φ := by rw [hφ, Real.cos_arccos (by linarith) (by linarith)]; ring
  have h0 : 0 < φ := Real.arccos_pos.2 (by linarith)
  have h1 : φ < Real.pi := by
    refine lt_of_le_of_ne (Real.arccos_le_pi _) fun q => ?_
    rw [q, Real.cos_pi] at hA; linarith
  have s := star_selection hC h h0 h1 hA
  refine ⟨_, _, _, (s 0).1, (s 1).1, (s 2).1, (s 0).2, (s 1).2, (s 2).2, fun x hx => ?_⟩
  have key : ∀ o, ∃ r : ℝ, ∀ i, i ≠ o → r * ⟪e i, x⟫_ℝ < r * ⟪e o, x⟫_ℝ := by
    intro o
    have : x ∈ Sel (StarN p e τ φ o) := by fin_cases o; exacts [hx.1, hx.2.1, hx.2.2]
    obtain ⟨r, ψ, -, -, η, -, -, -, k1, k2, -⟩ := Sel.rep this
    refine ⟨r, fun i hi => ?_⟩
    have := (k2 i hi).trans k1
    rwa [inner_smul_right, inner_smul_right] at this
  choose r hr using key
  exact not_three r _ hr

/-- **The Petersen case**: one of the four selections of 067f, for the points 0, 1, 2. -/
theorem four_three {p : Fin 4 → ℝ} {e : Fin 4 → E} (h : FourPoints C p e) : HasThree C := by
  set f : E → Fin 4 → ℝ := fun x i => ⟪e i, x⟫_ℝ with hf
  have fs : ∀ (r : ℝ) x, f (r • x) = r • f x := fun r x => by
    funext i; simp only [hf, inner_smul_right, Pi.smul_apply, smul_eq_mul]
  have m0 : ∀ x, CubicCurve.mean p (f x) = 0 := h.mean_zero
  have m1 : ∀ x y, CubicCurve.mean p (f x * f y) = ⟪x, y⟫_ℝ := h.isometry
  have ne : ∀ x, x ≠ 0 → f x ≠ 0 := fun x hx e => hx (inner_self_eq_zero.1 (by
    rw [← m1, e]; simp [CubicCurve.mean]))
  obtain ⟨k, k0, hk⟩ := h.cubic
  have sel : ∀ o : Fin 4, IsSelection C {x | CubicCurve.Selected p o (f x)} := fun o =>
    { ray := fun r x hr => by simp only [Set.mem_ofPred_eq, fs]; exact CubicCurve.selected_smul hr
      indep := fun x hx y hy => by rw [← m1]; exact CubicCurve.pair_rule h.weight (m0 x) (m0 y) hx hy
      hits := fun a b c g e0 => by
        have B : CubicCurve.IsBase p (f a) (f b) (f c) :=
          ⟨⟨ne a g.ne_a, ne b g.ne_b, ne c g.ne_c⟩, ⟨m0 a, m0 b, m0 c⟩, by rw [m1]; exact g.ab, by rw [m1]; exact g.ac,
            by rw [m1]; exact g.bc⟩
        rw [hk a b c g] at e0
        obtain ⟨i, hi⟩ := (B.zeroFrame ((mul_eq_zero.1 e0).resolve_left k0)).exists_selected h.weight o
        fin_cases i
        exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)] }
  have rep : ∀ (o : Fin 4) x, CubicCurve.Selected p o (f x) →
      ∃ r : ℝ, CubicCurve.Isolates o (r • f x) ∧ 0 ≤ CubicCurve.potential p (r • f x) := by
    rintro o x (⟨r, h1, h2⟩ | ⟨r, h1, -⟩)
    exacts [⟨r, h1, h2.le⟩, ⟨r, h1.isolates, h1.potential_zero.ge⟩]
  have coh : ∀ o : Fin 4, Coherent {x | CubicCurve.Selected p o (f x)} := by
    intro o
    refine ⟨{a | CubicCurve.Selected p o (f a) ∧ CubicCurve.Isolates o (f a) ∧ 0 ≤ CubicCurve.potential p (f a)}, ?_, fun x hx => ?_⟩
    · rintro a ⟨a1, a2, a3⟩ b ⟨b1, b2, b3⟩
      have := CubicCurve.potential_add_le h.weight (m0 a) (m0 b) (a2.mul_pos b2)
      rw [m1] at this
      exact lt_of_le_of_ne (by linarith) ((sel o).indep a a1 b b1).symm
    · obtain ⟨r, h1, h2⟩ := rep o x hx
      have r0 : r ≠ 0 := by
        rintro rfl
        have := h1.1
        simp only [zero_smul, Pi.zero_apply] at this
        linarith
      refine ⟨r, r0, ((sel o).ray r x r0).2 hx, ?_, ?_⟩ <;> rw [fs] <;> assumption
  refine ⟨_, _, _, sel 0, sel 1, sel 2, coh 0, coh 1, coh 2, fun x hx => ?_⟩
  have key : ∀ o : Fin 3, ∃ r : ℝ, ∀ i : Fin 3, i ≠ o → r * f x i.castSucc < r * f x o.castSucc := by
    intro o
    have : CubicCurve.Selected p o.castSucc (f x) := by fin_cases o; exacts [hx.1, hx.2.1, hx.2.2]
    obtain ⟨r, h1, -⟩ := rep _ x this
    exact ⟨r, fun i hi => (h1.2 i.castSucc fun q => hi (Fin.castSucc_injective _ q)).trans h1.1⟩
  choose r hr using key
  exact not_three r (fun i => f x i.castSucc) hr

/-- A harmonic cubic that vanishes on all frames is 0. -/
theorem exists_nonzero_frame (hC : IsCubic C) (hh : IsHarmonic C) (h0 : ∃ a b c, C a b c ≠ 0) : ∃ x y z, IsFrame x y z ∧ C x y z ≠ 0 := by
  obtain ⟨x, y, z, h1, h2, h3, h⟩ := CubicCurve.IsHarmonic.exists_frame ⟨hC.add, hC.smul, hC.swap, hC.swap'⟩ hh h0
  refine ⟨x, y, z, ⟨?_, ?_, ?_, h1, h2, h3⟩, h⟩
  · rintro rfl; exact h (by simpa using hC.smul 0 0 y z)
  · rintro rfl; exact h (by simpa using hC.smul2 0 x 0 z)
  · rintro rfl; exact h (by simpa using hC.smul3 0 x y 0)

/-- **A special triangle**, zonal cubics included. -/
theorem diagonal_three (hC : IsCubic C) (hh : IsHarmonic C) (h0 : ∃ a b c, C a b c ≠ 0) {u : OrthonormalBasis (Fin 3) ℝ E}
    {c : Fin 3 → ℝ} (h : Diagonal C u c) : HasThree C := by
  by_cases two : ∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0
  · -- two axes and the octant
    obtain ⟨i, j, ij, ci, cj⟩ := two
    have sg : ∀ i, ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ r * c i = |c i| := by
      intro i
      rcases le_total 0 (c i) with h | h
      · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h, neg_one_mul]⟩
    choose r hr hr' using sg
    obtain ⟨w, hw⟩ := exists_signed u hr
    have rr : ∀ i, r i * r i = 1 := fun i => by rcases hr i with h | h <;> rw [h] <;> norm_num
    have wu : ∀ i x, |c i| * ⟪w i, x⟫_ℝ = c i * ⟪u i, x⟫_ℝ := fun i x => by
      rw [hw, inner_smul_left, ← hr', conj_trivial]; linear_combination (c i * ⟪u i, x⟫_ℝ) * rr i
    have p12 : 0 < |c 1| + |c 2| := by
      have q : c 1 ≠ 0 ∨ c 2 ≠ 0 := by
        by_contra hn
        push Not at hn
        have : ∀ l, c l ≠ 0 → l = 0 := fun l hl => by
          fin_cases l
          exacts [rfl, absurd hn.1 hl, absurd hn.2 hl]
        exact ij ((this i ci).trans (this j cj).symm)
      rcases q with q | q
      · linarith [abs_pos.2 q, abs_nonneg (c 2)]
      · linarith [abs_pos.2 q, abs_nonneg (c 1)]
    have oct : IsSelection C (octSet w) := octSet_selection w (abs_nonneg (c 0)) (abs_nonneg _) (abs_nonneg _) p12 fun x y z f e => by
      rw [h x y z f, Fin.sum_univ_three] at e
      have k : ∀ i, |c i| * (⟪w i, x⟫_ℝ * ⟪w i, y⟫_ℝ * ⟪w i, z⟫_ℝ) = r i * r i * (c i * (⟪u i, x⟫_ℝ * ⟪u i, y⟫_ℝ * ⟪u i, z⟫_ℝ)) := fun i => by
        have : ∀ x, ⟪w i, x⟫_ℝ = r i * ⟪u i, x⟫_ℝ := fun x => by rw [hw, inner_smul_left, conj_trivial]
        rw [← mul_assoc, ← mul_assoc, wu, this y, this z]; ring
      rw [k 0, k 1, k 2, rr, rr, rr]; linarith
    obtain ⟨s1, k1⟩ := diag_selection hC h ci
    obtain ⟨s2, k2⟩ := diag_selection hC h cj
    refine ⟨_, _, _, s1, s2, oct, k1, k2, octSet_coherent w, fun x ⟨x1, x2, x3⟩ => ?_⟩
    obtain ⟨a, φ, -, -, a1, a2, -⟩ := Sel.rep x1
    obtain ⟨b, ψ, -, -, b1, b2, -⟩ := Sel.rep x2
    have a2 := a2 j ij.symm
    have b2 := b2 i ij
    rw [inner_smul_right] at a1 a2 b1 b2
    -- the two coordinates have opposite signs
    obtain ⟨X, hX⟩ : ∃ X, X = c i * ⟪u i, x⟫_ℝ := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = c j * ⟪u j, x⟫_ℝ := ⟨_, rfl⟩
    have a1 : 1 < a * X := by rw [hX]; linarith
    have a2 : a * Y < 1 := by rw [hY]; linarith
    have b1 : 1 < b * Y := by rw [hY]; linarith
    have b2 : b * X < 1 := by rw [hX]; linarith
    have neg : X * Y < 0 := by
      by_contra hn
      push Not at hn
      have q : 0 ≤ a * b := by
        have : 0 < (a * X) * (b * Y) := mul_pos (by linarith) (by linarith)
        by_contra hq
        push Not at hq
        nlinarith [mul_nonneg hn (neg_nonneg.2 hq.le)]
      have e1 : 0 < a * (X - Y) := by linarith
      have e2 : 0 < b * (Y - X) := by linarith
      nlinarith [mul_pos e1 e2, mul_nonneg q (sq_nonneg (X - Y))]
    have prod : 0 ≤ ⟪w i, x⟫_ℝ * ⟪w j, x⟫_ℝ := by
      obtain ⟨-, o1, o2, o3⟩ := x3
      revert ij
      clear * - o1 o2 o3
      fin_cases i <;> fin_cases j <;> intro ij <;> first
        | exact absurd rfl ij
        | exact o1
        | exact o2
        | exact o3
        | (rw [mul_comm]; exact o1)
        | (rw [mul_comm]; exact o2)
        | (rw [mul_comm]; exact o3)
    have : X * Y = |c i| * |c j| * (⟪w i, x⟫_ℝ * ⟪w j, x⟫_ℝ) := by
      rw [hX, hY, ← wu, ← wu]; ring
    have := mul_nonneg (mul_nonneg (abs_nonneg (c i)) (abs_nonneg (c j))) prod
    linarith
  · -- one coefficient: two disjoint quadrants
    push Not at two
    obtain ⟨x, y, z, f, hne⟩ := exists_nonzero_frame hC hh h0
    obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hne (by rw [h x y z f]; exact Finset.sum_eq_zero fun i _ => by rw [hn i, zero_mul])
    have val : ∀ x y z, IsFrame x y z → C x y z = 0 → ⟪u k, x⟫_ℝ * ⟪u k, y⟫_ℝ * ⟪u k, z⟫_ℝ = 0 := by
      intro x y z f e
      rw [h x y z f, Finset.sum_eq_single k (fun i _ hi => by rw [two k i hi.symm hk, zero_mul])
        (fun q => absurd (Finset.mem_univ k) q)] at e
      exact (mul_eq_zero.1 e).resolve_left hk
    obtain ⟨v, hv⟩ := exists_pole (u.orthonormal.ne_zero k)
    rw [u.orthonormal.1 k, one_smul] at hv
    rw [hv] at val
    have f := onb_frame v
    obtain ⟨w, h1, h2, h3⟩ := (⟨f.ne_b, smul_ne_zero (by norm_num) f.ne_a, f.ne_c, by rw [inner_smul_right, real_inner_comm, f.ab, mul_zero],
        f.bc, by rw [inner_smul_left, f.ac, mul_zero]⟩ : IsFrame (v 1) ((-1 : ℝ) • v 0) (v 2)).onb
    rw [v.orthonormal.1 1, one_smul] at h1
    rw [norm_smul, v.orthonormal.1 0] at h2
    rw [v.orthonormal.1 2, one_smul] at h3
    norm_num at h2
    have s1 : IsSelection C (octSet v) := octSet_selection v (c0 := 0) (c1 := 0) (c2 := 1) le_rfl le_rfl zero_le_one (by norm_num)
      fun x y z f e => by rw [val x y z f e]; ring
    have s2 : IsSelection C (octSet w) := octSet_selection w (c0 := 0) (c1 := 0) (c2 := 1) le_rfl le_rfl zero_le_one (by norm_num)
      fun x y z f e => by rw [← h3, val x y z f e]; ring
    refine ⟨_, _, _, s1, s2, s1, octSet_coherent v, octSet_coherent w, octSet_coherent v, ?_⟩
    rintro y ⟨⟨a0, a1, -, -⟩, ⟨b0, b1, -, -⟩, -⟩
    rw [← h1, ← h2] at b1
    rw [← h1] at b0
    rw [inner_neg_left] at b1
    exact (mul_ne_zero a0 b0) (le_antisymm (by linarith) a1)

/-- **067i and 067j, the statement about cubics.**  The zero frames of every nonzero harmonic cubic have three
coherent selections without a common ray. -/
theorem three_coherent_selections (hC : IsCubic C) (hh : IsHarmonic C) (h0 : ∃ a b c, C a b c ≠ 0) : HasThree C := by
  rcases classification hC hh with ⟨u, c, h⟩ | ⟨p, e, h⟩ | ⟨p, e, τ, A, h⟩
  exacts [diagonal_three hC hh h0 h, four_three h, star_three hC h]

/-- **The colouring statement of 067j.** -/
theorem three_selections : ThreeSelections := fun _ hC hh h0 => by
  obtain ⟨S₁, S₂, S₃, h1, h2, h3, -, -, -, h⟩ := three_coherent_selections hC hh h0
  exact ⟨S₁, S₂, S₃, h1, h2, h3, h⟩

/-- **The colouring statement of 067i.** -/
theorem zero_frames_colourable : ZeroFramesColourable := three_selections.one

/-! ### Consequences for families of bases -/

variable {V : Type*} {x : V → E} {T : Set (Finset V)}

/-- **067i.**  In every uncolourable family, finite or infinite, the listed bases alone span all harmonic cubics,
and seven of them have independent polynomials. -/
theorem seven_listed_bases (hB : Bases x T) (hU : Uncolourable x T) : FullRank x T := listed_bases zero_frames_colourable hB hU

/-- **067i for Kochen-Specker systems.** -/
theorem ks_seven_listed {V : Type} {x : V → E} (h : IsKS x) : FullRank x (allBases x) := ks_listed zero_frames_colourable h

/-- **067j.**  A family, colourable or not, in which some `v` is 1 in every colouring has full rank. -/
theorem forced_one_full (hB : Bases x T) {v : V} (hv : ForcesOne x T v) : FullRank x T := forced_one three_selections hB hv

/-- **067j, first statement.**  Without full rank, for every ray `y` there is a coherent colouring that omits `y`. -/
theorem coherent_omitting (hB : Bases x T) (hr : ¬FullRank x T) (y : E) :
    ∃ S : Set E, IsColouring x T {v | x v ∈ S} ∧ Coherent S ∧ y ∉ S := by
  by_contra hn
  push Not at hn
  refine hr (fullRank_of_no_cubic hB fun C hC hh hv => ?_)
  by_contra h0
  push Not at h0
  obtain ⟨S₁, S₂, S₃, h1, h2, h3, c1, c2, c3, h⟩ := three_coherent_selections hC hh h0
  exact h y ⟨hn _ (h1.colouring hB hv) c1, hn _ (h2.colouring hB hv) c2, hn _ (h3.colouring hB hv) c3⟩

open Classical in
/-- **067j, weights.**  Without full rank some colouring omits at least one third of any weight. -/
theorem third_of_weight (hB : Bases x T) (hr : ¬FullRank x T) (F : Finset V) (w : V → ℝ) (hw : ∀ v ∈ F, 0 ≤ w v) :
    ∃ c, IsColouring x T c ∧ (∑ v ∈ F, w v) / 3 ≤ ∑ v ∈ F with v ∉ c, w v := third_omitted three_selections hB hr F w hw

/-- **067j, bases missing a ray.**  In an uncolourable family let the rays perpendicular to `a` that occur in a
listed basis missing `a` all lie on one line.  Then the listed bases missing `a` have full rank. -/
theorem bases_missing_full (hB : Bases x T) (hU : Uncolourable x T) (a : V)
    (h1 : ∀ v w, Covered {t ∈ T | a ∉ t} v → Covered {t ∈ T | a ∉ t} w → ⟪x a, x v⟫_ℝ = 0 → ⟪x a, x w⟫_ℝ = 0 →
      ∃ r : ℝ, x w = r • x v) : FullRank x {t ∈ T | a ∉ t} := bases_missing three_selections hB hU a h1

end CubicSelections
