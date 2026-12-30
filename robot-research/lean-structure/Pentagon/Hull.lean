import Pentagon.Ring
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! 005: the hull of the diagonals of one ring. -/

open scoped InnerProductSpace

namespace Pentagon

open TriangleRules Interval

/-! ### Two other forms of the set -/

theorem F_le_iff {D a b c : ℝ} (hD : 0 < D) (ha : 0 < a) (hb : 0 < b) :
    F (a / D) (b / D) ≤ c / D ↔ D ^ 2 * (D + a + b) ≤ c * a * b := by
  have : F (a / D) (b / D) = D ^ 2 * (D + a + b) / (a * b) / D := by unfold F; field_simp; ring
  rw [this, div_le_div_iff_of_pos_right hD, div_le_iff₀ (mul_pos ha hb), mul_assoc]

theorem F_lt_iff {D a b c : ℝ} (hD : 0 < D) (ha : 0 < a) (hb : 0 < b) :
    F (a / D) (b / D) < c / D ↔ D ^ 2 * (D + a + b) < c * a * b := by
  have : F (a / D) (b / D) = D ^ 2 * (D + a + b) / (a * b) / D := by unfold F; field_simp; ring
  rw [this, div_lt_div_iff_of_pos_right hD, div_lt_iff₀ (mul_pos ha hb), mul_assoc]

theorem hullPoly : HullPoly := by
  ext x
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    rcases h1.eq_or_lt with e | hD
    · rw [← e]; have := mul_nonneg (mul_nonneg (h2 i) (h2 (i + 2))) (h2 (i + 3)); simpa using this
    · have p : ∀ j, 0 < wt x j := fun j => by
        have := mul_pos (h3 hD j).1 hD; rwa [div_mul_cancel₀ _ hD.ne'] at this
      exact (F_le_iff hD (p _) (p _)).1 (h3 hD i).2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun hD => ?_⟩
    have p : ∀ j, 0 < wt x j := fun j => by
      refine (h2 j).lt_of_ne fun e => ?_
      have a := h3 j
      have b := h2 (j + 2)
      have c := h2 (j + 3)
      rw [← e] at a
      have : 0 < defect x ^ 2 * (defect x + wt x (j + 2) + wt x (j + 3)) := by positivity
      linarith
    exact fun i => ⟨div_pos (p i) hD, (F_le_iff hD (p _) (p _)).2 (h3 i)⟩

/-- the linear inequalities -/
def halves : Set (Fin 5 → ℝ) := {x | 0 ≤ defect x ∧ (∀ i, 0 ≤ wt x i) ∧
  (∀ i, ∀ t : ℝ, 0 < t → 2 * t * defect x ≤ wt x i + t ^ 2 * wt x (i + 2)) ∧
  ∀ i, ∀ p q : ℝ, 0 < p → 0 < q → Tan x i p q}

/-- a violated inequality, explicitly -/
theorem separate {x : Fin 5 → ℝ} (h : x ∉ hull) : defect x < 0 ∨ (∃ i, wt x i < 0) ∨
    (∃ i, 0 < defect x ∧ 0 ≤ wt x (i + 2) ∧ wt x i +
      (defect x / (defect x + wt x (i + 2))) ^ 2 * wt x (i + 2) <
        2 * (defect x / (defect x + wt x (i + 2))) * defect x) ∨
    ∃ i, 0 < wt x (i + 2) / defect x ∧ 0 < wt x (i + 3) / defect x ∧
      ¬Tan x i (wt x (i + 2) / defect x) (wt x (i + 3) / defect x) := by
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2, c3, c4⟩ := hc
  refine h ⟨c1, c2, fun hD => ?_⟩
  have p : ∀ j, 0 < wt x j := fun j => by
    refine (c2 j).lt_of_ne fun e => ?_
    have a := c3 j hD (c2 _)
    have b := c2 (j + 2)
    rw [← e] at a
    generalize wt x (j + 2) = w at *
    have hs : 0 < defect x + w := by linarith
    have : (defect x / (defect x + w)) ^ 2 * w - 2 * (defect x / (defect x + w)) * defect x
        = -(defect x ^ 2 * (2 * defect x + w)) / (defect x + w) ^ 2 := by field_simp; ring
    have k : 0 < defect x ^ 2 * (2 * defect x + w) / (defect x + w) ^ 2 := by positivity
    rw [neg_div] at this
    linarith
  intro i
  refine ⟨div_pos (p i) hD, ?_⟩
  have a := div_pos (p (i + 2)) hD
  have b := div_pos (p (i + 3)) hD
  have t := c4 i a b
  unfold Tan at t
  have e2 : wt x (i + 2) = wt x (i + 2) / defect x * defect x := by field_simp
  have e3 : wt x (i + 3) = wt x (i + 3) / defect x * defect x := by field_simp
  rw [le_div_iff₀ hD]
  generalize wt x (i + 2) / defect x = A at *
  generalize wt x (i + 3) / defect x = B at *
  rw [e2, e3] at t
  have : F A B * defect x = (2 / A + 2 / B + 3 / (A * B)) * defect x
      - (1 + 1 / B) * (A * defect x) / A ^ 2 - (1 + 1 / A) * (B * defect x) / B ^ 2 := by
    unfold F; field_simp; ring
  linarith

theorem halves_sub : halves ⊆ hull := by
  rintro x ⟨h1, h2, h3, h4⟩
  by_contra h
  rcases separate h with c | ⟨i, c⟩ | ⟨i, hD, w, c⟩ | ⟨i, a, b, c⟩
  · linarith
  · linarith [h2 i]
  · exact absurd c (not_lt.2 (h3 i _ (div_pos hD (by linarith))))
  · exact c (h4 i _ _ a b)

theorem Tup.mem_halves {x : Fin 5 → ℝ} (h : Tup x) : x ∈ halves :=
  ⟨h.defect_nonneg, h.wt_nonneg, fun i _ ht => h.tan2 i ht, fun i _ _ hp hq => h.tan i hp hq⟩

theorem defect_mix (x y : Fin 5 → ℝ) {a b : ℝ} (h : a + b = 1) :
    defect (a • x + b • y) = a * defect x + b * defect y := by
  rw [defect_eq, defect_eq, defect_eq]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -2 * h

theorem wt_mix (x y : Fin 5 → ℝ) {a b : ℝ} (h : a + b = 1) (i : Fin 5) :
    wt (a • x + b • y) i = a * wt x i + b * wt y i := by
  unfold wt; rw [defect_mix x y h]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -h

theorem halves_convex : Convex ℝ halves := by
  rintro x ⟨x1, x2, x3, x4⟩ y ⟨y1, y2, y3, y4⟩ a b ha hb hab
  refine ⟨?_, fun i => ?_, fun i t ht => ?_, fun i p q hp hq => ?_⟩
  · rw [defect_mix x y hab]; positivity
  · rw [wt_mix x y hab]; have := x2 i; have := y2 i; positivity
  · rw [wt_mix x y hab, wt_mix x y hab, defect_mix x y hab]
    linarith [mul_le_mul_of_nonneg_left (x3 i t ht) ha, mul_le_mul_of_nonneg_left (y3 i t ht) hb]
  · unfold Tan
    rw [wt_mix x y hab, wt_mix x y hab, wt_mix x y hab, defect_mix x y hab]
    have := mul_le_mul_of_nonneg_left (x4 i p q hp hq) ha
    have := mul_le_mul_of_nonneg_left (y4 i p q hp hq) hb
    ring_nf at *; linarith

theorem defect_cont : Continuous defect := by unfold defect; fun_prop

theorem wt_cont (i : Fin 5) : Continuous fun x => wt x i := by
  unfold wt; have := defect_cont; fun_prop

theorem hull_closed : IsClosed hull := by
  rw [hullPoly]
  have d := defect_cont
  have w := wt_cont
  have a : IsClosed {x : Fin 5 → ℝ | ∀ i, 0 ≤ wt x i} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun i => isClosed_le continuous_const (w i)
  have b : IsClosed {x : Fin 5 → ℝ | ∀ i,
      defect x ^ 2 * (defect x + wt x (i + 2) + wt x (i + 3)) ≤ wt x i * wt x (i + 2) * wt x (i + 3)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le ((d.pow 2).mul ((d.add (w _)).add (w _)))
      (((w _).mul (w _)).mul (w _))
  exact (isClosed_le continuous_const d).inter (a.inter b)

/-! ### The decomposition -/

/-- The five corners with `D = 0`: `w k = 1`, the other `w` zero. -/
def corner (k : Fin 5) : Fin 5 → ℝ := fun j => if j = k + 2 ∨ j = k + 3 then 1 else 0

theorem corner_sum (c : Fin 5 → ℝ) (j : Fin 5) : ∑ k, c k * corner k j = c (j + 2) + c (j + 3) := by
  have e : ∀ k j : Fin 5, corner k j = (![![0, 0, 1, 1, 0], ![0, 0, 0, 1, 1], ![1, 0, 0, 0, 1], ![1, 1, 0, 0, 0],
      ![0, 1, 1, 0, 0] ] : Fin 5 → Fin 5 → ℝ) k j := by
    intro k j; unfold corner; fin_cases k <;> fin_cases j <;> first | exact if_pos (by decide) | exact if_neg (by decide)
  simp only [e, Fin.sum_univ_five]
  fin_cases j <;> simp <;> first | rfl | exact add_comm _ _

/-- 005: a point of the surface below `z`. -/
theorem below {z : Fin 5 → ℝ} (h0 : ∀ i, 0 < z i) (h : ∀ i, F (z (i + 2)) (z (i + 3)) ≤ z i) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ ∀ i, surf p q i ≤ z i := by
  have k : ∀ i, z (i + 2) + z (i + 3) + 1 ≤ z i * z (i + 2) * z (i + 3) := fun i => by
    have a := h0 (i + 2); have b := h0 (i + 3)
    have := h i
    have e : F (z (i + 2)) (z (i + 3)) = (z (i + 2) + z (i + 3) + 1) / (z (i + 2) * z (i + 3)) := by
      unfold F; field_simp; ring
    rw [e, div_le_iff₀ (mul_pos a b)] at this; linarith
  have k0 : z 2 + z 3 + 1 ≤ z 0 * z 2 * z 3 := k 0
  have k1 : z 3 + z 4 + 1 ≤ z 1 * z 3 * z 4 := k 1
  have k2 : z 4 + z 0 + 1 ≤ z 2 * z 4 * z 0 := k 2
  have k3 : z 0 + z 1 + 1 ≤ z 3 * z 0 * z 1 := k 3
  have k4 : z 1 + z 2 + 1 ≤ z 4 * z 1 * z 2 := k 4
  have p0 := h0 0; have p1 := h0 1; have p2 := h0 2; have p3 := h0 3; have p4 := h0 4
  -- it is enough to have four inequalities
  have fin : ∀ p q : ℝ, 0 < p → 0 < q → p ≤ z 0 → q ≤ z 1 → 1 + q ≤ z 2 * p → 1 + p ≤ z 4 * q →
      1 + p + q ≤ z 3 * (p * q) → ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ ∀ i, surf p q i ≤ z i := by
    intro p q hp hq a b c e f
    refine ⟨p, q, hp, hq, fun i => ?_⟩
    fin_cases i
    · exact a
    · exact b
    · exact (div_le_iff₀ hp).2 c
    · exact (div_le_iff₀ (mul_pos hp hq)).2 f
    · exact (div_le_iff₀ hq).2 e
  have q4 : 0 < z 1 * z 4 - 1 := by
    have : 0 < z 3 * (z 1 * z 4 - 1) := by nlinarith
    exact pos_of_mul_pos_right this p3.le
  have q2 : 0 < z 0 * z 2 - 1 := by
    have : 0 < z 3 * (z 0 * z 2 - 1) := by nlinarith
    exact pos_of_mul_pos_right this p3.le
  rcases le_or_gt (z 0) (z 1 * z 4 - 1) with a | a
  · rcases le_or_gt (z 1) (z 0 * z 2 - 1) with b | b
    · exact fin (z 0) (z 1) p0 p1 le_rfl le_rfl (by linarith) (by linarith) (by linarith)
    · refine fin (z 0) (z 0 * z 2 - 1) p0 q2 le_rfl b.le (by linarith) ?_ ?_
      · nlinarith
      · have : z 0 * (z 2 + 1) ≤ z 0 * (z 3 * (z 0 * z 2 - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) p0.le
        linarith
  · refine fin (z 1 * z 4 - 1) (z 1) q4 p1 a.le le_rfl ?_ (by linarith) ?_
    · nlinarith
    · have : z 1 * (z 4 + 1) ≤ z 1 * (z 3 * (z 1 * z 4 - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) p1.le
      linarith

/-- 005, sufficiency: every point of the hull is an explicit mixture of one point of the surface and
the five corners. -/
theorem decompose {x : Fin 5 → ℝ} (h : x ∈ hull) : ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ ∃ c : ℝ, 0 ≤ c ∧
    ∃ v : Fin 5 → ℝ, (∀ i, 0 ≤ v i) ∧ c + ∑ i, v i = 1 ∧ x = c • pt p q + ∑ i, v i • corner i := by
  obtain ⟨p, q, hp, hq, hy⟩ : ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ ∀ i, defect x * surf p q i ≤ wt x i := by
    rcases h.1.eq_or_lt with e | hD
    · exact ⟨1, 1, one_pos, one_pos, fun i => by rw [← e, zero_mul]; exact h.2.1 i⟩
    · obtain ⟨p, q, hp, hq, hy⟩ := below (z := fun i => wt x i / defect x) (fun i => (h.2.2 hD i).1)
        (fun i => (h.2.2 hD i).2)
      exact ⟨p, q, hp, hq, fun i => by have := (le_div_iff₀ hD).1 (hy i); linarith⟩
  have m := pt_defect hp hq
  have hS : 0 ≤ ∑ i, surf p q i := Finset.sum_nonneg fun i _ => (surf_pos hp hq i).le
  refine ⟨p, q, hp, hq, defect x * (3 + ∑ i, surf p q i), mul_nonneg h.1 (by linarith),
    fun i => wt x i - defect x * surf p q i, fun i => sub_nonneg.2 (hy i), ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith [mass x]
  · funext j
    have e := inverse (pt p q) j
    rw [pt_wt hp hq, pt_wt hp hq] at e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [corner_sum, e, inverse x j]
    linear_combination -(defect x * (1 + surf p q (j + 2) + surf p q (j + 3))) * m

theorem hull_sub {K : Set (Fin 5 → ℝ)} (hK : Convex ℝ K) (h1 : ∀ p q, 0 < p → 0 < q → pt p q ∈ K)
    (h2 : ∀ k, corner k ∈ K) : hull ⊆ K := by
  intro x h
  obtain ⟨p, q, hp, hq, c, hc, v, hv, s, rfl⟩ := decompose h
  have := hK.sum_mem (t := Finset.univ) (w := fun o : Option (Fin 5) => o.elim c v)
    (z := fun o => o.elim (pt p q) corner) (by rintro (_ | i) -; exacts [hc, hv i])
    (by rw [Fintype.sum_option]; exact s) (by rintro (_ | i) -; exacts [h1 p q hp hq, h2 i])
  rwa [Fintype.sum_option] at this

/-! ### The corners -/

theorem corner_rot (k : Fin 5) : corner k = rot (-k) (corner 0) := by
  funext j; revert k j; simp only [corner, rot]
  intro k j; congr 1; revert k j; decide

theorem IsRing.rot {r : Fin 5 → E} (h : IsRing r) (k : Fin 5) : IsRing fun i => r (k + i) :=
  ⟨fun _ => h.ne_zero _, fun i => by have := h.orth (k + i); rwa [add_assoc] at this⟩

theorem corner_folded (k : Fin 5) : corner k ∈ folded := by
  let r : Fin 5 → E := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[0, 1, 0], !₂[0, 0, 1] ]
  have hr : IsRing r := by
    constructor
    · intro i h
      have h0 := congrArg (fun v : E => v 0) h
      have h1 := congrArg (fun v : E => v 1) h
      have h2 := congrArg (fun v : E => v 2) h
      fin_cases i <;> simp [r] at h0 h1 h2
    · intro i; rw [inner_eq]; fin_cases i <;> simp [r]
  refine ⟨fun i => r (-k + i), hr.rot _, ?_⟩
  rw [corner_rot]
  have : diag r = corner 0 := by
    funext i; unfold diag; rw [csq_coord]; fin_cases i <;> simp [r, corner, Fin.ext_iff]
  rw [← this]; funext i; simp only [diag, Pentagon.rot, add_assoc]

theorem corner_closure (k : Fin 5) : corner k ∈ closure genuine := by
  let f : ℝ → Fin 5 → ℝ := fun e => ![e ^ 2 / (1 + e ^ 2), e / (1 + e), 1 / (1 + e + e ^ 2),
    1 / (1 + e + e ^ 2 + e ^ 3), e / (1 + e + e ^ 2)]
  have f0 : f 0 = corner 0 := by
    funext i; fin_cases i <;> simp [f, corner, Fin.ext_iff]
  have fc : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have rc : Continuous (rot (-k)) := by unfold rot; fun_prop
  have := (rc.tendsto _).comp fc
  rw [f0, ← corner_rot] at this
  refine mem_closure_of_tendsto this ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have he : 0 < e := he
  have : f e = pt (1 / e ^ 2) (1 / e) := by
    funext i; fin_cases i <;> simp [f, pt, surf] <;> field_simp <;> ring
  have p1 : 0 < 1 / e ^ 2 := by positivity
  have p2 : 0 < 1 / e := by positivity
  simp only [Function.comp]
  rw [this, genuine_iff, defect_rot]
  exact ⟨(pt_tup p1 p2).rot _, (pt_tup p1 p2).defect_pos (pt_lt p1 p2)⟩

/-! ### The theorems -/

theorem pt_genuine {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : pt p q ∈ genuine := by
  obtain ⟨r, a, b, c⟩ := exists_ring hp hq; exact ⟨r, a, b, c⟩

theorem genuine_sub : genuine ⊆ folded := fun _ ⟨r, a, _, c⟩ => ⟨r, a, c⟩

theorem folded_sub : folded ⊆ halves := by rintro _ ⟨r, h, rfl⟩; exact h.tup.mem_halves

theorem hullFolded : HullFolded :=
  Set.Subset.antisymm ((convexHull_min folded_sub halves_convex).trans halves_sub)
    (hull_sub (convex_convexHull ℝ _) (fun _ _ hp hq => subset_convexHull ℝ _ (genuine_sub (pt_genuine hp hq)))
      fun k => subset_convexHull ℝ _ (corner_folded k))

theorem hullTheorem : HullTheorem :=
  Set.Subset.antisymm
    (closure_minimal ((convexHull_min (genuine_sub.trans folded_sub) halves_convex).trans halves_sub) hull_closed)
    (hull_sub (convex_convexHull ℝ _).closure
      (fun _ _ hp hq => subset_closure (subset_convexHull ℝ _ (pt_genuine hp hq)))
      fun k => closure_mono (subset_convexHull ℝ _) (corner_closure k))

theorem hull_eq_halves : hull = halves :=
  Set.Subset.antisymm (hullFolded ▸ convexHull_min folded_sub halves_convex) halves_sub

/-! ### Without the closure -/

theorem interior_sub {C O : Set (Fin 5 → ℝ)} (hC : Convex ℝ C) (hO : IsOpen O) (h : O ⊆ closure C) :
    O ⊆ C := by
  intro x hx
  have o := interior_maximal h hO
  have ne : (interior (closure C)).Nonempty := ⟨x, o hx⟩
  have top : affineSpan ℝ C = ⊤ := by
    refine top_unique ?_
    have t : affineSpan ℝ (closure C) = ⊤ := affineSpan_eq_top_of_nonempty_interior
      (by rwa [hC.closure.convexHull_eq])
    rw [← t]
    refine affineSpan_le.2 (closure_minimal (subset_affineSpan ℝ C) ?_)
    exact AffineSubspace.closed_of_finiteDimensional _
  have := hC.interior_closure_eq_interior_of_nonempty_interior (hC.interior_nonempty_iff_affineSpan_eq_top.2 top)
  exact interior_subset (this ▸ o hx)

def strict : Set (Fin 5 → ℝ) := {x | 0 < defect x ∧ (∀ i, 0 < wt x i) ∧
  ∀ i, F (wt x (i + 2) / defect x) (wt x (i + 3) / defect x) < wt x i / defect x}

theorem strict_open : IsOpen strict := by
  have e : strict = {x | 0 < defect x ∧ (∀ i, 0 < wt x i) ∧ ∀ i,
      defect x ^ 2 * (defect x + wt x (i + 2) + wt x (i + 3)) < wt x i * wt x (i + 2) * wt x (i + 3)} := by
    ext x; constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, b, fun i => (F_lt_iff a (b _) (b _)).1 (c i)⟩
    · rintro ⟨a, b, c⟩; exact ⟨a, b, fun i => (F_lt_iff a (b _) (b _)).2 (c i)⟩
  rw [e]
  have d := defect_cont
  have w := wt_cont
  have a : IsOpen {x : Fin 5 → ℝ | ∀ i, 0 < wt x i} := by
    rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (w i)
  have b : IsOpen {x : Fin 5 → ℝ | ∀ i,
      defect x ^ 2 * (defect x + wt x (i + 2) + wt x (i + 3)) < wt x i * wt x (i + 2) * wt x (i + 3)} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt ((d.pow 2).mul ((d.add (w _)).add (w _)))
      (((w _).mul (w _)).mul (w _))
  exact (isOpen_lt continuous_const d).inter (a.inter b)

theorem eq_of_two {x y : Fin 5 → ℝ} (hx : Tup x) (hy : Tup y) (dx : 0 < defect x) (dy : 0 < defect y)
    (i : Fin 5) (h2 : wt x (i + 2) / defect x = wt y (i + 2) / defect y)
    (h3 : wt x (i + 3) / defect x = wt y (i + 3) / defect y) : x = y := by
  have e : rot (i + 2) x = rot (i + 2) y := by
    have a := (hx.rot (i + 2)).eq_pt (by rwa [defect_rot])
    have b := (hy.rot (i + 2)).eq_pt (by rwa [defect_rot])
    rw [a, b]
    simp only [defect_rot, wt_rot, add_zero, add_assoc]
    rw [h2, show (2 + 1 : Fin 5) = 3 from rfl, h3]
  funext j
  have := congrFun e (j - (i + 2))
  simpa [rot] using this

theorem hullOpen : HullOpen := by
  refine Set.Subset.antisymm ?_ (Set.union_subset (subset_convexHull ℝ _) ?_)
  · intro x hx
    -- D and all w are positive
    have pos : x ∈ {x | 0 < defect x ∧ ∀ i, 0 < wt x i} := by
      refine convexHull_min ?_ ?_ hx
      · intro y hy
        obtain ⟨h, d⟩ := genuine_iff.1 hy
        exact ⟨d, h.wt_pos d⟩
      · rintro u ⟨u1, u2⟩ v ⟨v1, v2⟩ a b ha hb hab
        have mix : ∀ s t : ℝ, 0 < s → 0 < t → 0 < a * s + b * t := by
          intro s t hs ht
          rcases ha.eq_or_lt with rfl | ha'
          · have : b = 1 := by linarith
            subst this; linarith
          · have := mul_pos ha' hs; have := mul_nonneg hb ht.le; linarith
        exact ⟨by rw [defect_mix u v hab]; exact mix _ _ u1 v1,
          fun i => by rw [wt_mix u v hab]; exact mix _ _ (u2 i) (v2 i)⟩
    obtain ⟨hD, hw⟩ := pos
    have hh : x ∈ hull := by rw [← hullTheorem]; exact subset_closure hx
    by_cases hs : ∀ i, F (wt x (i + 2) / defect x) (wt x (i + 3) / defect x) < wt x i / defect x
    · exact Or.inr ⟨hD, hw, hs⟩
    left
    push Not at hs
    obtain ⟨i, hi⟩ := hs
    have hi := le_antisymm hi (hh.2.2 hD i).2
    -- the face of the tangent there
    set p := wt x (i + 2) / defect x with hp
    set q := wt x (i + 3) / defect x with hq
    have p0 : 0 < p := div_pos (hw _) hD
    have q0 : 0 < q := div_pos (hw _) hD
    let L : (Fin 5 → ℝ) → ℝ := fun y => wt y i + (1 + 1 / q) * wt y (i + 2) / p ^ 2
      + (1 + 1 / p) * wt y (i + 3) / q ^ 2 - (2 / p + 2 / q + 3 / (p * q)) * defect y
    have Lmix : ∀ u v : Fin 5 → ℝ, ∀ a b : ℝ, a + b = 1 → L (a • u + b • v) = a * L u + b * L v := by
      intro u v a b hab
      simp only [L]; rw [wt_mix u v hab, wt_mix u v hab, wt_mix u v hab, defect_mix u v hab]; ring
    have Lg : ∀ y ∈ genuine, 0 ≤ L y := fun y hy => sub_nonneg.2 ((genuine_iff.1 hy).1.tan i p0 q0)
    have L0 : ∀ y ∈ genuine, L y = 0 → wt y (i + 2) / defect y = p ∧ wt y (i + 3) / defect y = q := by
      intro y hy h
      obtain ⟨t, d⟩ := genuine_iff.1 hy
      have f := (F_tangent p0 q0 (div_pos (t.wt_pos d (i + 2)) d) (div_pos (t.wt_pos d (i + 3)) d)).2
      rw [← t.F_eq d i] at f
      refine f ?_
      have : L y / defect y = 0 := by rw [h, zero_div]
      simp only [L] at this
      have e : (wt y i + (1 + 1 / q) * wt y (i + 2) / p ^ 2 + (1 + 1 / p) * wt y (i + 3) / q ^ 2
        - (2 / p + 2 / q + 3 / (p * q)) * defect y) / defect y
        = wt y i / defect y + (1 + 1 / q) * (wt y (i + 2) / defect y) / p ^ 2
          + (1 + 1 / p) * (wt y (i + 3) / defect y) / q ^ 2 - (2 / p + 2 / q + 3 / (p * q)) := by
        field_simp
      linarith
    have Lx : L x = 0 := by
      have e1 : wt x i = F p q * defect x := by rw [← hi]; field_simp
      have e2 : wt x (i + 2) = p * defect x := by rw [hp]; field_simp
      have e3 : wt x (i + 3) = q * defect x := by rw [hq]; field_simp
      simp only [L]; rw [e1, e2, e3]; unfold F; field_simp; ring
    by_cases hex : ∃ y ∈ genuine, L y = 0
    · obtain ⟨y, hy, hy0⟩ := hex
      have : x ∈ {u | 0 < L u} ∪ {y} := by
        refine convexHull_min ?_ ?_ hx
        · intro u hu
          rcases (Lg u hu).eq_or_lt with e | e
          · right
            obtain ⟨a, b⟩ := L0 u hu e.symm
            obtain ⟨a', b'⟩ := L0 y hy hy0
            obtain ⟨t, d⟩ := genuine_iff.1 hu
            obtain ⟨t', d'⟩ := genuine_iff.1 hy
            exact eq_of_two t t' d d' i (a.trans a'.symm) (b.trans b'.symm)
          · exact Or.inl e
        · rintro u hu v hv a b ha hb hab
          rcases hu with hu | rfl <;> rcases hv with hv | rfl
          · left
            show 0 < L _
            rw [Lmix u v a b hab]
            rcases ha.eq_or_lt with rfl | ha'
            · have : b = 1 := by linarith
              subst this; rw [zero_mul, zero_add, one_mul]; exact hv
            · have := mul_pos ha' hu; have := mul_nonneg hb (le_of_lt hv); linarith
          · rcases ha.eq_or_lt with rfl | ha'
            · have : b = 1 := by linarith
              subst this; right; simp
            · left; show 0 < L _
              rw [Lmix _ _ a b hab, hy0]; have := mul_pos ha' hu; linarith
          · rcases hb.eq_or_lt with rfl | hb'
            · have : a = 1 := by linarith
              subst this; right; simp
            · left; show 0 < L _
              rw [Lmix _ _ a b hab, hy0]; have := mul_pos hb' hv; linarith
          · right; rw [← add_smul, hab, one_smul]; rfl
      rcases this with h | h
      · exact absurd Lx (ne_of_gt h)
      · rw [h]; exact hy
    · exfalso
      have : x ∈ {u | 0 < L u} := by
        refine convexHull_min (fun u hu => (Lg u hu).lt_of_ne fun e => hex ⟨u, hu, e.symm⟩) ?_ hx
        rintro u hu v hv a b ha hb hab
        show 0 < L _
        rw [Lmix u v a b hab]
        rcases ha.eq_or_lt with rfl | ha'
        · have : b = 1 := by linarith
          subst this; rw [zero_mul, zero_add, one_mul]; exact hv
        · have := mul_pos ha' hu; have := mul_nonneg hb (le_of_lt hv); linarith
      exact absurd Lx (ne_of_gt this)
  · refine interior_sub (convex_convexHull ℝ _) strict_open ?_
    rw [hullTheorem]
    rintro y ⟨a, b, c⟩
    exact ⟨a.le, fun i => (b i).le, fun _ i => ⟨div_pos (b i) a, (c i).le⟩⟩

theorem separation : Separation := by
  intro x h y
  let d : ℚ := 2 - ∑ i, x i
  let w : Fin 5 → ℚ := fun i => 1 - x (i + 4) - x (i + 1) - d
  have hd : defect y = d := by simp [defect, y, d]
  have hw : ∀ i, wt y i = w i := fun i => by unfold wt; rw [hd]; simp [y, w]
  rcases separate h with c | c | ⟨i, a, b, c⟩ | ⟨i, a, b, c⟩
  · exact Or.inl c
  · exact Or.inr (Or.inl c)
  · change 0 < defect y at a
    change 0 ≤ wt y (i + 2) at b
    refine Or.inr (Or.inr (Or.inl ⟨i, d / (d + w (i + 2)), ?_, ?_⟩))
    · rw [hd] at a; rw [hw] at b
      have a' : 0 < d := by exact_mod_cast a
      have b' : 0 ≤ w (i + 2) := by exact_mod_cast b
      positivity
    · push_cast; rw [← hd, ← hw]; exact c
  · change 0 < wt y (i + 2) / defect y at a
    change 0 < wt y (i + 3) / defect y at b
    refine Or.inr (Or.inr (Or.inr ⟨i, w (i + 2) / d, w (i + 3) / d, ?_, ?_, ?_⟩))
    · rw [hd, hw] at a; exact_mod_cast a
    · rw [hd, hw] at b; exact_mod_cast b
    · push_cast; rw [← hd, ← hw, ← hw]; exact not_le.1 c

end Pentagon
