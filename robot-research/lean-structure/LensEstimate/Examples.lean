import LensEstimate.Cases
import Turns.Examples
import TwoAverages.Examples
import ThirtyFiveContacts.Examples

/-!
# Controls

* `equal_bases`: at equal bases `85 Pr[K(A)] = 340 (1 - cos ρ)`, between 4.51 and 4.52, against the level 2.
* `level_five_fails`, `factor_37_fails`: the lens lemma is false for the level 5 with the factor 85, and for the level 2 with the factor 37.
* `beyond`: two frames, turned by 45 degrees about a common ray, with `g = 35/8 > 2`: the left side of (1) is 0.
* `eleven_met`: eleven disjoint bases with whole coordinates that satisfy `Eleven`.  `uncolourable_needed`: for these the conclusion
  `38 ≤ N` is false (`N = 0`), so `GraphUncolourable` cannot be left out; their rays satisfy (5) (`local_there`).
* `radii_trivial`: the conditions `Radii` also hold without any gain (window the whole quarter, radii 0); `radii_not_all`: they can fail.
* `charge_met`: the hypotheses of `charge` can be met (18 bases on 41 rays from `TwoAverages`).
-/

open MeasureTheory
open scoped InnerProductSpace
open TriangleRules Classical

namespace LensEstimate.Examples

open Turns hiding mates
open PatternRule (dir)
open TwoAverages (partners marks numContacts Con)

/-! ### The lens lemma -/

/-- The share of `K(A)`, exactly. -/
theorem KF_share {a : Fin 3 → E} (ha : Orthonormal ℝ a) {r : ℝ} (r0 : 0 < r) (hr : r ^ 2 ≤ 1 / 3) :
    dir.real (KF r a) = 4 * (1 - √(1 - r ^ 2)) := by
  have : ∀ k, dir.real (capR r (dg a k)) = 1 - √(1 - r ^ 2) := fun k => by
    rw [PatternRule.dir_real]; exact StarBases.sh_cone _ (by linarith) (by nlinarith) _ (dg_norm ha k)
  rw [KF_eq, measureReal_iUnion_fintype (fun k l hkl => caps_disjoint ha hr hkl) fun k => measurable_capR _ _]
  simp [this]; ring

lemma cos_bounds : 98670 / 100000 < √(1 - (13 / 80 : ℝ) ^ 2) ∧ √(1 - (13 / 80 : ℝ) ^ 2) < 98673 / 100000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma self_g {a : Fin 3 → E} (ha : Orthonormal ℝ a) : gJ (Matrix.of fun i j => ⟪a i, a j⟫_ℝ) = 0 := by
  rw [← gg_eq]; unfold gg
  have : TurnsHarmonic.quart (Matrix.of fun i j => ⟪a i, a j⟫_ℝ) = 3 := by
    rw [quart_nine]; simp only [Matrix.of_apply, on_inner ha]; norm_num
  rw [this]; norm_num

/-- **Equal bases**: `g = 0`, and the right side is about 4.52. -/
theorem equal_bases {a : Fin 3 → E} (ha : Orthonormal ℝ a) : gJ (Matrix.of fun i j => ⟪a i, a j⟫_ℝ) = 0 ∧
    451 / 100 < 85 * dir.real (KF (13 / 80) a ∩ KF (13 / 80) a) ∧ 85 * dir.real (KF (13 / 80) a ∩ KF (13 / 80) a) < 4523 / 1000 := by
  obtain ⟨h1, h2⟩ := cos_bounds
  rw [Set.inter_self, KF_share ha (by norm_num) (by norm_num)]
  exact ⟨self_g ha, by linarith, by linarith⟩

lemma axes_on : Orthonormal ℝ (EuclideanSpace.basisFun (Fin 3) ℝ : Fin 3 → E) := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal

theorem level_five_fails : ¬LensLemma 85 (13 / 80) 5 := fun H => by
  have h := H _ _ axes_on axes_on
  obtain ⟨h1, -, h3⟩ := equal_bases axes_on
  rw [h1] at h
  norm_num at h h3
  linarith

theorem factor_37_fails : ¬LensLemma 37 (13 / 80) 2 := fun H => by
  have h := H _ _ axes_on axes_on
  obtain ⟨h1, -, h3⟩ := equal_bases axes_on
  rw [h1] at h
  norm_num at h h3
  linarith

/-- **Beyond `g = 2`.** -/
theorem beyond : ∃ a b : Fin 3 → E, Orthonormal ℝ a ∧ Orthonormal ℝ b ∧ gJ (Matrix.of fun i j => ⟪a i, b j⟫_ℝ) = 35 / 8 := by
  obtain ⟨u, v, w, h⟩ := ThirtyFiveContacts.Examples.exists_frame
  have on : ∀ {p q r : E}, Polygon.Frame p q r → Orthonormal ℝ ![p, q, r] := by
    intro p q r h
    refine ⟨fun i => by fin_cases i; exacts [h.na, h.nb, h.nc], fun i j hij => ?_⟩
    have ba := (real_inner_comm p q).trans h.ab
    have ca := (real_inner_comm p r).trans h.ac
    have cb := (real_inner_comm q r).trans h.bc
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h.ab | exact h.ac | exact h.bc | exact ba | exact ca | exact cb
  let s := √(1 / 2 : ℝ)
  have s2 : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have uu := Polygon.inner_self_one h.na
  have vv := Polygon.inner_self_one h.nb
  have ww := Polygon.inner_self_one h.nc
  have vu := (real_inner_comm u v).trans h.ab
  have wu := (real_inner_comm u w).trans h.ac
  have wv := (real_inner_comm v w).trans h.bc
  have nn : ∀ z : E, ⟪z, z⟫_ℝ = 1 → ‖z‖ = 1 := fun z hz => by
    rw [real_inner_self_eq_norm_sq] at hz
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hz]; norm_num)
  have f' : Polygon.Frame (s • u + s • v) (s • v - s • u) w := by
    refine ⟨nn _ ?_, nn _ ?_, h.nc, ?_, ?_, ?_⟩ <;>
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, uu, vv, h.ab, h.ac,
        h.bc, vu] <;> linarith
  refine ⟨![u, v, w], ![s • u + s • v, s • v - s • u, w], on h, on f', ?_⟩
  rw [← gg_eq]; unfold gg
  have s4 : s ^ 4 = 1 / 4 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, s2]; norm_num
  have : TurnsHarmonic.quart (Matrix.of fun i j => ⟪(![u, v, w] : Fin 3 → E) i, (![s • u + s • v, s • v - s • u, w] : Fin 3 → E) j⟫_ℝ) = 2 := by
    rw [quart_nine]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_add_right, inner_sub_right, real_inner_smul_right, uu, vv, ww,
      h.ab, h.ac, h.bc, vu, wu, wv]
    ring_nf
    rw [s4]; norm_num
  rw [this]; norm_num

/-! ### Eleven bases -/

def v33 : Fin 33 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 2, 2], ![2, 1, -2], ![-2, 2, -1], ![1, -2, 2], ![2, -1, -2], ![2, 2, 1],
  ![1, 2, -2], ![-2, -1, -2], ![-2, 2, 1], ![1, -2, -2], ![-2, 1, -2], ![2, 2, -1], ![3, -2, 6], ![6, 3, -2], ![-2, 6, 3], ![3, 6, 2], ![-2, 3, -6],
  ![-6, 2, 3], ![3, -6, -2], ![2, 3, -6], ![6, 2, 3], ![3, 2, -6], ![-6, 3, -2], ![2, 6, 3], ![3, -6, 2], ![2, 3, 6], ![-6, -2, 3], ![3, 2, 6],
  ![-6, 3, 2], ![-2, -6, 3]]

/-- The rays, and the base `k`. -/
noncomputable abbrev r33 : Fin 33 → E := fun i => vec (v33 i)
def base (k : Fin 11) : Finset (Fin 33) := Finset.univ.filter fun i => i.val / 3 = k.val
def T33 : Finset (Finset (Fin 33)) := Finset.univ.image base

lemma dots : ∀ i j : Fin 33, dot (v33 i) (v33 j) = 0 ↔ i ≠ j ∧ i.val / 3 = j.val / 3 := by decide +kernel

lemma adj33 (i j : Fin 33) : (orthGraph r33).Adj i j ↔ i ≠ j ∧ i.val / 3 = j.val / 3 := by
  change (i ≠ j ∧ ⟪vec (v33 i), vec (v33 j)⟫_ℝ = 0) ↔ _
  rw [vec_inner]
  have : ((dot (v33 i) (v33 j) : ℤ) : ℝ) = 0 ↔ i ≠ j ∧ i.val / 3 = j.val / 3 := by rw [Int.cast_eq_zero]; exact dots i j
  rw [this]; tauto

lemma mem_T33 {A : Finset (Fin 33)} : A ∈ T33 ↔ ∃ k, base k = A := by simp [T33]

lemma mem_base {k : Fin 11} {i : Fin 33} : i ∈ base k ↔ i.val / 3 = k.val := by simp [base]

theorem eleven_met : Eleven r33 T33 where
  rays := vec_rays v33 (by decide +kernel) (by decide +kernel)
  bases := by
    intro A hA
    obtain ⟨k, rfl⟩ := mem_T33.1 hA
    refine ⟨fun i hi j hj ne => (adj33 i j).2 ⟨ne, ?_⟩, ?_⟩
    · rw [mem_base.1 hi, mem_base.1 hj]
    · revert k; decide +kernel
  card := by unfold T33; decide +kernel
  disj := by
    intro A hA B hB ne
    obtain ⟨k, rfl⟩ := mem_T33.1 hA
    obtain ⟨l, rfl⟩ := mem_T33.1 hB
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact ne (by rw [Fin.ext ((mem_base.1 h1).symm.trans (mem_base.1 h2))])
  full := by
    intro B _ hB
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by rw [hB.card_eq]; norm_num : 0 < B.card)
    have hk : i.val / 3 < 11 := by omega
    refine mem_T33.2 ⟨⟨i.val / 3, hk⟩, (Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_).symm⟩
    · rw [mem_base]
      by_cases e : j = i
      · rw [e]
      · exact ((adj33 j i).1 (hB.isClique hj hi e)).2
    · rw [hB.card_eq]
      have : ∀ k, (base k).card ≤ 3 := by decide +kernel
      exact this _

/-- No contacts. -/
lemma no_partners {A : Finset (Fin 33)} (hA : A ∈ T33) {v : Fin 33} (hv : v ∈ A) : partners r33 T33 A v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro B hB
  obtain ⟨h1, h2, y, hy, h⟩ := ExceptionalTurn.mem_partners.1 hB
  obtain ⟨k, rfl⟩ := mem_T33.1 hA
  obtain ⟨l, rfl⟩ := mem_T33.1 h1
  have e := ((adj33 v y).1 h).2
  rw [mem_base.1 hv, mem_base.1 hy] at e
  rw [Fin.ext e] at hv
  rw [Fin.ext e] at h2
  exact Finset.disjoint_left.1 h2 hv hv

theorem zero_contacts : numContacts r33 T33 = 0 := by
  have h := TwoAverages.sum_partners eleven_met.rays eleven_met.bases
  rw [Finset.sum_eq_zero fun A hA => Finset.sum_eq_zero fun v hv => by rw [no_partners hA hv]; rfl] at h
  omega

/-- **`GraphUncolourable` cannot be left out.** -/
theorem uncolourable_needed : ∃ (x : Fin 33 → E) (T : Finset (Finset (Fin 33))), Eleven x T ∧ ¬38 ≤ numContacts x T :=
  ⟨_, _, eleven_met, by rw [zero_contacts]; norm_num⟩

/-- The bound (5) holds at all rays of this family. -/
theorem local_there : ∀ A ∈ T33, ∀ v ∈ A, score38 r33 T33 A v ∅ ≤ 27735 + 5130 * (((partners r33 T33 A v).card : ℝ) - 2) := by
  intro A hA v hv
  have := zero_row eleven_met.rays eleven_met.bases hA hv (by rw [no_partners hA hv]; rfl)
  rw [no_partners hA hv]; norm_num at this ⊢; linarith

/-- **The hypotheses of `charge` can be met**: 18 bases without a choice of representatives. -/
theorem charge_met : ∃ (n : ℕ) (x : Fin n → E) (T : Finset (Finset (Fin n))), BowTies.IsRays x ∧ Bases x T ∧ TwoAverages.NoChoice (orthGraph x) T ∧
    ∀ r : ℝ, (1:ℝ) ≤ ∑ A ∈ T, ∑ v ∈ A, dir.real (ExceptionalTurn.Wb x T A v) + 2 / T.card * ∑ A ∈ T, missAt x T A * eA r x T A
      - 1 / T.card * ∑ q ∈ MM x T, dir.real (KA r x q.1 ∩ KA r x q.2) := by
  obtain ⟨h1, h2, h3⟩ := TwoAverages.Examples.noChoice_met
  refine ⟨_, _, _, h1, h2, h3, fun r => ?_⟩
  have c := charge h1 h2 h3 r (M := 1) (l := 2 / (TwoAverages.Examples.Ts TwoAverages.Examples.tri18).card) (by positivity) (by
    by_cases h : ((TwoAverages.Examples.Ts TwoAverages.Examples.tri18).card : ℝ) = 0
    · rw [h]; norm_num
    · rw [div_mul_cancel₀ _ h, mul_one])
  rw [one_mul, show ∀ k : ℝ, 2 / k / 2 = 1 / k from fun k => by ring] at c
  exact c

theorem radii_trivial (ρ : ℝ) : Radii ρ (fun _ => 0) (fun _ => 0) (fun _ => 0) where
  rs _ _ _ := le_rfl
  win _ _ _ θ h0 h1 _ _ _ := ⟨h0.le, by linarith⟩
  auto _ _ _ u u0 hu := absurd hu (not_lt.2 u0)
  good _ _ _ u u0 hu := absurd hu (not_lt.2 u0)

theorem radii_not_all (ρ : ℝ) : ¬Radii ρ (fun _ => 0) (fun _ => 1) (fun _ => 1) := fun R => by
  have := R.auto (9 / 10) (by norm_num) (by norm_num) 0 le_rfl one_pos
  rw [Real.cos_zero] at this; norm_num at this

end LensEstimate.Examples
