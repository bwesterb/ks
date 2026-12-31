import LensEstimate.Reals
import LensEstimate.Final

/-!
# From the rays to the numbers: `LocalNumbers → LocalTable`
-/

open MeasureTheory Set Real
open scoped InnerProductSpace
open Classical TriangleRules

namespace LensEstimate

open Turns (nx nx_norm nx_zero nx_sq cosSq cosTwoSq)
open TurnsHarmonic (Fend Fend_eq)
open TwoAverages (partners marks mates unique_angle Ang mem_Ang BeatA nx_inj)
open ExceptionalTurn (Wb sT tT uT tanNear ang TurnList)
open ThirtySixContacts (gapSum Marks XX near loss Loc an q1 q2 exists_loc inner_atat XX_near near_mem gapF_half beat_eq triangleLoss)
open Mates (at')
open Polygon (Frame)
open PatternRule (dir)
open TwoWinners (gapF Win)

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {A : Finset V} {v : V}

lemma frame_neg {a m n : E} (F : Frame (-a) m n) : Frame a m n :=
  ⟨by rw [← norm_neg]; exact F.na, F.nb, F.nc, by have := F.ab; rwa [inner_neg_left, neg_eq_zero] at this,
    by have := F.ac; rwa [inner_neg_left, neg_eq_zero] at this, F.bc⟩

/-- The base of each mark and its two mates there. -/
structure Ends (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) (Bo : V → Finset V) (m n : V → V) : Prop where
  par : ∀ y ∈ marks x T A v, Bo y ∈ partners x T A v
  mem : ∀ y ∈ marks x T A v, y ∈ Bo y
  adj : ∀ y ∈ marks x T A v, (orthGraph x).Adj v y
  eB : ∀ y ∈ marks x T A v, Bo y = {y, m y, n y}
  my : ∀ y ∈ marks x T A v, m y ≠ y
  ny : ∀ y ∈ marks x T A v, n y ≠ y
  fr : ∀ y ∈ marks x T A v, Frame (nx x y) (nx x (m y)) (nx x (n y))

section
variable (hE : Eleven x T) (hA : A ∈ T) (hv : v ∈ A)
include hE hA hv

omit hA hv in
theorem exists_ends : ∃ Bo m n, Ends x T A v Bo m n := by
  have h : ∀ y, ∃ B m n, y ∈ marks x T A v → B ∈ partners x T A v ∧ y ∈ B ∧ (orthGraph x).Adj v y ∧ B = {y, m, n} ∧ m ≠ y ∧ n ≠ y ∧
      Frame (nx x y) (nx x m) (nx x n) := fun y => by
    by_cases hy : y ∈ marks x T A v
    · obtain ⟨-, e, B, hB, d, hyB⟩ := Finset.mem_filter.1 hy
      obtain ⟨m, n, eB, my, ny, -, fr⟩ := mates hE.rays hE.bases hB hyB
      exact ⟨B, m, n, fun _ => ⟨Finset.mem_filter.2 ⟨hB, d, y, hyB, e⟩, hyB, e, eB, my, ny, fr⟩⟩
    · exact ⟨∅, y, y, fun h => absurd h hy⟩
  choose Bo m n h using h
  exact ⟨Bo, m, n, fun y hy => (h y hy).1, fun y hy => (h y hy).2.1, fun y hy => (h y hy).2.2.1, fun y hy => (h y hy).2.2.2.1,
    fun y hy => (h y hy).2.2.2.2.1, fun y hy => (h y hy).2.2.2.2.2.1, fun y hy => (h y hy).2.2.2.2.2.2⟩

omit hE hA hv in
lemma par_mark {B : Finset V} (hB : B ∈ partners x T A v) {y : V} (hy : y ∈ B) (e : (orthGraph x).Adj v y) : y ∈ marks x T A v := by
  obtain ⟨h1, d, -⟩ := Finset.mem_filter.1 hB
  exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨B, h1, hy⟩, e, B, h1, d, hy⟩

variable {Bo : V → Finset V} {m n : V → V} (N : Ends x T A v Bo m n)
include N

omit hA hv in
lemma Bo_eq {B : Finset V} (hB : B ∈ partners x T A v) {y : V} (hy : y ∈ B) (e : (orthGraph x).Adj v y) : Bo y = B := by
  have hm := par_mark hB hy e
  by_contra ne
  exact Finset.disjoint_left.1 (hE.disj _ (Finset.mem_filter.1 (N.par y hm)).1 _ (Finset.mem_filter.1 hB).1 ne) (N.mem y hm) hy

/-- Sums over the contacts are sums over the marks. -/
theorem sum_marks (f : Finset V → V → ℝ) : ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, f B y = ∑ y ∈ marks x T A v, f (Bo y) y := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun o _ => o.2) (fun y _ => ⟨Bo y, y⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B, y⟩ h
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 h
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h2
    exact par_mark h1 h2 h3
  · intro y hy
    exact Finset.mem_sigma.2 ⟨N.par y hy, Finset.mem_filter.2 ⟨N.mem y hy, N.adj y hy⟩⟩
  · rintro ⟨B, y⟩ h
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 h
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h2
    simp only [Bo_eq hE N h1 h2 h3]
  · intro y _; rfl
  · rintro ⟨B, y⟩ h
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 h
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h2
    simp only [Bo_eq hE N h1 h2 h3]

theorem card_marks : (marks x T A v).card = (partners x T A v).card := by
  have s := sum_marks hE hA hv N fun _ _ => 1
  have one : ∀ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, (1:ℝ) = 1 := fun B hB => by
    obtain ⟨hBT, d, y, hy, e⟩ := Finset.mem_filter.1 hB
    have : (B.filter fun y => (orthGraph x).Adj v y) = {y} := by
      ext z
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => (unique_angle hE.rays hE.bases hA hBT d hv hv h.1 hy h.2 e).2, fun h => h ▸ ⟨hy, e⟩⟩
    rw [this]; simp
  rw [Finset.sum_congr rfl one] at s
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at s
  exact_mod_cast s.symm

omit hA hv in
/-- `W_v` in terms of the marks. -/
lemma mem_Wb {p : E} : p ∈ Wb x T A v ↔ p ∈ WinA x A v ∧ ∃ y ∈ marks x T A v, ⟪p, nx x v⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2 ∧
    ⟪p, nx x (m y)⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2 ∧ ⟪p, nx x (n y)⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2 := by
  constructor
  · rintro ⟨h1, B, hB, y, hy, e, h2, h3⟩
    have hm := par_mark hB hy e
    have eB := N.eB y hm
    rw [Bo_eq hE N hB hy e] at eB
    exact ⟨h1, y, hm, h2, h3 _ (by rw [eB]; simp) (N.my y hm), h3 _ (by rw [eB]; simp) (N.ny y hm)⟩
  · rintro ⟨h1, y, hm, h2, h3, h4⟩
    refine ⟨h1, Bo y, N.par y hm, y, N.mem y hm, N.adj y hm, h2, fun w hw ne => ?_⟩
    rw [N.eB y hm] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact absurd rfl ne
    · exact h3
    · exact h4

/-- Only the mark `y` beats `v`, and it does not win its base. -/
def Lo (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) (m n : V → V) (y : V) : Set E :=
  {p | p ∈ WinA x A v ∧ ⟪p, nx x v⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2 ∧
    ¬(⟪p, nx x (m y)⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2 ∧ ⟪p, nx x (n y)⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2) ∧
    ∀ z ∈ marks x T A v, z ≠ y → ⟪p, nx x z⟫_ℝ ^ 2 ≤ ⟪p, nx x v⟫_ℝ ^ 2}

omit hE hA hv N in
lemma measurable_Lo (y : V) : MeasurableSet (Lo x T A v m n y) := by
  have e : Lo x T A v m n y = WinA x A v ∩ {p | ⟪p, nx x v⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2} ∩
      ({p | ⟪p, nx x (m y)⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2} ∩ {p | ⟪p, nx x (n y)⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2})ᶜ ∩
      ⋂ z ∈ (marks x T A v).erase y, {p | ⟪p, nx x z⟫_ℝ ^ 2 ≤ ⟪p, nx x v⟫_ℝ ^ 2} := by
    ext p
    simp only [Lo, mem_inter_iff, mem_compl_iff, mem_iInter, Finset.mem_erase, mem_setOf_eq, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact ⟨fun h z hz => h z hz.2 hz.1, fun h z hz ne => h z ⟨ne, hz⟩⟩
  rw [e]
  exact ((((measurable_WinA A v).inter (measurableSet_lt (by fun_prop) (by fun_prop))).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop))).compl).inter
    (Finset.measurableSet_biInter _ fun z _ => measurableSet_le (by fun_prop) (by fun_prop)))

variable {b c : V} {τ : V → ℝ} {σ : V → Prop} (L : Loc x T A v b c τ σ)
include L

omit hA hv in
/-- **The first experiment**, with any losses. -/
theorem win_le (l : V → ℝ) (hl : ∀ y ∈ marks x T A v, l y ≤ dir.real (Lo x T A v m n y)) :
    dir.real (Wb x T A v) + ∑ y ∈ marks x T A v, l y ≤
      (gapSum gapF 0 (q1 x T A v τ σ) (π / 2) - 1 / 3) + (gapSum gapF 0 (q2 x T A v τ σ) (π / 2) - 1 / 3) := by
  have hb : b ∈ A := by rw [L.eA]; simp
  have hc : c ∈ A := by rw [L.eA]; simp
  have M1 : Marks (q1 x T A v τ σ) := L.marks_list (Finset.filter_subset _ _)
  have M2 : Marks (q2 x T A v τ σ) := L.marks_list (Finset.filter_subset _ _)
  rw [← beat_eq L.fr M1 M2]
  have dis : ((marks x T A v : Finset V) : Set V).PairwiseDisjoint (Lo x T A v m n) := by
    intro y hy z hz ne
    refine disjoint_left.2 fun p h k => ?_
    exact absurd k.2.1 (not_lt.2 (h.2.2.2 z hz (Ne.symm ne)))
  have dis2 : Disjoint (Wb x T A v) (⋃ y ∈ marks x T A v, Lo x T A v m n y) := by
    refine disjoint_left.2 fun p h k => ?_
    obtain ⟨y, hy, k⟩ := mem_iUnion₂.1 k
    obtain ⟨-, z, hz, h2, h3⟩ := (mem_Wb hE N).1 h
    by_cases e : z = y
    · subst e; exact k.2.2.1 h3
    · exact absurd h2 (not_lt.2 (k.2.2.2 z hz e))
  refine (add_le_add le_rfl (Finset.sum_le_sum hl)).trans ?_
  rw [← measureReal_biUnion_finset dis fun y _ => measurable_Lo y,
    ← measureReal_union dis2 (Finset.measurableSet_biUnion _ fun y _ => measurable_Lo y) (measure_ne_top _ _) (measure_ne_top _ _)]
  refine measureReal_mono ?_
  have go : ∀ p, p ∈ WinA x A v → ∀ y ∈ marks x T A v, ⟪p, nx x v⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2 →
      p ∈ BeatA (nx x v) (nx x b) (nx x c) (Ang (q1 x T A v τ σ).toFinset (q2 x T A v τ σ).toFinset) := fun p h y hy h2 =>
    ⟨h b hb L.bv, h c hc L.cv, an τ σ y, (Loc.mem_ang _).2 ⟨y, hy, rfl⟩, by rwa [← L.sq_eq hy]⟩
  rintro p (h | h)
  · obtain ⟨h1, y, hy, h2, -⟩ := (mem_Wb hE N).1 h
    exact go p h1 y hy h2
  · obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 h
    exact go p h.1 y hy h.2.1

omit hA hv in
/-- **The missed cap** in the two quarters. -/
theorem missed (ρ : ℝ) : dir.real (Ev ρ x T A v) ≤ missQ ρ (q1 x T A v τ σ) + missQ ρ (q2 x T A v τ σ) := by
  have hπ := pi_pos
  have hb : b ∈ A := by rw [L.eA]; simp
  have hc : c ∈ A := by rw [L.eA]; simp
  -- the frames at the marks
  have fr' : ∀ y ∈ marks x T A v, Frame (at' (nx x b) (nx x c) (an τ σ y)) (nx x (m y)) (nx x (n y)) := fun y hy => by
    have f := N.fr y hy
    rcases L.pt y hy with h | h <;> rw [h] at f
    · exact f
    · exact frame_neg f
  have key : ∀ p ∈ Ev ρ x T A v, ∀ y ∈ marks x T A v, ¬(⟪p, nx x v⟫_ℝ ^ 2 < ⟪p, at' (nx x b) (nx x c) (an τ σ y)⟫_ℝ ^ 2 ∧
      ⟪p, nx x (m y)⟫_ℝ ^ 2 < ⟪p, at' (nx x b) (nx x c) (an τ σ y)⟫_ℝ ^ 2 ∧
      ⟪p, nx x (n y)⟫_ℝ ^ 2 < ⟪p, at' (nx x b) (nx x c) (an τ σ y)⟫_ℝ ^ 2) := by
    rintro p ⟨⟨-, h1⟩, h2⟩ y hy h
    rw [← L.sq_eq hy] at h
    exact h2 ((mem_Wb hE N).2 ⟨h1, y, hy, h⟩)
  have ch : ∀ (S : V → Prop) (u : V → ℝ), ∃ g : ℝ → V, ∀ t, (∃ y ∈ marks x T A v, S y ∧ u y = t) → g t ∈ marks x T A v ∧ S (g t) ∧ u (g t) = t := by
    intro S u
    have : ∀ t, ∃ y, (∃ y ∈ marks x T A v, S y ∧ u y = t) → y ∈ marks x T A v ∧ S y ∧ u y = t := fun t => by
      by_cases h : ∃ y ∈ marks x T A v, S y ∧ u y = t
      · obtain ⟨y, h⟩ := h; exact ⟨y, fun _ => h⟩
      · exact ⟨v, fun k => absurd k h⟩
    choose g hg using this; exact ⟨g, hg⟩
  obtain ⟨g1, h1⟩ := ch (fun y => ¬σ y) τ
  obtain ⟨g2, h2⟩ := ch (fun y => σ y) τ
  have m1 : ∀ t ∈ q1 x T A v τ σ, ∃ y ∈ marks x T A v, ¬σ y ∧ τ y = t := fun t ht => by
    unfold q1 at ht
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 ((Finset.mem_sort _).1 ht)
    exact ⟨y, (Finset.mem_filter.1 hy).1, (Finset.mem_filter.1 hy).2, e⟩
  have m2 : ∀ t ∈ q2 x T A v τ σ, ∃ y ∈ marks x T A v, σ y ∧ τ y = t := fun t ht => by
    unfold q2 at ht
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 ((Finset.mem_sort _).1 ht)
    exact ⟨y, (Finset.mem_filter.1 hy).1, (Finset.mem_filter.1 hy).2, e⟩
  have bb := L.fr
  have F2 : Frame (nx x v) (nx x c) (-nx x b) := ⟨bb.na, bb.nc, by rw [norm_neg]; exact bb.nb, bb.ac, by rw [inner_neg_right, bb.ab, neg_zero],
    by rw [inner_neg_right, real_inner_comm, bb.bc, neg_zero]⟩
  have at2 : ∀ t, at' (nx x c) (-nx x b) t = at' (nx x b) (nx x c) (π / 2 + t) := fun t => by
    unfold at'; rw [add_comm (π / 2) t, cos_add_pi_div_two, sin_add_pi_div_two, smul_neg, neg_smul, add_comm]
  have r1 := (L.marks_list (Finset.filter_subset (fun y => ¬σ y) (marks x T A v)))
  have r2 := (L.marks_list (Finset.filter_subset (fun y => σ y) (marks x T A v)))
  have e1 : ∀ t ∈ q1 x T A v τ σ, an τ σ (g1 t) = t := fun t ht => by
    obtain ⟨-, s, e⟩ := h1 t (m1 t ht); unfold an; rw [ite_eq_right s, e]
  have e2 : ∀ t ∈ q2 x T A v τ σ, an τ σ (g2 t) = π / 2 + t := fun t ht => by
    obtain ⟨-, s, e⟩ := h2 t (m2 t ht); unfold an; rw [ite_eq_left s, e]
  have Q1 := quarter_cap (radii_exact ρ) L.fr (n₁ := fun t => nx x (m (g1 t))) (n₂ := fun t => nx x (n (g1 t))) (xs := q1 x T A v τ σ) r1.2
    fun t ht => by
      have := fr' _ (h1 t (m1 t ht)).1
      rwa [e1 t ht] at this
  have Q2 := quarter_cap (radii_exact ρ) F2 (n₁ := fun t => nx x (m (g2 t))) (n₂ := fun t => nx x (n (g2 t))) (xs := q2 x T A v τ σ) r2.2
    fun t ht => by
      have := fr' _ (h2 t (m2 t ht)).1
      rwa [e2 t ht, ← at2] at this
  have real : ∀ {S : Set E} {xs : List ℝ}, dir S ≤ ENNReal.ofReal (1 / (2 * π)) * ∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (six (H0 ρ) r0 s0 xs t) →
      dir.real S ≤ missQ ρ xs := by
    intro S xs h
    rw [← ofReal_integral_eq_lintegral_ofReal (six_integrable ρ xs) (Filter.Eventually.of_forall fun t => (six_bounds ρ xs t).1),
      ← ENNReal.ofReal_mul (by positivity)] at h
    exact ENNReal.toReal_le_of_le_ofReal (missQ_nonneg ρ xs) h
  have Z : dir.real {p : E | ⟪p, nx x b⟫_ℝ = 0} = 0 ∧ dir.real {p : E | ⟪p, nx x c⟫_ℝ = 0} = 0 := by
    constructor
    · rw [measureReal_def, ThirtyFiveContacts.plane_null (by intro h; have := bb.nb; rw [h, norm_zero] at this; exact zero_ne_one this)]; rfl
    · rw [measureReal_def, ThirtyFiveContacts.plane_null (by intro h; have := bb.nc; rw [h, norm_zero] at this; exact zero_ne_one this)]; rfl
  have sub : Ev ρ x T A v ⊆ (EvQ ρ (nx x v) (nx x b) (nx x c) (fun t => nx x (m (g1 t))) (fun t => nx x (n (g1 t))) (q1 x T A v τ σ) ∪
      EvQ ρ (nx x v) (nx x c) (-nx x b) (fun t => nx x (m (g2 t))) (fun t => nx x (n (g2 t))) (q2 x T A v τ σ)) ∪
      ({p | ⟪p, nx x b⟫_ℝ = 0} ∪ {p | ⟪p, nx x c⟫_ℝ = 0}) := by
    intro p hp
    have k := key p hp
    obtain ⟨⟨hK, hW⟩, -⟩ := hp
    have w1 := hW b hb L.bv; have w2 := hW c hc L.cv
    have hK' : 3 * (1 - ρ ^ 2) * ‖p‖ ^ 2 < (|⟪p, nx x v⟫_ℝ| + |⟪p, nx x b⟫_ℝ| + |⟪p, nx x c⟫_ℝ|) ^ 2 := by
      have : ∑ w ∈ A, |⟪p, nx x w⟫_ℝ| = |⟪p, nx x v⟫_ℝ| + |⟪p, nx x b⟫_ℝ| + |⟪p, nx x c⟫_ℝ| := by
        rw [L.eA, Finset.sum_insert (by simp [L.bv.symm, L.cv.symm]), Finset.sum_pair L.bc, add_assoc]
      rw [← this]; exact hK
    rcases lt_trichotomy (⟪p, nx x b⟫_ℝ * ⟪p, nx x c⟫_ℝ) 0 with h | h | h
    · refine Or.inl (Or.inr ⟨by rw [inner_neg_right]; linarith, w2, by rw [inner_neg_right, neg_sq]; exact w1, ?_, fun t ht => ?_⟩)
      · rw [inner_neg_right, abs_neg]; convert hK' using 2; ring
      · have := k _ (h2 t (m2 t ht)).1
        rwa [e2 t ht, ← at2] at this
    · exact Or.inr (mul_eq_zero.1 h)
    · refine Or.inl (Or.inl ⟨h, w1, w2, hK', fun t ht => ?_⟩)
      have := k _ (h1 t (m1 t ht)).1
      rwa [e1 t ht] at this
  have u1 := (measureReal_mono (μ := dir) sub).trans (measureReal_union_le _ _)
  have u2 := measureReal_union_le (μ := dir) (EvQ ρ (nx x v) (nx x b) (nx x c) (fun t => nx x (m (g1 t))) (fun t => nx x (n (g1 t))) (q1 x T A v τ σ))
    (EvQ ρ (nx x v) (nx x c) (-nx x b) (fun t => nx x (m (g2 t))) (fun t => nx x (n (g2 t))) (q2 x T A v τ σ))
  have u3 := measureReal_union_le (μ := dir) {p : E | ⟪p, nx x b⟫_ℝ = 0} {p | ⟪p, nx x c⟫_ℝ = 0}
  linarith [real Q1, real Q2, Z.1, Z.2]

/-- The opposite value at a mark. -/
noncomputable def opp (x : V → E) (v : V) (Bo : V → Finset V) (y : V) : ℝ := Fend x (Bo y) y v

omit hA hv L in
lemma opp_eq {y : V} (hy : y ∈ marks x T A v) : opp x v Bo y = cosTwoSq x v (m y) := by
  have hB := (Finset.mem_filter.1 (N.par y hy)).1
  exact Fend_eq hE.rays.ne_zero (hE.bases _ hB) (N.mem y hy) (by rw [N.eB y hy]; simp) (N.my y hy) (by
    rw [real_inner_comm]; exact (N.adj y hy).2)

omit hA hv L in
lemma opp_unit {y : V} (hy : y ∈ marks x T A v) : 0 ≤ opp x v Bo y ∧ opp x v Bo y ≤ 1 := by
  have hB := (Finset.mem_filter.1 (N.par y hy)).1
  exact ThirtySixContacts.Fend_unit hE.rays hE.rays.ne_zero (hE.bases _ hB) (N.mem y hy) (by rw [real_inner_comm]; exact (N.adj y hy).2)

/-- **The score in the two quarters**, with any losses and any turns. -/
theorem score_quarters (l : V → ℝ) (hl : ∀ y ∈ marks x T A v, l y ≤ dir.real (Lo x T A v m n y)) (P : Finset (Turns.Turn V)) :
    score38 x T A v P ≤ 10 ^ 6 * ((gapSum gapF 0 (q1 x T A v τ σ) (π / 2) - 1 / 3) + (gapSum gapF 0 (q2 x T A v τ σ) (π / 2) - 1 / 3)
        - ∑ y ∈ marks x T A v, l y)
      + 85 * 498 * max 0 (6 - ((partners x T A v).card : ℝ)) * (missQ (13 / 80) (q1 x T A v τ σ) + missQ (13 / 80) (q2 x T A v τ σ))
      + 1510 * max 0 (2 - ((partners x T A v).card : ℝ)) + ∑ y ∈ marks x T A v, mu38 (XX (τ y)) (opp x v Bo y)
      - 498 * ∑ p ∈ P, rewL (sT x p) (tT x p) (uT x p) := by
  have h1 := win_le hE N L l hl
  have h2 := mul_le_mul_of_nonneg_left (missed hE N L (13 / 80)) (show 0 ≤ 85 * 498 * max 0 (6 - ((partners x T A v).card : ℝ)) by
    have := le_max_left 0 (6 - ((partners x T A v).card : ℝ)); positivity)
  have h3 := sum_marks hE hA hv N fun B y => mu38 (Fend x A v y) (Fend x B y v)
  have h4 : ∑ y ∈ marks x T A v, mu38 (Fend x A v y) (Fend x (Bo y) y v) = ∑ y ∈ marks x T A v, mu38 (XX (τ y)) (opp x v Bo y) :=
    Finset.sum_congr rfl fun y hy => by rw [L.Fend_mark hE.rays (hE.bases A hA) hy]; rfl
  unfold score38 cost
  rw [h3, h4]
  linarith

end

/-- The two quarters as values `valQ`, for an opposite value given at the marks. -/
theorem to_valQ (hE : Eleven x T) {b c : V} {τ : V → ℝ} {σ : V → Prop} (L : Loc x T A v b c τ σ) (o : V → ℝ) (ho : ∀ y ∈ marks x T A v, 0 ≤ o y ∧ o y ≤ 1)
    (k : ℝ) : ∃ Y Z : ℝ → ℝ, (∀ t, 0 ≤ Y t ∧ Y t ≤ 1) ∧ (∀ t, 0 ≤ Z t ∧ Z t ≤ 1) ∧
      valQ k (q1 x T A v τ σ) Y + valQ k (q2 x T A v τ σ) Z =
        10 ^ 6 * ((gapSum gapF 0 (q1 x T A v τ σ) (π / 2) - 1 / 3) + (gapSum gapF 0 (q2 x T A v τ σ) (π / 2) - 1 / 3))
        + 85 * 498 * max 0 (6 - k) * (missQ (13 / 80) (q1 x T A v τ σ) + missQ (13 / 80) (q2 x T A v τ σ))
        + ∑ y ∈ marks x T A v, mu38 (XX (τ y)) (o y) := by
  have ne : Nonempty V := ⟨v⟩
  let S1 := (marks x T A v).filter fun y => ¬σ y
  let S2 := (marks x T A v).filter fun y => σ y
  let cl : ℝ → ℝ := fun r => max 0 (min 1 r)
  have c1 : ∀ r, 0 ≤ cl r ∧ cl r ≤ 1 := fun r => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have c2 : ∀ r, 0 ≤ r ∧ r ≤ 1 → cl r = r := fun r h => by simp only [cl]; rw [min_eq_right h.2, max_eq_right h.1]
  refine ⟨fun t => cl (o (Function.invFunOn τ S1 t)), fun t => cl (o (Function.invFunOn τ S2 t)), fun t => c1 _, fun t => c1 _, ?_⟩
  have i1 : Set.InjOn τ S1 := L.inj1 hE.rays
  have i2 : Set.InjOn τ S2 := L.inj2 hE.rays
  have s1 := Loc.list_sum (τ := τ) i1 fun t => mu38 (XX t) (cl (o (Function.invFunOn τ S1 t)))
  have s2 := Loc.list_sum (τ := τ) i2 fun t => mu38 (XX t) (cl (o (Function.invFunOn τ S2 t)))
  have t1 : ∑ y ∈ S1, mu38 (XX (τ y)) (cl (o (Function.invFunOn τ S1 (τ y)))) = ∑ y ∈ S1, mu38 (XX (τ y)) (o y) :=
    Finset.sum_congr rfl fun y hy => by rw [i1.leftInvOn_invFunOn hy, c2 _ (ho y (Finset.mem_filter.1 hy).1)]
  have t2 : ∑ y ∈ S2, mu38 (XX (τ y)) (cl (o (Function.invFunOn τ S2 (τ y)))) = ∑ y ∈ S2, mu38 (XX (τ y)) (o y) :=
    Finset.sum_congr rfl fun y hy => by rw [i2.leftInvOn_invFunOn hy, c2 _ (ho y (Finset.mem_filter.1 hy).1)]
  have t3 : ∑ y ∈ S2, mu38 (XX (τ y)) (o y) + ∑ y ∈ S1, mu38 (XX (τ y)) (o y) = ∑ y ∈ marks x T A v, mu38 (XX (τ y)) (o y) :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  unfold valQ
  change _ + ((q1 x T A v τ σ).map _).sum + (_ + ((q2 x T A v τ σ).map _).sum) = _
  rw [show ((q1 x T A v τ σ).map fun t => mu38 (XX t) (cl (o (Function.invFunOn τ S1 t)))).sum = _ from s1,
    show ((q2 x T A v τ σ).map fun t => mu38 (XX t) (cl (o (Function.invFunOn τ S2 t)))).sum = _ from s2, t1, t2, ← t3]
  ring

end LensEstimate
