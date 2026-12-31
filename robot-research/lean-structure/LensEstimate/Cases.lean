import LensEstimate.Local

/-!
# The cases of the table: `LocalNumbers → LocalTable`
-/

open MeasureTheory Set Real
open scoped InnerProductSpace
open Classical TriangleRules

namespace LensEstimate

open Turns (nx nx_norm nx_zero nx_sq cosSq cosTwoSq)
open TwoAverages (partners marks unique_angle)
open ExceptionalTurn (Wb sT tT uT tanNear ang TurnList)
open ThirtySixContacts (gapSum Marks XX near loss Loc an q1 q2 exists_loc inner_atat XX_near near_mem triangleLoss)
open Mates (at')
open Polygon (Frame)
open PatternRule (dir)
open TwoWinners (gapF Win)

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {A : Finset V} {v : V}

/-- `(cU + sW)² ≤ q` when `U`, `W` have opposite signs. -/
lemma mix {c s U W q : ℝ} (n : s ^ 2 + c ^ 2 = 1) (hU : U ^ 2 < q) (hW : W ^ 2 < q) (h : c * s * (U * W) ≤ 0) : (c * U + s * W) ^ 2 ≤ q := by
  have h1 := mul_nonneg (sq_nonneg c) (sub_nonneg.2 hU.le)
  have h2 := mul_nonneg (sq_nonneg s) (sub_nonneg.2 hW.le)
  have h3 : (s ^ 2 + c ^ 2) * q = q := by rw [n, one_mul]
  nlinarith

section
variable {b c : V} {τ : V → ℝ} {σ : V → Prop} (L : Loc x T A v b c τ σ)
include L

/-- A mark that beats a winner of `A` lies in the quarter of the pole: no mark of the other quarter beats it. -/
lemma other_quarter {p : E} (hp : p ∈ WinA x A v) {y z : V} (hy : y ∈ marks x T A v) (hz : z ∈ marks x T A v) (h : ¬(σ z ↔ σ y))
    (hb : ⟪p, nx x v⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2) : ⟪p, nx x z⟫_ℝ ^ 2 ≤ ⟪p, nx x v⟫_ℝ ^ 2 := by
  have w1 := hp b (by rw [L.eA]; simp) L.bv; have w2 := hp c (by rw [L.eA]; simp) L.cv
  obtain ⟨y0, y1⟩ := L.ran y hy; obtain ⟨z0, z1⟩ := L.ran z hz
  rw [L.sq_eq hy] at hb
  rw [L.sq_eq hz]
  have pos : ∀ t, 0 < t → t < π / 2 → 0 < cos t * sin t := fun t h0 h1 =>
    mul_pos (cos_pos_of_mem_Ioo ⟨by linarith, h1⟩) (sin_pos_of_pos_of_lt_pi h0 (by linarith))
  have e1 : ∀ t, ⟪p, at' (nx x b) (nx x c) (π / 2 + t)⟫_ℝ = -sin t * ⟪p, nx x b⟫_ℝ + cos t * ⟪p, nx x c⟫_ℝ := fun t => by
    rw [inner_at', add_comm (π / 2), cos_add_pi_div_two, sin_add_pi_div_two]
  have A1 : ∀ t, 0 < t → t < π / 2 → ⟪p, nx x b⟫_ℝ * ⟪p, nx x c⟫_ℝ ≤ 0 → ⟪p, at' (nx x b) (nx x c) t⟫_ℝ ^ 2 ≤ ⟪p, nx x v⟫_ℝ ^ 2 :=
    fun t h0 h1 h => by
      rw [inner_at']; exact mix (sin_sq_add_cos_sq t) w1 w2 (mul_nonpos_of_nonneg_of_nonpos (pos t h0 h1).le h)
  have A2 : ∀ t, 0 < t → t < π / 2 → 0 ≤ ⟪p, nx x b⟫_ℝ * ⟪p, nx x c⟫_ℝ → ⟪p, at' (nx x b) (nx x c) (π / 2 + t)⟫_ℝ ^ 2 ≤ ⟪p, nx x v⟫_ℝ ^ 2 :=
    fun t h0 h1 h => by
      rw [e1]
      refine mix (by rw [neg_sq, add_comm]; exact sin_sq_add_cos_sq t) w1 w2 ?_
      have := mul_nonneg (pos t h0 h1).le h
      linarith
  unfold an at hb ⊢
  by_cases k : σ y
  · have k' : ¬σ z := fun q => h (iff_of_true q k)
    rw [ite_eq_left k] at hb; rw [ite_eq_right k']
    rcases le_total (⟪p, nx x b⟫_ℝ * ⟪p, nx x c⟫_ℝ) 0 with q | q
    · exact A1 _ z0 z1 q
    · exact absurd hb (not_lt.2 (A2 _ y0 y1 q))
  · have k' : σ z := by by_contra q; exact h (iff_of_false q k)
    rw [ite_eq_right k] at hb; rw [ite_eq_left k']
    rcases le_total (⟪p, nx x b⟫_ℝ * ⟪p, nx x c⟫_ℝ) 0 with q | q
    · exact absurd hb (not_lt.2 (A1 _ y0 y1 q))
    · exact A2 _ z0 z1 q

lemma win_iff {p : E} : p ∈ WinA x A v ↔ ⟪p, nx x b⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2 ∧ ⟪p, nx x c⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2 := by
  constructor
  · intro h; exact ⟨h b (by rw [L.eA]; simp) L.bv, h c (by rw [L.eA]; simp) L.cv⟩
  · rintro ⟨h1, h2⟩ w hw ne
    rw [L.eA] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact absurd rfl ne
    · exact h1
    · exact h2

/-- The quarter of a mark as the first quarter of a frame. -/
lemma quarter_frame (s : Prop) : ∃ b' c' : E, Frame (nx x v) b' c' ∧ (∀ p : E, (⟪p, b'⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2 ∧ ⟪p, c'⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2) →
    p ∈ WinA x A v) ∧ ∀ y, (σ y ↔ s) → at' b' c' (τ y) = at' (nx x b) (nx x c) (an τ σ y) := by
  have bb := L.fr
  by_cases h : s
  · refine ⟨nx x c, -nx x b, ⟨bb.na, bb.nc, by rw [norm_neg]; exact bb.nb, bb.ac, by rw [inner_neg_right, bb.ab, neg_zero],
      by rw [inner_neg_right, real_inner_comm, bb.bc, neg_zero]⟩, fun p k => ?_, fun y hy => ?_⟩
    · rw [inner_neg_right, neg_sq] at k; exact (win_iff L).2 ⟨k.2, k.1⟩
    · unfold an; rw [ite_eq_left (hy.2 h)]
      unfold at'; rw [add_comm (π / 2), cos_add_pi_div_two, sin_add_pi_div_two, smul_neg, neg_smul, add_comm]
  · exact ⟨nx x b, nx x c, bb, fun p k => (win_iff L).2 k, fun y hy => by unfold an; rw [ite_eq_right fun k => h (hy.1 k)]⟩

variable (hE : Eleven x T) (hA : A ∈ T) (hv : v ∈ A) {Bo : V → Finset V} {m n : V → V} (N : Ends x T A v Bo m n)

/-- The opposite angle at a mark. -/
noncomputable def bet (x : V → E) (v : V) (m : V → V) (y : V) : ℝ := near (ang x v (m y))

omit L in
include hE in
lemma bet_XX (y : V) : XX (bet x v m y) = cosTwoSq x v (m y) := by
  have hx := hE.rays
  have cs1 : cosSq x v (m y) ≤ 1 := by
    rw [← nx_sq, sq_le_one_iff_abs_le_one]
    have := abs_real_inner_le_norm (nx x v) (nx x (m y))
    rwa [nx_norm hx.ne_zero, nx_norm hx.ne_zero, one_mul] at this
  unfold bet
  rw [XX_near]
  unfold XX Turns.cosTwoSq ExceptionalTurn.ang
  rw [cos_two_mul, cos_arccos (by linarith [sqrt_nonneg (cosSq x v (m y))]) (sqrt_le_one.2 cs1), sq_sqrt (Turns.cosSq_nonneg v (m y))]; ring

omit L in
lemma bet_le (y : V) : 0 ≤ bet x v m y ∧ bet x v m y ≤ π / 4 := by
  have a1 : ang x v (m y) ≤ π / 2 := arccos_le_pi_div_two.2 (sqrt_nonneg _)
  have a0 : 0 ≤ ang x v (m y) := arccos_nonneg _
  unfold bet near
  exact ⟨le_min a0 (by linarith), by rcases min_cases (ang x v (m y)) (π / 2 - ang x v (m y)) with h | h <;> linarith⟩

omit L in
include hE hA hv N in
/-- **The turn between two marks.** -/
theorem the_turn {y z : V} (hy : y ∈ marks x T A v) (hz : z ∈ marks x T A v) (ne : y ≠ z) :
    Turns.IsTurn x T ⟨y, v, z, Bo y, Bo z, m y, m z⟩ := by
  have py := N.par y hy; have pz := N.par z hz
  obtain ⟨By, dy, -⟩ := Finset.mem_filter.1 py
  obtain ⟨Bz, dz, -⟩ := Finset.mem_filter.1 pz
  refine ⟨(N.adj y hy).2, (N.adj z hz).2, ne, fun o => ?_, By, Bz, N.mem y hy, N.mem z hz, Finset.disjoint_left.1 dy hv, Finset.disjoint_left.1 dz hv,
    by rw [N.eB y hy]; simp, by rw [N.eB z hz]; simp, N.my y hy, N.my z hz⟩
  have cl : (orthGraph x).IsNClique 3 {v, y, z} := by
    rw [SimpleGraph.is3Clique_triple_iff]; exact ⟨N.adj y hy, N.adj z hz, ne, o⟩
  have mem := hE.full {v, y, z} (by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_biUnion.2 ⟨A, hA, hv⟩
    · exact Finset.mem_biUnion.2 ⟨_, By, N.mem _ hy⟩
    · exact Finset.mem_biUnion.2 ⟨_, Bz, N.mem _ hz⟩) cl
  have e : A = {v, y, z} := by
    by_contra q; exact Finset.disjoint_left.1 (hE.disj _ hA _ mem q) hv (by simp)
  exact Finset.disjoint_left.1 dy (by rw [e]; simp) (N.mem y hy)

include hE hA hv N in
/-- The three numbers of the turn, for marks in different quarters. -/
theorem turn_numbers {y z : V} (hy : y ∈ marks x T A v) (hz : z ∈ marks x T A v) (h : ¬(σ y ↔ σ z)) :
    let p : Turns.Turn V := ⟨y, v, z, Bo y, Bo z, m y, m z⟩
    sT x p = |sin (τ y - τ z)| ∧ tT x p = tan (bet x v m z) ∧ uT x p = tan (bet x v m y) ∧ 0 < |sin (τ y - τ z)| ∧ 0 < bet x v m y ∧ 0 < bet x v m z := by
  intro p
  have ne : y ≠ z := by rintro rfl; exact h Iff.rfl
  obtain ⟨sp, tp, -, up, -⟩ := ExceptionalTurn.turn_pos hE.rays hE.bases (the_turn hE hA hv N hy hz ne)
  have es : sT x p = |sin (τ y - τ z)| := by
    unfold ExceptionalTurn.sT
    rw [← nx_sq, L.sq_eq hz, sqrt_sq_eq_abs]
    have : |⟪nx x y, at' (nx x b) (nx x c) (an τ σ z)⟫_ℝ| = |cos (an τ σ y - an τ σ z)| := by
      rcases L.pt _ hy with h | h <;> rw [h]
      · rw [inner_atat L.fr]
      · rw [inner_neg_left, abs_neg, inner_atat L.fr]
    change |⟪nx x y, at' (nx x b) (nx x c) (an τ σ z)⟫_ℝ| = _
    rw [this]
    unfold an
    by_cases k : σ y <;> by_cases k' : σ z
    · exact absurd (iff_of_true k k') h
    · rw [ite_eq_left k, ite_eq_right k', show π / 2 + τ y - τ z = τ y - τ z + π / 2 by ring, cos_add_pi_div_two, abs_neg]
    · rw [ite_eq_right k, ite_eq_left k', show τ y - (π / 2 + τ z) = τ y - τ z - π / 2 by ring, cos_sub_pi_div_two]
    · exact absurd (iff_of_false k k') h
  have tt : tT x p = tan (bet x v m z) := rfl
  have tu : uT x p = tan (bet x v m y) := rfl
  refine ⟨es, tt, tu, es ▸ sp, ?_, ?_⟩
  · refine (bet_le y).1.lt_of_ne fun e => ?_
    have up' : 0 < uT x p := up
    rw [tu, ← e, tan_zero] at up'; exact lt_irrefl _ up'
  · refine (bet_le z).1.lt_of_ne fun e => ?_
    have tp' : 0 < tT x p := tp
    rw [tt, ← e, tan_zero] at tp'; exact lt_irrefl _ tp'

include hE hA hv N in
/-- **A lone mark in its quarter**: the loss of 044. -/
theorem lone_loss {y : V} (hy : y ∈ marks x T A v) (h : ∀ z ∈ marks x T A v, z ≠ y → ¬(σ z ↔ σ y)) (b0 : 0 < bet x v m y) :
    loss (near (τ y)) (bet x v m y) ≤ dir.real (Lo x T A v m n y) := by
  have hb : b ∈ A := by rw [L.eA]; simp
  have o := (N.adj y hy).2
  have r := near_mem (L.ran y hy).1 (L.ran y hy).2
  refine (triangleLoss (nx x v) (nx x b) (nx x c) (nx x y) (nx x (m y)) (nx x (n y)) L.fr (N.fr y hy) (nx_zero o) (near (τ y)) (bet x v m y)
    r.1 r.2 b0 (bet_le y).2 ?_ ?_).trans (measureReal_mono ?_)
  · show XX (near (τ y)) = _
    rw [XX_near, ← L.Fend_mark hE.rays (hE.bases A hA) hy, nx_sq, TurnsHarmonic.Fend_eq hE.rays.ne_zero (hE.bases A hA) hv hb L.bv o]
    rfl
  · show XX (bet x v m y) = _
    rw [bet_XX hE, nx_sq]; rfl
  · rintro p ⟨h1, h2, h3⟩
    have hw : p ∈ WinA x A v := (win_iff L).2 h1
    exact ⟨hw, h2, h3, fun z hz ne => other_quarter L hw hy hz (h z hz ne) h2⟩

include hE N in
/-- **Two marks in one quarter**: the loss of 057x, section 3, at both. -/
theorem pair_loss {y y' : V} (hy : y ∈ marks x T A v) (hy' : y' ∈ marks x T A v) (sm : σ y ↔ σ y') (lt : τ y < τ y')
    (h : ∀ z ∈ marks x T A v, z ≠ y → z ≠ y' → ¬(σ z ↔ σ y)) (b0 : 0 < bet x v m y) (b0' : 0 < bet x v m y') :
    loss2 (π / 2 - τ y) (τ y' - τ y) (bet x v m y) ≤ dir.real (Lo x T A v m n y) ∧
    loss2 (τ y') (τ y' - τ y) (bet x v m y') ≤ dir.real (Lo x T A v m n y') := by
  obtain ⟨b', c', F, W, e⟩ := quarter_frame L (σ y)
  have e1 := e y Iff.rfl
  have e2 := e y' sm.symm
  have fr' : ∀ z ∈ marks x T A v, Frame (at' (nx x b) (nx x c) (an τ σ z)) (nx x (m z)) (nx x (n z)) := fun z hz => by
    have f := N.fr z hz
    rcases L.pt z hz with h | h <;> rw [h] at f
    · exact f
    · exact frame_neg f
  have hb : ∀ z, cos (2 * bet x v m z) ^ 2 = (1 - 2 * ⟪nx x v, nx x (m z)⟫_ℝ ^ 2) ^ 2 := fun z => by
    have := bet_XX (v := v) (m := m) hE z
    rw [nx_sq]; exact this
  constructor
  · refine (two_loss F (L.ran y hy).1 lt (L.ran y' hy').2 (by rw [e1]; exact fr' y hy) b0 (bet_le y).2 (hb y)).trans (measureReal_mono ?_)
    rintro p ⟨h1, h2, h3, h4, h5⟩
    have hw := W p ⟨h1, h2⟩
    rw [e1, ← L.sq_eq hy] at h3 h4; rw [e2, ← L.sq_eq hy'] at h5
    refine ⟨hw, h3, h4, fun z hz ne => ?_⟩
    by_cases k : z = y'
    · rw [k]; exact h5.le
    · exact other_quarter L hw hy hz (h z hz ne k) h3
  · refine (two_loss' F (L.ran y hy).1 lt (L.ran y' hy').2 (by rw [e2]; exact fr' y' hy') b0' (bet_le y').2 (hb y')).trans (measureReal_mono ?_)
    rintro p ⟨h1, h2, h3, h4, h5⟩
    have hw := W p ⟨h1, h2⟩
    rw [e2, ← L.sq_eq hy'] at h3 h4; rw [e1, ← L.sq_eq hy] at h5
    refine ⟨hw, h3, h4, fun z hz ne => ?_⟩
    by_cases k : z = y
    · rw [k]; exact h5.le
    · exact other_quarter L hw hy' hz (fun q => h z hz k ne (q.trans sm.symm)) h3

/-! ### The lists of the quarters -/

omit L in
lemma lists_two {y z : V} (e : marks x T A v = {y, z}) (h : ¬(σ y ↔ σ z)) (g : List ℝ → ℝ) :
    g (q1 x T A v τ σ) + g (q2 x T A v τ σ) = g [τ y] + g [τ z] := by
  unfold q1 q2
  rw [e]
  have f1 : ∀ (P : V → Prop) [DecidablePred P], P y → ¬P z → ({y, z} : Finset V).filter P = {y} := fun P _ a c => by
    rw [Finset.filter_insert, ite_eq_left a, Finset.filter_singleton, ite_eq_right c]; rfl
  have f2 : ∀ (P : V → Prop) [DecidablePred P], ¬P y → P z → ({y, z} : Finset V).filter P = {z} := fun P _ a c => by
    rw [Finset.filter_insert, ite_eq_right a, Finset.filter_singleton, ite_eq_left c]
  by_cases a : σ y
  · have c : ¬σ z := fun q => h (iff_of_true a q)
    rw [f2 (fun w => ¬σ w) (not_not.2 a) c, f1 (fun w => σ w) a c]
    simp only [Finset.image_singleton, Finset.sort_singleton]; ring
  · have c : σ z := by by_contra q; exact h (iff_of_false a q)
    rw [f1 (fun w => ¬σ w) a (not_not.2 c), f2 (fun w => σ w) a c]
    simp only [Finset.image_singleton, Finset.sort_singleton]

omit L in
lemma sort_pair {s t : ℝ} (h : s < t) : ({s, t} : Finset ℝ).sort (· ≤ ·) = [s, t] := by
  rw [Finset.sort_insert (· ≤ ·) (fun b hb => by rw [Finset.mem_singleton.1 hb]; exact h.le) (by simp [h.ne]), Finset.sort_singleton]

omit L in
lemma lists_three {y y' z : V} (e : marks x T A v = {y, y', z}) (sm : σ y ↔ σ y') (h : ¬(σ y ↔ σ z)) (lt : τ y < τ y') (g : List ℝ → ℝ) :
    g (q1 x T A v τ σ) + g (q2 x T A v τ σ) = g [τ y, τ y'] + g [τ z] := by
  unfold q1 q2
  rw [e]
  have f1 : ∀ (P : V → Prop) [DecidablePred P], P y → P y' → ¬P z → ({y, y', z} : Finset V).filter P = {y, y'} := fun P _ a b c => by
    rw [Finset.filter_insert, ite_eq_left a, Finset.filter_insert, ite_eq_left b, Finset.filter_singleton, ite_eq_right c]; rfl
  have f2 : ∀ (P : V → Prop) [DecidablePred P], ¬P y → ¬P y' → P z → ({y, y', z} : Finset V).filter P = {z} := fun P _ a b c => by
    rw [Finset.filter_insert, ite_eq_right a, Finset.filter_insert, ite_eq_right b, Finset.filter_singleton, ite_eq_left c]
  by_cases a : σ y
  · have b := sm.1 a
    have c : ¬σ z := fun q => h (iff_of_true a q)
    rw [f2 (fun w => ¬σ w) (not_not.2 a) (not_not.2 b) c, f1 (fun w => σ w) a b c, Finset.image_insert, Finset.image_singleton, Finset.image_singleton,
      sort_pair lt, Finset.sort_singleton]; ring
  · have b : ¬σ y' := fun q => a (sm.2 q)
    have c : σ z := by by_contra q; exact h (iff_of_false a q)
    rw [f1 (fun w => ¬σ w) a b (not_not.2 c), f2 (fun w => σ w) a b c, Finset.image_insert, Finset.image_singleton, Finset.image_singleton,
      sort_pair lt, Finset.sort_singleton]

include hE in
/-- `OneQuarter` in terms of `σ`. -/
lemma one_iff : OneQuarter x T A v ↔ ∀ y ∈ marks x T A v, ∀ z ∈ marks x T A v, (σ y ↔ σ z) := by
  have hb : b ∈ A := by rw [L.eA]; simp
  have hc : c ∈ A := by rw [L.eA]; simp
  have key : ∀ y ∈ marks x T A v, ∀ z ∈ marks x T A v,
      (0 < ⟪x y, x b⟫_ℝ * ⟪x y, x c⟫_ℝ * (⟪x z, x b⟫_ℝ * ⟪x z, x c⟫_ℝ) ↔ (σ y ↔ σ z)) := fun y hy z hz => by
    have h1 := L.sign hE.rays hy; have h2 := L.sign hE.rays hz
    by_cases a : σ y <;> by_cases b : σ z <;> simp only [a, b, iff_true, iff_false, not_true, not_false_iff, true_iff]
    · exact mul_pos_of_neg_of_neg (h1.1 a) (h2.1 b)
    · exact not_lt.2 (mul_neg_of_neg_of_pos (h1.1 a) (h2.2 b)).le
    · exact not_lt.2 (mul_neg_of_pos_of_neg (h1.2 a) (h2.1 b)).le
    · exact mul_pos (h1.2 a) (h2.2 b)
  constructor
  · intro H y hy z hz
    obtain ⟨a, ha, a', ha', av, av', aa, h⟩ := H y hy z hz
    refine (key y hy z hz).1 ?_
    rw [L.eA] at ha ha'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
    rcases ha with rfl | rfl | rfl <;> rcases ha' with rfl | rfl | rfl
    · exact absurd rfl av
    · exact absurd rfl av
    · exact absurd rfl av
    · exact absurd rfl av'
    · exact absurd rfl aa
    · exact h
    · exact absurd rfl av'
    · convert h using 1; ring
    · exact absurd rfl aa
  · intro H y hy z hz
    exact ⟨b, hb, c, hc, L.bv, L.cv, L.bc, (key y hy z hz).2 (H y hy z hz)⟩

/-! ### The cases -/

include hE hA hv N in
/-- Without losses and turns. -/
theorem plain_case : ∃ Y Z : ℝ → ℝ, (∀ t, 0 ≤ Y t ∧ Y t ≤ 1) ∧ (∀ t, 0 ≤ Z t ∧ Z t ≤ 1) ∧
    score38 x T A v ∅ ≤ valQ (partners x T A v).card (q1 x T A v τ σ) Y + valQ (partners x T A v).card (q2 x T A v τ σ) Z
      + 1510 * max 0 (2 - ((partners x T A v).card : ℝ)) := by
  have S := score_quarters hE hA hv N L (fun _ => 0) (fun y _ => measureReal_nonneg) ∅
  obtain ⟨Y, Z, hY, hZ, e⟩ := to_valQ hE L (opp x v Bo) (fun y hy => opp_unit hE N hy) (partners x T A v).card
  refine ⟨Y, Z, hY, hZ, S.trans ?_⟩
  rw [e]
  simp only [Finset.sum_const_zero, sub_zero, Finset.sum_empty, mul_zero]
  linarith

include hE hA hv N in
/-- One quarter is empty. -/
theorem side_case (h : OneQuarter x T A v) (B : ℝ) (hB : ∀ xs Y, Marks xs → xs.length = (partners x T A v).card → (∀ t, 0 ≤ Y t ∧ Y t ≤ 1) →
    valQ (partners x T A v).card xs Y + valQ (partners x T A v).card [] 0 ≤ B) :
    score38 x T A v ∅ ≤ B + 1510 * max 0 (2 - ((partners x T A v).card : ℝ)) := by
  obtain ⟨Y, Z, hY, hZ, S⟩ := plain_case L hE hA hv N
  have M1 : Marks (q1 x T A v τ σ) := L.marks_list (Finset.filter_subset _ _)
  have M2 : Marks (q2 x T A v τ σ) := L.marks_list (Finset.filter_subset _ _)
  obtain ⟨l1, l2⟩ := L.len hE.rays
  have l3 := Finset.card_filter_add_card_filter_not (s := marks x T A v) (fun y => σ y)
  rw [card_marks hE hA hv N] at l3
  have h' := (one_iff L hE).1 h
  have emp : q1 x T A v τ σ = [] ∨ q2 x T A v τ σ = [] := by
    by_contra q; push Not at q
    have p1 := List.length_pos_iff.2 q.1; have p2 := List.length_pos_iff.2 q.2
    rw [l1] at p1; rw [l2] at p2
    obtain ⟨y, hy⟩ := Finset.card_pos.1 p1
    obtain ⟨z, hz⟩ := Finset.card_pos.1 p2
    obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hy
    obtain ⟨z1, z2⟩ := Finset.mem_filter.1 hz
    exact y2 ((h' y y1 z z1).2 z2)
  refine S.trans (add_le_add ?_ le_rfl)
  rcases emp with e | e
  · have := hB _ Z M2 (by rw [l2]; rw [e] at l1; simp only [List.length_nil] at l1; omega) hZ
    rw [e, valQ_nil]; linarith
  · have := hB _ Y M1 (by rw [l1]; rw [e] at l2; simp only [List.length_nil] at l2; omega) hY
    rw [e, valQ_nil _ Z]; linarith

include hE hA hv N in
/-- Two marks in different quarters. -/
theorem two_case (H : LocalNumbers) {y z : V} (e : marks x T A v = {y, z}) (h : ¬(σ y ↔ σ z)) :
    ∃ P, TurnsAt x T A v P ∧ score38 x T A v P ≤ 27735 := by
  have ne : y ≠ z := by rintro rfl; exact h Iff.rfl
  have hy : y ∈ marks x T A v := by rw [e]; simp
  have hz : z ∈ marks x T A v := by rw [e]; simp
  have cm : (partners x T A v).card = 2 := by rw [← card_marks hE hA hv N, e, Finset.card_pair ne]
  obtain ⟨e1, e2, e3, s0, b1, b2⟩ := turn_numbers L hE hA hv N hy hz h
  have oth : ∀ w ∈ marks x T A v, ∀ w' ∈ marks x T A v, w' ≠ w → ¬(σ w' ↔ σ w) := by
    intro w hw w' hw' q
    rw [e] at hw hw'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw hw'
    rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact absurd rfl q
    · exact fun k => h k.symm
    · exact h
    · exact absurd rfl q
  have S := score_quarters hE hA hv N L (fun w => loss (near (τ w)) (bet x v m w)) (fun w hw => lone_loss L hE hA hv N hw (oth w hw) (by
    rw [e] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact b1
    · exact b2)) {⟨y, v, z, Bo y, Bo z, m y, m z⟩}
  refine ⟨_, ⟨⟨fun p hp => ?_, fun p hp q hq _ _ => ?_⟩, fun p hp => ?_⟩, S.trans ?_⟩
  · rw [Finset.mem_singleton.1 hp]; exact the_turn hE hA hv N hy hz ne
  · rw [Finset.mem_singleton.1 hp, Finset.mem_singleton.1 hq]
  · rw [Finset.mem_singleton.1 hp]; exact ⟨rfl, hy, hz, N.par y hy, N.par z hz⟩
  have g1 := lists_two (τ := τ) e h fun l => gapSum gapF 0 l (π / 2) - 1 / 3
  have g2 := lists_two (τ := τ) e h fun l => missQ (13 / 80) l
  rw [g1, g2, Finset.sum_singleton, e1, e2, e3, e, Finset.sum_pair ne, Finset.sum_pair ne, opp_eq hE N hy, opp_eq hE N hz, ← bet_XX hE y, ← bet_XX hE z, cm]
  have K := H.two (τ y) (τ z) (bet x v m y) (bet x v m z) (L.ran y hy).1 (L.ran y hy).2 (L.ran z hz).1 (L.ran z hz).2 b1 (bet_le y).2 b2 (bet_le z).2 s0
  unfold valQ at K
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at K
  push_cast
  have mz : max 0 ((2:ℝ) - 2) = 0 := by norm_num
  rw [mz]
  linarith

include hE hA hv N in
/-- Two marks in one quarter, one in the other. -/
theorem three_case (H : LocalNumbers) {y y' z : V} (e : marks x T A v = {y, y', z}) (sm : σ y ↔ σ y') (h : ¬(σ y ↔ σ z)) (lt : τ y < τ y') :
    ∃ P, TurnsAt x T A v P ∧ score38 x T A v P ≤ 32865 := by
  have h' : ¬(σ y' ↔ σ z) := fun k => h (sm.trans k)
  have n1 : y ≠ y' := by rintro rfl; exact lt_irrefl _ lt
  have n2 : y ≠ z := by rintro rfl; exact h Iff.rfl
  have n3 : y' ≠ z := by rintro rfl; exact h' Iff.rfl
  have hy : y ∈ marks x T A v := by rw [e]; simp
  have hy' : y' ∈ marks x T A v := by rw [e]; simp
  have hz : z ∈ marks x T A v := by rw [e]; simp
  have ni : y ∉ ({y', z} : Finset V) := by simp [n1, n2]
  have cm : (partners x T A v).card = 3 := by rw [← card_marks hE hA hv N, e, Finset.card_insert_of_notMem ni, Finset.card_pair n3]
  obtain ⟨e1, e2, e3, s0, b1, b3⟩ := turn_numbers L hE hA hv N hy hz h
  obtain ⟨f1, f2, f3, s1, b2, -⟩ := turn_numbers L hE hA hv N hy' hz h'
  have third : ∀ w ∈ marks x T A v, w ≠ y → w ≠ y' → w = z := fun w hw k k' => by
    rw [e] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; tauto
  obtain ⟨l1, l2⟩ := pair_loss L hE N hy hy' sm lt (fun w hw k k' => by rw [third w hw k k']; exact fun q => h q.symm) b1 b2
  have l3 := lone_loss L hE hA hv N hz (fun w hw k => by
    by_cases q : w = y
    · rw [q]; exact h
    by_cases q' : w = y'
    · rw [q']; exact h'
    exact absurd (third w hw q q') k) b3
  let l : V → ℝ := fun w => if w = y then loss2 (π / 2 - τ y) (τ y' - τ y) (bet x v m y) else
    if w = y' then loss2 (τ y') (τ y' - τ y) (bet x v m y') else loss (near (τ z)) (bet x v m z)
  have ly : l y = loss2 (π / 2 - τ y) (τ y' - τ y) (bet x v m y) := ite_eq_left rfl
  have ly' : l y' = loss2 (τ y') (τ y' - τ y) (bet x v m y') := by simp only [l]; rw [ite_eq_right n1.symm]; exact ite_eq_left trivial
  have lz : l z = loss (near (τ z)) (bet x v m z) := by simp only [l]; rw [ite_eq_right n2.symm, ite_eq_right n3.symm]
  have np : (⟨y, v, z, Bo y, Bo z, m y, m z⟩ : Turns.Turn V) ≠ ⟨y', v, z, Bo y', Bo z, m y', m z⟩ := fun q => n1 (congrArg Turns.Turn.y q)
  have S := score_quarters hE hA hv N L l (fun w hw => by
    by_cases q : w = y
    · rw [q, ly]; exact l1
    by_cases q' : w = y'
    · rw [q', ly']; exact l2
    rw [third w hw q q', lz]; exact l3) {⟨y, v, z, Bo y, Bo z, m y, m z⟩, ⟨y', v, z, Bo y', Bo z, m y', m z⟩}
  refine ⟨_, ⟨⟨fun p hp => ?_, fun p hp q hq _ k => ?_⟩, fun p hp => ?_⟩, S.trans ?_⟩
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · exact the_turn hE hA hv N hy hz n2
    · rw [Finset.mem_singleton.1 hp]; exact the_turn hE hA hv N hy' hz n3
  · have bad : s(y, z) ≠ s(y', z) := fun k => by
      rcases Sym2.eq_iff.1 k with k | k
      · exact n1 k.1
      · exact n2 k.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · rfl
    · exact absurd k bad
    · exact absurd k.symm bad
    · rfl
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨rfl, hy, hz, N.par y hy, N.par z hz⟩
    · rw [Finset.mem_singleton.1 hp]; exact ⟨rfl, hy', hz, N.par y' hy', N.par z hz⟩
  have g1 := lists_three (τ := τ) e sm h lt fun l => gapSum gapF 0 l (π / 2) - 1 / 3
  have g2 := lists_three (τ := τ) e sm h lt fun l => missQ (13 / 80) l
  rw [g1, g2, Finset.sum_pair np, e1, e2, e3, f1, f2, f3, e, Finset.sum_insert ni, Finset.sum_pair n3, Finset.sum_insert ni, Finset.sum_pair n3, ly, ly', lz,
    opp_eq hE N hy, opp_eq hE N hy', opp_eq hE N hz, ← bet_XX hE y, ← bet_XX hE y', ← bet_XX hE z, cm]
  have K := H.three (τ y) (τ y') (τ z) (bet x v m y) (bet x v m y') (bet x v m z) (L.ran y hy).1 lt (L.ran y' hy').2 (L.ran z hz).1 (L.ran z hz).2
    b1 (bet_le y).2 b2 (bet_le y').2 b3 (bet_le z).2 s0 s1
  unfold valQ at K
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, lt.ne', ↓reduceIte] at K
  push_cast
  have mz : max 0 ((2:ℝ) - 3) = 0 := by norm_num
  rw [mz]
  linarith

end

/-- **The local bound and the table from the numbers.** -/
theorem local_of_numbers (H : LocalNumbers) : LocalTable := by
  have side : ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Eleven x T → ∀ A ∈ T, ∀ v ∈ A,
      ((partners x T A v).card = 1 → score38 x T A v ∅ ≤ 16835 + 1510) ∧
      ((partners x T A v).card = 2 → OneQuarter x T A v → score38 x T A v ∅ ≤ 20448) ∧
      ((partners x T A v).card = 3 → OneQuarter x T A v → score38 x T A v ∅ ≤ 23705) := by
    intro V x T hE A hA v hv
    obtain ⟨b, c, τ, σ, L⟩ := exists_loc hE.rays hE.bases hA hv
    obtain ⟨Bo, m, n, N⟩ := exists_ends (A := A) (v := v) hE
    refine ⟨fun k => ?_, fun k q => ?_, fun k q => ?_⟩
    · have q : OneQuarter x T A v := by
        rw [one_iff L hE]
        intro y hy z hz
        have c1 : (marks x T A v).card = 1 := by rw [card_marks hE hA hv N, k]
        obtain ⟨w, e⟩ := Finset.card_eq_one.1 c1
        rw [e] at hy hz
        rw [Finset.mem_singleton.1 hy, Finset.mem_singleton.1 hz]
      have := side_case L hE hA hv N q 16835 (by
        rw [k]; intro xs Y hx l hY
        obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 l
        have r := hx.2 t (by simp)
        have := H.one t (Y t) r.1 r.2 (hY t).1 (hY t).2
        push_cast
        have e : valQ 1 [t] Y = valQ 1 [t] fun _ => Y t := by simp [valQ]
        rw [e]; exact this)
      rw [k] at this; norm_num at this ⊢; exact this
    · have := side_case L hE hA hv N q 20448 (by rw [k]; exact_mod_cast H.same2)
      rw [k] at this; norm_num at this ⊢; exact this
    · have := side_case L hE hA hv N q 23705 (by rw [k]; exact_mod_cast H.same3)
      rw [k] at this
      have mz : max 0 ((2:ℝ) - ((3:ℕ):ℝ)) = 0 := by norm_num
      rw [mz] at this; linarith
  refine ⟨fun {V} x T hE A hA v hv m0 => ?_, side⟩
  obtain ⟨b, c, τ, σ, L⟩ := exists_loc hE.rays hE.bases hA hv
  obtain ⟨Bo, m, n, N⟩ := exists_ends (A := A) (v := v) hE
  obtain ⟨k1, k2, k3⟩ := side x T hE A hA v hv
  have cM := card_marks hE hA hv N
  have ten : (partners x T A v).card ≤ 10 := by
    have : partners x T A v ⊆ T.erase A := fun B hB => by
      obtain ⟨h1, d, -⟩ := Finset.mem_filter.1 hB
      exact Finset.mem_erase.2 ⟨fun e => Finset.disjoint_left.1 d hv (e ▸ hv), h1⟩
    have := Finset.card_le_card this
    rwa [Finset.card_erase_of_mem hA, hE.card] at this
  by_cases m1 : (partners x T A v).card = 1
  · exact ⟨∅, turnsAt_empty A v, (k1 m1).trans (by rw [m1]; norm_num)⟩
  by_cases m4 : 4 ≤ (partners x T A v).card
  · obtain ⟨Y, Z, hY, hZ, S⟩ := plain_case L hE hA hv N
    obtain ⟨l1, l2⟩ := L.len hE.rays
    have l3 := Finset.card_filter_add_card_filter_not (s := marks x T A v) (fun y => σ y)
    have M1 : Marks (q1 x T A v τ σ) := L.marks_list (Finset.filter_subset _ _)
    have M2 : Marks (q2 x T A v τ σ) := L.marks_list (Finset.filter_subset _ _)
    have ls : (q1 x T A v τ σ).length + (q2 x T A v τ σ).length = (partners x T A v).card := by rw [l1, l2]; omega
    have K := H.many _ _ Y Z M1 M2 hY hZ (by rw [ls]; exact m4) (by rw [ls]; exact ten)
    rw [ls] at K
    refine ⟨∅, turnsAt_empty A v, S.trans ?_⟩
    have mz : max 0 ((2:ℝ) - ((partners x T A v).card : ℝ)) = 0 := by
      have : (4:ℝ) ≤ (partners x T A v).card := by exact_mod_cast m4
      exact max_eq_left (by linarith)
    rw [mz]; linarith
  by_cases q : OneQuarter x T A v
  · by_cases m2 : (partners x T A v).card = 2
    · exact ⟨∅, turnsAt_empty A v, (k2 m2 q).trans (by rw [m2]; norm_num)⟩
    · have m3 : (partners x T A v).card = 3 := by omega
      exact ⟨∅, turnsAt_empty A v, (k3 m3 q).trans (by rw [m3]; norm_num)⟩
  rw [one_iff L hE] at q
  push Not at q
  obtain ⟨y, hy, z, hz, d⟩ := q
  have d' : ¬(σ y ↔ σ z) := by rcases d with d | d <;> tauto
  have yz : y ≠ z := by rintro rfl; exact d' Iff.rfl
  have sub : ({y, z} : Finset V) ⊆ marks x T A v := Finset.insert_subset hy (Finset.singleton_subset_iff.2 hz)
  by_cases m2 : (partners x T A v).card = 2
  · have e : marks x T A v = {y, z} := (Finset.eq_of_subset_of_card_le sub (by rw [cM, m2, Finset.card_pair yz])).symm
    obtain ⟨P, h1, h2⟩ := two_case L hE hA hv N H e d'
    exact ⟨P, h1, h2.trans (by rw [m2]; norm_num)⟩
  · have m3 : (partners x T A v).card = 3 := by omega
    have c1 : (marks x T A v \ {y, z}).card = 1 := by rw [Finset.card_sdiff_of_subset sub, cM, m3, Finset.card_pair yz]
    obtain ⟨w, ew⟩ := Finset.card_eq_one.1 c1
    have hw : w ∈ marks x T A v ∧ w ∉ ({y, z} : Finset V) := by rw [← Finset.mem_sdiff, ew]; simp
    have e : marks x T A v = {w, y, z} := by
      rw [← Finset.sdiff_union_of_subset sub, ew]; rfl
    have wy : w ≠ y := fun k => hw.2 (by rw [k]; simp)
    have wz : w ≠ z := fun k => hw.2 (by rw [k]; simp)
    have fin : ∀ a b' c' : V, marks x T A v = {a, b', c'} → a ≠ b' → (σ a ↔ σ b') → ¬(σ a ↔ σ c') → ∃ P, TurnsAt x T A v P ∧ score38 x T A v P ≤ 32865 := by
      intro a b' c' e ab sm ds
      have ha : a ∈ marks x T A v := by rw [e]; simp
      have hb' : b' ∈ marks x T A v := by rw [e]; simp
      rcases lt_trichotomy (τ a) (τ b') with lt | eq | lt
      · exact three_case L hE hA hv N H e sm ds lt
      · refine absurd (L.inj hE.rays ha hb' ?_) ab
        unfold an; by_cases k : σ a
        · rw [ite_eq_left k, ite_eq_left (sm.1 k), eq]
        · rw [ite_eq_right k, ite_eq_right fun q => k (sm.2 q), eq]
      · exact three_case L hE hA hv N H (by rw [e, Finset.insert_comm]) sm.symm (fun q => ds (sm.trans q)) lt
    have res : ∃ P, TurnsAt x T A v P ∧ score38 x T A v P ≤ 32865 := by
      by_cases k : σ w ↔ σ y
      · exact fin w y z e wy k fun q => d' (k.symm.trans q)
      · refine fin w z y (by rw [e, Finset.pair_comm]) wz ?_ k
        tauto
    obtain ⟨P, h1, h2⟩ := res
    exact ⟨P, h1, h2.trans (by rw [m3]; norm_num)⟩

end LensEstimate
