import TwoAverages.Charge
import TwoAverages.Count
import TwoAverages.Local
import Smallest.Reduction
import WeightedWinners.Select

/-! # The two averages, and the theorems -/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace TwoAverages

open Turns (nx nx_norm nx_zero)
open PatternRule (dir)
open Polygon (Frame)

section
variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- `v` is the strongest ray of `A` and is beaten by a mark. -/
def Wev (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : Set E :=
  {p | (∀ w ∈ A, w ≠ v → ⟪p, nx x w⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2) ∧ ∃ y ∈ marks x T A v, ⟪p, nx x v⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2}

/-- `v`, a mate of it in `A`, and a mark are candidates. -/
def Bev (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : Set E :=
  {p | Cand p (nx x v) ∧ (∃ w ∈ A, w ≠ v ∧ Cand p (nx x w)) ∧ ∃ y ∈ marks x T A v, Cand p (nx x y)}

section
variable (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
include hx hT

lemma mates {A : Finset V} (hA : A ∈ T) {v : V} (hv : v ∈ A) :
    ∃ b c, A = {v, b, c} ∧ b ≠ v ∧ c ≠ v ∧ b ≠ c ∧ Frame (nx x v) (nx x b) (nx x c) := by
  have h2 : (A.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, (hT A hA).card_eq]
  obtain ⟨b, c, bc, e⟩ := Finset.card_eq_two.1 h2
  have hb : b ∈ A.erase v := by rw [e]; simp
  have hc : c ∈ A.erase v := by rw [e]; simp
  obtain ⟨bv, hb⟩ := Finset.mem_erase.1 hb
  obtain ⟨cv, hc⟩ := Finset.mem_erase.1 hc
  have cl := (hT A hA).isClique
  exact ⟨b, c, by rw [← e, Finset.insert_erase hv], bv, cv, bc, nx_norm hx.ne_zero v, nx_norm hx.ne_zero b, nx_norm hx.ne_zero c,
    nx_zero (cl hv hb bv.symm).2, nx_zero (cl hv hc cv.symm).2, nx_zero (cl hb hc bc).2⟩

/-- A mark is orthogonal to its ray and to no mate. -/
lemma mark_geo {A : Finset V} (hA : A ∈ T) {v y : V} (hv : v ∈ A) (hy : y ∈ marks x T A v) :
    ⟪nx x v, nx x y⟫_ℝ = 0 ∧ ∀ w ∈ A, w ≠ v → ⟪nx x w, nx x y⟫_ℝ ≠ 0 := by
  obtain ⟨-, h1, B, hB, d, hyB⟩ := Finset.mem_filter.1 hy
  have nA : y ∉ A := fun h => Finset.disjoint_left.1 d h hyB
  refine ⟨nx_zero h1.2, fun w hw ne => Turns.nx_ne hx.ne_zero fun h => ne ?_⟩
  exact separate_of_rays hx hT A hA y nA w hw v hv ⟨fun e => nA (e ▸ hw), by rw [real_inner_comm]; exact h⟩ h1.symm

omit hT in
lemma nx_inj {u v : V} (h : nx x u = nx x v ∨ nx x u = -nx x v) : u = v := by
  by_contra ne
  have a := norm_ne_zero_iff.2 (hx.ne_zero v)
  have key : ∀ r : ℝ, nx x u = r • nx x v → False := fun r e => by
    refine hx.not_parallel u v ne (r⁻¹ * ‖x v‖ * ‖x u‖⁻¹) ?_
    have r0 : r ≠ 0 := fun h => by
      have := nx_norm hx.ne_zero u; rw [e, h, zero_smul, norm_zero] at this; norm_num at this
    have : x v = ‖x v‖ • nx x v := by unfold nx; rw [smul_smul, mul_inv_cancel₀ a, one_smul]
    have e' : nx x v = r⁻¹ • nx x u := by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul]
    nth_rw 1 [this]; rw [e']; unfold nx; simp only [smul_smul]; congr 1; ring
  rcases h with h | h
  · exact key 1 (by rw [h, one_smul])
  · exact key (-1) (by rw [h]; simp)

/-- The local bound at one occurrence. -/
lemma occ_bound {A : Finset V} (hA : A ∈ T) {v : V} (hv : v ∈ A) :
    5 * dir.real (Wev x T A v) + ((partners x T A v).card * h0 - dir.real (Bev x T A v)) ≤
      7 * (allowed (partners x T A v).card (marks x T A v).card / 10 ^ 5) := by
  obtain ⟨b, c, eA, bv, cv, bc, fr⟩ := mates hx hT hA hv
  have hb : b ∈ A := by rw [eA]; simp
  have hc : c ∈ A := by rw [eA]; simp
  let Y := (marks x T A v).image (nx x)
  have cY : Y.card = (marks x T A v).card := Finset.card_image_of_injective _ fun u w h => nx_inj hx (Or.inl h)
  have L := localBound (nx x v) (nx x b) (nx x c) Y (partners x T A v).card fr
    (by rw [cY]; exact marks_le_partners hx hT hA hv)
    (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      have g := mark_geo hx hT hA hv hy
      exact ⟨nx_norm hx.ne_zero y, g.1, g.2 b hb bv, g.2 c hc cv⟩)
    (fun z hz w hw ne e => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hw
      exact ne (by rw [nx_inj hx (Or.inr e)]))
  rw [cY] at L
  have e1 : Wev x T A v = Beaten (nx x v) (nx x b) (nx x c) Y := by
    ext p
    simp only [Wev, Beaten, Set.mem_ofPred_eq, Y, Finset.exists_mem_image]
    rw [← and_assoc]
    refine and_congr_left fun _ => ⟨fun h => ⟨h b hb bv, h c hc cv⟩, fun h w hw ne => ?_⟩
    rw [eA] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact absurd rfl ne
    · exact h.1
    · exact h.2
  have e2 : Bev x T A v = Both (nx x v) (nx x b) (nx x c) Y := by
    ext p
    simp only [Bev, Both, Set.mem_ofPred_eq, Y, Finset.exists_mem_image]
    refine and_congr_right fun _ => and_congr_left fun _ => ⟨?_, ?_⟩
    · rintro ⟨w, hw, ne, h⟩
      rw [eA] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact absurd rfl ne
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨b, hb, bv, h⟩
      · exact ⟨c, hc, cv, h⟩
  rw [e1, e2]; exact L

omit hT in
/-- Almost no direction has equal strengths of two orthogonal rays of the list. -/
lemma no_ties : ∀ᵐ p ∂dir, ∀ u v : {v // v ∈ T.biUnion id}, (orthGraph x).Adj u.1 v.1 → ⟪p, nx x u⟫_ℝ ^ 2 ≠ ⟪p, nx x v⟫_ℝ ^ 2 := by
  suffices h : ∀ᵐ p ∂(volume : Measure E), ∀ u v : {v // v ∈ T.biUnion id}, (orthGraph x).Adj u.1 v.1 →
      ⟪p, nx x u⟫_ℝ ^ 2 ≠ ⟪p, nx x v⟫_ℝ ^ 2 from TakeOver.dir_ac.ae_le h
  rw [ae_all_iff]; intro u
  rw [ae_all_iff]; intro v
  by_cases h : (orthGraph x).Adj u.1 v.1
  · have n := fun v => norm_ne_zero_iff.1 (by rw [nx_norm hx.ne_zero v]; norm_num : ‖nx x v‖ ≠ 0)
    have := WeightedWinners.ties_null_w (n u) (n v) (nx_zero h.2) one_pos one_pos
    rw [ae_iff]
    simpa [h, TakeOver.share, nx_norm hx.ne_zero] using this
  · simp [h]

omit hx in
/-- **The first experiment**: some winner is beaten by a mark. -/
lemma some_win (hN : NoChoice (orthGraph x) T) {p : E}
    (hp : ∀ u v : {v // v ∈ T.biUnion id}, (orthGraph x).Adj u.1 v.1 → ⟪p, nx x u⟫_ℝ ^ 2 ≠ ⟪p, nx x v⟫_ℝ ^ 2) :
    ∃ A ∈ T, ∃ v ∈ A, p ∈ Wev x T A v := by
  have mem : ∀ {A v}, A ∈ T → v ∈ A → v ∈ T.biUnion id := fun hA hv => Finset.mem_biUnion.2 ⟨_, hA, hv⟩
  have ex : ∀ A : {A // A ∈ T}, ∃ v ∈ A.1, ∀ w ∈ A.1, w ≠ v → ⟪p, nx x w⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2 := by
    intro A
    obtain ⟨v, hv, m⟩ := A.1.exists_max_image (fun v => ⟪p, nx x v⟫_ℝ ^ 2) (clique hT A.1 A.2).1
    exact ⟨v, hv, fun w hw ne => lt_of_le_of_ne (m w hw)
      (hp ⟨w, mem A.2 hw⟩ ⟨v, mem A.2 hv⟩ ((hT A.1 A.2).isClique hw hv ne))⟩
  choose f h1 h2 using ex
  obtain ⟨A, B, d, e⟩ := hN f h1
  have key : ∀ A B : {A // A ∈ T}, Disjoint A.1 B.1 → (orthGraph x).Adj (f A) (f B) →
      ⟪p, nx x (f A)⟫_ℝ ^ 2 < ⟪p, nx x (f B)⟫_ℝ ^ 2 → ∃ A ∈ T, ∃ v ∈ A, p ∈ Wev x T A v := fun A B d e l =>
    ⟨A.1, A.2, f A, h1 A, h2 A, f B, Finset.mem_filter.2 ⟨mem B.2 (h1 B), e, B.1, B.2, d, h1 B⟩, l⟩
  rcases lt_or_gt_of_ne (hp ⟨_, mem A.2 (h1 A)⟩ ⟨_, mem B.2 (h1 B)⟩ e) with l | l
  · exact key A B d e l
  · exact key B A d.symm e.symm l

omit hx hT in
lemma measurable_Wev (A : Finset V) (v : V) : MeasurableSet (Wev x T A v) := by
  have e : Wev x T A v = (⋂ w ∈ A.erase v, {p | ⟪p, nx x w⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2}) ∩
      ⋃ y ∈ marks x T A v, {p | ⟪p, nx x v⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2} := by
    ext p; simp only [Wev, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Finset.mem_erase, exists_prop]
    exact and_congr_left fun _ => ⟨fun h w hw => h w hw.2 hw.1, fun h w hw ne => h w ⟨ne, hw⟩⟩
  rw [e]
  exact (Finset.measurableSet_biInter _ fun w _ => measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (Finset.measurableSet_biUnion _ fun w _ => measurableSet_lt (by fun_prop) (by fun_prop))

omit hx hT in
lemma measurable_Bev (A : Finset V) (v : V) : MeasurableSet (Bev x T A v) := by
  have e : Bev x T A v = {p | Cand p (nx x v)} ∩ ((⋃ w ∈ A.erase v, {p | Cand p (nx x w)}) ∩ ⋃ y ∈ marks x T A v, {p | Cand p (nx x y)}) := by
    ext p; simp only [Bev, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_erase, exists_prop]
    refine and_congr_right fun _ => and_congr_left fun _ => exists_congr fun w => by tauto
  rw [e]
  exact (measurable_cand _).inter ((Finset.measurableSet_biUnion _ fun w _ => measurable_cand _).inter
    (Finset.measurableSet_biUnion _ fun w _ => measurable_cand _))

theorem first (hN : NoChoice (orthGraph x) T) : 1 ≤ ∑ A ∈ T, ∑ v ∈ A, dir.real (Wev x T A v) := by
  have h : ∀ᵐ p ∂dir, p ∈ ⋃ a ∈ T.sigma fun A => A, Wev x T a.1 a.2 := by
    filter_upwards [no_ties hx] with p hp
    obtain ⟨A, hA, v, hv, hw⟩ := some_win hT hN hp
    exact Set.mem_iUnion₂.2 ⟨⟨A, v⟩, Finset.mem_sigma.2 ⟨hA, hv⟩, hw⟩
  have e : dir.real (⋃ a ∈ T.sigma fun A => A, Wev x T a.1 a.2) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  rw [Finset.sum_sigma', ← e]
  exact measureReal_biUnion_finset_le _ _

/-! ### The second experiment -/

omit hx hT in
/-- Twice the charge at `(A, v)`, as a function of the direction. -/
noncomputable def chg (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) (p : E) : ℝ :=
  (∑ B ∈ partners x T A v, ∑ y ∈ B.filter fun y => (orthGraph x).Adj v y,
    Set.indicator {p | Cand p (nx x v) ∧ Cand p (nx x y)} 1 p) - Set.indicator (Bev x T A v) 1 p

/-- One occurrence: the integral. -/
lemma chg_int {A : Finset V} (hA : A ∈ T) {v : V} (hv : v ∈ A) : Integrable (chg x T A v) dir ∧
    ∫ p, chg x T A v p ∂dir = (partners x T A v).card * h0 - dir.real (Bev x T A v) := by
  have ind : ∀ S : Set E, MeasurableSet S → Integrable (S.indicator (1 : E → ℝ)) dir := fun S hS =>
    (integrable_const (1:ℝ)).indicator hS
  have mS : ∀ y, MeasurableSet {p : E | Cand p (nx x v) ∧ Cand p (nx x y)} := fun y => (measurable_cand _).inter (measurable_cand _)
  have i1 : ∀ B ∈ partners x T A v, Integrable (fun p => ∑ y ∈ B.filter fun y => (orthGraph x).Adj v y,
      Set.indicator {p | Cand p (nx x v) ∧ Cand p (nx x y)} (1 : E → ℝ) p) dir := fun B _ =>
    integrable_finsetSum _ fun y _ => ind _ (mS y)
  refine ⟨(integrable_finsetSum _ i1).sub (ind _ (measurable_Bev A v)), ?_⟩
  unfold chg
  rw [integral_sub (integrable_finsetSum _ i1) (ind _ (measurable_Bev A v)), integral_finsetSum _ i1,
    integral_indicator_one (measurable_Bev A v), Finset.sum_congr rfl fun B hB => ?_, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨hBT, d, y, hy, e⟩ := Finset.mem_filter.1 hB
  have one : (B.filter fun y => (orthGraph x).Adj v y) = {y} := by
    ext z
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun h => (unique_angle hx hT hA hBT d hv hv h.1 hy h.2 e).2, fun h => h ▸ ⟨hy, e⟩⟩
  rw [one]
  simp only [Finset.sum_singleton]
  rw [integral_indicator_one (mS y)]
  obtain ⟨b, c, eA, bv, cv, bc, fr⟩ := mates hx hT hA hv
  have g := mark_geo hx hT hA hv (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨B, hBT, hy⟩, e, B, hBT, d, hy⟩ : y ∈ marks x T A v)
  obtain ⟨t, -, ht⟩ := mark_angle fr (nx_norm hx.ne_zero y) g.1 (g.2 b (by rw [eA]; simp) bv) (g.2 c (by rw [eA]; simp) cv)
  rw [← pair_h0 fr t]
  congr 1; ext p
  have : Cand p (nx x y) ↔ Cand p (Mates.at' (nx x b) (nx x c) t) := by
    unfold Cand
    rcases ht with h | h <;> rw [h]
    rw [inner_neg_right, neg_sq]
  simp only [Set.mem_ofPred_eq, this]

/-- The second experiment at one direction. -/
lemma chg_point (hN : NoChoice (orthGraph x) T) {p : E}
    (hp : ∀ u v : {v // v ∈ T.biUnion id}, (orthGraph x).Adj u.1 v.1 → ⟪p, nx x u⟫_ℝ ^ 2 ≠ ⟪p, nx x v⟫_ℝ ^ 2) :
    2 ≤ ∑ A ∈ T, ∑ v ∈ A, chg x T A v p := by
  have mem : ∀ {A v}, A ∈ T → v ∈ A → v ∈ T.biUnion id := fun hA hv => Finset.mem_biUnion.2 ⟨_, hA, hv⟩
  let S : {A // A ∈ T} → Finset V := fun A => A.1.filter fun v => Cand p (nx x v)
  let C : {A // A ∈ T} × V → {A // A ∈ T} × V → Prop := fun a b => Disjoint a.1.1 b.1.1 ∧ (orthGraph x).Adj a.2 b.2
  have hS : ∀ A, (S A).card = 1 ∨ (S A).card = 2 := by
    intro A
    obtain ⟨v, hv⟩ := (clique hT A.1 A.2).1
    obtain ⟨b, c, eA, bv, cv, bc, fr⟩ := mates hx hT A.2 hv
    have s := SharedWinner.norm_sq' fr p
    have hb : b ∈ A.1 := by rw [eA]; simp
    have hc : c ∈ A.1 := by rw [eA]; simp
    have t1 := hp ⟨v, mem A.2 hv⟩ ⟨b, mem A.2 hb⟩ ((hT A.1 A.2).isClique hv hb bv.symm)
    have le : (S A).card ≤ 3 := (Finset.card_filter_le _ _).trans (hT A.1 A.2).card_eq.le
    have ne0 : (S A).card ≠ 0 := by
      intro h
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
      have h1 := not_lt.1 (h hv); have h2 := not_lt.1 (h hb); have h3 := not_lt.1 (h hc)
      exact t1 (by linarith)
    have ne3 : (S A).card ≠ 3 := by
      intro h
      have := Finset.filter_card_eq (h.trans (hT A.1 A.2).card_eq.symm)
      have h1 : _ < _ := this v hv; have h2 : _ < _ := this b hb; have h3 : _ < _ := this c hc
      linarith
    omega
  have ch := charge S C hS (fun a b h => ⟨h.1.symm, h.2.symm⟩) (fun a b h e => by
      have := h.1; rw [e] at this
      obtain ⟨v, hv⟩ := (clique hT b.1.1 b.1.2).1
      exact Finset.disjoint_left.1 this hv hv)
    fun f hf => by
      obtain ⟨A, B, h⟩ := hN f fun A => (Finset.mem_filter.1 (hf A)).1
      exact ⟨A, B, h⟩
  have ch : (2:ℝ) ≤ ∑ A : {A // A ∈ T}, ∑ v ∈ S A, (twiceCharge S C (A, v) : ℝ) := by exact_mod_cast ch
  have cC : ∀ a b, C a b ↔ Disjoint a.1.1 b.1.1 ∧ (orthGraph x).Adj a.2 b.2 := fun _ _ => Iff.rfl
  clear_value C
  refine ch.trans ?_
  rw [← Finset.sum_coe_sort T]
  refine Finset.sum_le_sum fun A _ => ?_
  -- outside the candidates the charge is 0
  have zero : ∀ v ∈ A.1, v ∉ S A → chg x T A.1 v p = 0 := by
    intro v hv h
    have h : ¬Cand p (nx x v) := fun c => h (Finset.mem_filter.2 ⟨hv, c⟩)
    unfold chg
    rw [Set.indicator_of_notMem fun hh => h hh.1, Finset.sum_eq_zero, sub_zero]
    exact fun B _ => Finset.sum_eq_zero fun y _ => Set.indicator_of_notMem (fun hh => h hh.1) _
  rw [← Finset.sum_subset (Finset.filter_subset _ _ : S A ⊆ A.1) zero]
  refine Finset.sum_le_sum fun v hvS => ?_
  obtain ⟨hv, cv⟩ := Finset.mem_filter.1 hvS
  -- the number of candidate marks
  have hl : (load S C (A, v) : ℝ) = ∑ B ∈ partners x T A.1 v, ∑ y ∈ B.filter fun y => (orthGraph x).Adj v y,
      Set.indicator {p | Cand p (nx x v) ∧ Cand p (nx x y)} (1 : E → ℝ) p := by
    unfold load
    push_cast
    let g : Finset V → ℝ := fun B => (((B.filter fun v => Cand p (nx x v)).filter fun w => Disjoint A.1 B ∧ (orthGraph x).Adj v w).card : ℝ)
    have eg : ∀ B : {A // A ∈ T}, (((S B).filter fun w => C (A, v) (B, w)).card : ℝ) = g B.1 := fun B => by
      simp only [g]; congr 2; ext w; simp only [cC, S, Finset.mem_filter]
    refine (Finset.sum_congr rfl fun B _ => eg B).trans ?_
    rw [Finset.sum_coe_sort T g]
    simp only [g]
    have sub : partners x T A.1 v ⊆ T := Finset.filter_subset _ _
    rw [← Finset.sum_subset sub]
    · refine Finset.sum_congr rfl fun B hB => ?_
      have d := (Finset.mem_filter.1 hB).2.1
      have : ∀ y, Set.indicator {p | Cand p (nx x v) ∧ Cand p (nx x y)} (1 : E → ℝ) p = if Cand p (nx x y) then 1 else 0 := fun y => by
        rw [Set.indicator_apply]
        simp only [Set.mem_ofPred_eq, cv, true_and, Pi.one_apply]
      simp only [this]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter, Finset.filter_filter]
      congr 2; ext y; simp only [d, true_and, Finset.mem_filter]; tauto
    · intro B hB h
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy ⟨d, e⟩
      exact h (Finset.mem_filter.2 ⟨hB, d, y, (Finset.mem_filter.1 hy).1, e⟩)
  unfold chg
  rw [← hl]
  have pos : (∃ y ∈ marks x T A.1 v, Cand p (nx x y)) ↔ load S C (A, v) ≠ 0 := by
    unfold load
    rw [ne_eq, Finset.sum_eq_zero_iff]
    push Not
    constructor
    · rintro ⟨y, hy, c⟩
      obtain ⟨-, e, B, hB, d, hyB⟩ := Finset.mem_filter.1 hy
      exact ⟨⟨B, hB⟩, Finset.mem_univ _, Finset.card_ne_zero.2 ⟨y, by
        rw [Finset.mem_filter, cC]; exact ⟨Finset.mem_filter.2 ⟨hyB, c⟩, d, e⟩⟩⟩
    · rintro ⟨B, -, h⟩
      obtain ⟨y, hy⟩ := Finset.card_ne_zero.1 h
      rw [Finset.mem_filter, cC] at hy
      obtain ⟨h1, d, e⟩ := hy
      obtain ⟨hyB, c⟩ := Finset.mem_filter.1 h1
      exact ⟨y, Finset.mem_filter.2 ⟨mem B.2 hyB, e, B.1, B.2, d, hyB⟩, c⟩
  unfold twiceCharge
  simp only
  by_cases one : (S A).card = 1
  · rw [ite_eq_left one, Set.indicator_of_notMem, sub_zero]
    rintro ⟨-, ⟨w, hw, ne, cw⟩, -⟩
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 one
    have h1 : w ∈ S A := Finset.mem_filter.2 ⟨hw, cw⟩
    rw [hu, Finset.mem_singleton] at h1 hvS
    exact ne (h1.trans hvS.symm)
  · rw [ite_eq_right one]
    by_cases l : load S C (A, v) = 0
    · rw [l, Set.indicator_of_notMem fun hh => pos.1 hh.2.2 l]; simp
    · rw [Set.indicator_of_mem]
      · rw [Nat.cast_sub (by omega)]; simp
      · refine ⟨cv, ?_, pos.2 l⟩
        obtain ⟨w, hw, ne⟩ := Finset.exists_mem_ne (show 1 < (S A).card by have := hS A; omega) v
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
        exact ⟨w, h1, ne, h2⟩

theorem second (hN : NoChoice (orthGraph x) T) :
    2 ≤ ∑ A ∈ T, ∑ v ∈ A, ((partners x T A v).card * h0 - dir.real (Bev x T A v)) := by
  have i : ∀ A ∈ T, Integrable (fun p => ∑ v ∈ A, chg x T A v p) dir := fun A hA =>
    integrable_finsetSum _ fun v hv => (chg_int hx hT hA hv).1
  have e : ∫ p, ∑ A ∈ T, ∑ v ∈ A, chg x T A v p ∂dir = ∑ A ∈ T, ∑ v ∈ A, ((partners x T A v).card * h0 - dir.real (Bev x T A v)) := by
    rw [integral_finsetSum _ i]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [integral_finsetSum _ fun v hv => (chg_int hx hT hA hv).1]
    exact Finset.sum_congr rfl fun v hv => (chg_int hx hT hA hv).2
  rw [← e]
  have c : ∫ _ : E, (2:ℝ) ∂dir = 2 := by simp
  rw [← c]
  refine integral_mono_ae (integrable_const _) (integrable_finsetSum _ i) ?_
  filter_upwards [no_ties hx] with p hp
  exact chg_point hx hT hN hp

end
end

/-! ### The theorems -/

/-- **Inequality (1) of 045.** -/
theorem contact_inequality : ContactInequality := by
  intro V x T hx hT hN
  have a := first hx hT hN
  have b := second hx hT hN
  have c : ∑ A ∈ T, ∑ v ∈ A, (5 * dir.real (Wev x T A v) + ((partners x T A v).card * h0 - dir.real (Bev x T A v))) ≤
      ∑ A ∈ T, ∑ v ∈ A, 7 * (allowed (partners x T A v).card (marks x T A v).card / 10 ^ 5) :=
    Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun v hv => occ_bound hx hT hA hv
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at c
  have d : ∑ A ∈ T, ∑ v ∈ A, allowed (partners x T A v).card (marks x T A v).card =
      ∑ A ∈ T, ∑ v ∈ A, (1463 * ((partners x T A v).card : ℝ) - 187 * ((partners x T A v).card - (marks x T A v).card : ℕ) -
        122 * ((marks x T A v).card - 2 : ℕ)) := by
    refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun v hv => ?_
    rw [Nat.cast_sub (marks_le_partners hx hT hA hv)]
    unfold allowed
    rcases le_total 2 (marks x T A v).card with h | h
    · rw [min_eq_left h, Nat.cast_sub h]; push_cast; ring
    · rw [min_eq_right h, Nat.sub_eq_zero_of_le h]; push_cast; ring
  have s := sum_partners hx hT
  have s : ∑ A ∈ T, ∑ v ∈ A, ((partners x T A v).card : ℝ) = 2 * numContacts x T := by exact_mod_cast s
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, s] at d
  simp only [← Finset.sum_div] at c
  rw [d] at c
  have r1 : (repeats x T : ℝ) = ∑ A ∈ T, ∑ v ∈ A, (((partners x T A v).card - (marks x T A v).card : ℕ) : ℝ) := by
    unfold repeats; push_cast; rfl
  have r2 : (crowds x T : ℝ) = ∑ A ∈ T, ∑ v ∈ A, (((marks x T A v).card - 2 : ℕ) : ℝ) := by unfold crowds; push_cast; rfl
  rw [← r1, ← r2] at c
  have : (100000:ℝ) + 187 * repeats x T + 122 * crowds x T ≤ 2926 * numContacts x T := by
    simp only [Finset.sum_sub_distrib] at b c
    linarith
  exact_mod_cast this

theorem thirtyFive_of_noChoice {V : Type} {x : V → E} {T : Finset (Finset V)} (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
    (h : NoChoice (orthGraph x) T) : 35 ≤ numContacts x T := by
  have := contact_inequality x T hx hT h; omega

theorem thirtyFive : ThirtyFive := fun _ _ hx hT odd unc =>
  thirtyFive_of_noChoice hx hT ((representatives _ _ (clique hT) (separate_of_rays hx hT) odd).1 unc)

theorem elevenBases : ElevenBases := fun x T hx hT h11 h29 unc =>
  thirtyFive x T hx hT (noOdd_of_card (clique hT) (separate_of_rays hx hT) (by
    rw [Finset.sum_congr rfl fun t ht => (hT t ht).card_eq, Finset.sum_const, h11]; simp; omega)) unc

theorem disjointBases : DisjointBases := fun x T hx hT hd unc =>
  (thirtyFive x T hx hT (fun k k1 _ B v Bi _ hB hv => by
    have : (0 : ZMod k) ≠ 1 := by
      intro e
      have := congrArg ZMod.val e
      rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at this; omega
    have h := hd _ (hB 0) _ (hB 1) (Bi.ne this)
    refine Finset.disjoint_left.1 h (hv 0).2 ?_
    rw [zero_add]; exact (hv 1).1) unc).trans (contacts_le_extra hd)

theorem elevenKS : ElevenKS := fun x h h11 h29 =>
  elevenBases x _ ⟨h.ne_zero, h.not_parallel⟩ (fun _ ht => SimpleGraph.mem_cliqueFinset_iff.1 ht) h11 h29 h.uncol

end TwoAverages
