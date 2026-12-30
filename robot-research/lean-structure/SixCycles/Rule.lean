import SixCycles.Costs
import SixCycles.Hexagon

/-!
# The six-cycle rule (046c, section 2)
-/

open scoped InnerProductSpace

namespace SixCycles

open Classical TriangleRules ReflectedRepairs SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget TakeOver
open WeightedWinners (Fd)

variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

lemma z1 : ∀ i : ZMod 6, i ≠ i + 1 := by decide
lemma z2 : ∀ i : ZMod 6, i - 1 ≠ i := by decide
lemma z3 : ∀ i : ZMod 6, i + 2 ≠ i := by decide
lemma z4 : ∀ i j : ZMod 6, (i = j ∨ i = j + 1) → (i + 1 = j ∨ i + 1 = j + 1) → i = j := by decide

lemma Ring6.mem_through {B : ZMod 6 → Finset V} {r : ZMod 6 → V} (h : Ring6 T B r) (i : ZMod 6) :
    B i ∈ through T (r i) ∧ B (i + 1) ∈ through T (r i) :=
  ⟨FlatBudget.mem_through.2 ⟨h.mem _, h.left i⟩, FlatBudget.mem_through.2 ⟨h.mem _, h.right i⟩⟩

lemma Ring6.through_eq (hF : Flat T) {B : ZMod 6 → Finset V} {r : ZMod 6 → V} (h : Ring6 T B r) (i : ZMod 6) :
    through T (r i) = {B i, B (i + 1)} := by
  obtain ⟨h1, h2⟩ := h.mem_through i
  have ne : B i ≠ B (i + 1) := h.inj.ne (z1 i)
  refine (Finset.eq_of_subset_of_card_le (fun s hs => ?_) ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl <;> assumption
  · rw [Finset.card_pair ne]; exact hF _

lemma Ring6.shared (hF : Flat T) {B : ZMod 6 → Finset V} {r : ZMod 6 → V} (h : Ring6 T B r) (i : ZMod 6) : Shared T (r i) := by
  have ne : B i ≠ B (i + 1) := h.inj.ne (z1 i)
  exact shared_iff.2 (by rw [h.through_eq hF i, Finset.card_pair ne])

lemma Ring6.inj_r (hF : Flat T) {B : ZMod 6 → Finset V} {r : ZMod 6 → V} (h : Ring6 T B r) : Function.Injective r := by
  intro i j e
  have e1 := h.through_eq hF i
  rw [e, h.through_eq hF j] at e1
  have a : B i ∈ ({B j, B (j + 1)} : Finset _) := by rw [e1]; simp
  have b : B (i + 1) ∈ ({B j, B (j + 1)} : Finset _) := by rw [e1]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, h.inj.eq_iff] at a b
  exact z4 i j a b

lemma Ring6.turn_eq (hx : Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) {B : ZMod 6 → Finset V} {r : ZMod 6 → V}
    (h : Ring6 T B r) (i : ZMod 6) : turn T x (r i) = Fd (x (r (i - 1))) (x (r (i + 1))) := by
  have ne : B i ≠ B (i + 1) := h.inj.ne (z1 i)
  obtain ⟨h1, h2⟩ := h.mem_through i
  refine SixCycles.turn_eq hx hT (by rw [h.through_eq hF i, Finset.card_pair ne]) ⟨B i, h1, B (i + 1), h2, ne, ?_, ?_, h.left _, ?_⟩
  · have := h.right (i - 1); rwa [sub_add_cancel] at this
  · exact (h.inj_r hF).ne (z2 i)
  · exact (h.inj_r hF).ne (z1 i).symm

/-- **One ring**: the six turns have the sum at least `0.920`. -/
theorem Ring6.turns (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) {B : ZMod 6 → Finset V} {r : ZMod 6 → V}
    (h : Ring6 T B r) : 0.92 ≤ ∑ i, turn T x (r i) := by
  have inj := h.inj_r hF
  have hex := hexagon (fun i => x (r i)) (fun i => hx.ne_zero _)
    (fun i => hx.orth _ _ ((hT _ (h.mem (i + 1))).isClique (h.right i) (h.left (i + 1)) (inj.ne (z1 i))))
    (fun i => hx.not_parallel _ _ (inj.ne (z3 i).symm))
  refine hex.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  exact (h.turn_eq (pos_of hx) hT hF i).symm

variable [Fintype V]

/-- The costs: `U′` on the set `S`. -/
noncomputable def costs (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (a b : V → ℕ) (S : Set V) (v : V) : ℝ :=
  if v ∈ S then uprime (a v) (b v) (ex G T v) (turn T x v) else uplus (a v) (b v) (ex G T v)

omit [Fintype V] in
lemma uplus_small {a b m : ℕ} (ha : a ≤ 2) (hb : b ≤ a) :
    (uplus a b m : ℝ) + (if a = 1 ∧ b = 1 ∧ m ≠ 1 then 79420 else 0) ≤ 155524 * (m + a + b) + 79420 * (2 - a) := by
  have := centre_one (m := m) ha hb
  rcases small_or m with rfl | rfl | rfl | rfl | h
  all_goals
    try rw [uplus_big h]
    interval_cases a <;> interval_cases b <;> norm_num [uplus, uu] <;> (try split_ifs) <;> try linarith

/-- What one centre saves. -/
lemma slack_ge {a b : V → ℕ} {S : Set V} {v : V} (h1 : a v ≤ 2) (h2 : b v ≤ a v) (el : v ∈ S → Elig (a v) (b v) (ex G T v)) {l : ℝ}
    (hl : l ≤ a v + b v) (hS : v ∉ S → l = 0) :
    60000 * (turn T x v * l) + (if a v = 1 ∧ b v = 1 ∧ ex G T v ≠ 1 then 79420 else 0) ≤ slack G T a b (costs G T x a b S) v := by
  obtain ⟨f0, f1⟩ := turn_mem (T := T) (x := x) v
  unfold slack costs
  by_cases h : v ∈ S
  · rw [ite_eq_left h]
    have el := el h
    generalize turn T x v = F at *
    generalize a v = i at *
    generalize b v = j at *
    generalize ex G T v = m at *
    have := mul_le_mul_of_nonneg_left hl f0
    unfold uprime
    rcases el with rfl | ⟨rfl, rfl, hm⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; push_cast at *; linarith
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl <;> norm_num at * <;> linarith
  · rw [ite_eq_right h, hS h]
    have := uplus_small (m := ex G T v) h1 h2
    linarith

theorem six_cycle_rule : SixCycleRule := by
  intro V _ x G T hx hT hF unc hp a b hab ι _ c B r c0 hB el load
  set S : Set V := {v | ∃ k, v ∈ Set.range (r k)} with hS
  have cS : CentreCosts G T x a b (costs G T x a b S) := by
    intro v sv
    unfold costs
    by_cases h : v ∈ S
    · obtain ⟨k, i, rfl⟩ := h
      right; rw [ite_eq_left (show r k i ∈ S from ⟨k, i, rfl⟩)]; exact ⟨el k i, rfl⟩
    · left; rw [ite_eq_right h]
  have B1 := bounds hx hT hab cS hF unc hp
  have low : 55200 * ∑ k, c k + 79420 * ((Finset.univ.filter fun v => OfType T v 1 1 ∧ ex G T v ≠ 1).card : ℝ) ≤
      ∑ v with Shared T v, slack G T a b (costs G T x a b S) v := by
    have one := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) =>
      slack_ge (G := G) (x := x) (S := S) (l := ∑ k with v ∈ Set.range (r k), c k) (type_le hT (hab v (Finset.mem_filter.1 hv).2).1).1
        (hab v (Finset.mem_filter.1 hv).2).2 (fun ⟨k, i, e⟩ => e ▸ el k i) (load v)
        (fun h => Finset.sum_eq_zero fun k hk => absurd ⟨k, (Finset.mem_filter.1 hk).2⟩ h)
    refine le_trans ?_ one
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add ?_ (le_of_eq ?_)
    · have e : ∑ v with Shared T v, turn T x v * ∑ k with v ∈ Set.range (r k), c k = ∑ k, c k * ∑ i, turn T x (r k i) := by
        have e1 : ∀ v, turn T x v * ∑ k with v ∈ Set.range (r k), c k = ∑ k, if v ∈ Set.range (r k) then c k * turn T x v else 0 := fun v => by
          rw [Finset.mul_sum, Finset.sum_filter]
          exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have im : (Finset.univ.filter (Shared T)).filter (fun v => v ∈ Set.range (r k)) = Finset.univ.image (r k) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Set.mem_range]
          exact ⟨fun h => h.2, fun ⟨i, e⟩ => ⟨e ▸ (hB k).shared hF i, i, e⟩⟩
        rw [im, Finset.sum_image fun i _ j _ e => (hB k).inj_r hF e]
      rw [e]
      have : ∑ k, c k * 0.92 ≤ ∑ k, c k * ∑ i, turn T x (r k i) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ((hB k).turns hx hT hF) (c0 k)
      rw [← Finset.sum_mul] at this
      linarith
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_filter]
      congr 3; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        have sv : Shared T v := by
          obtain ⟨s, t, st, e, -⟩ := h1; exact shared_iff.2 (by rw [e, Finset.card_pair st])
        obtain ⟨e1, e2⟩ := type_eq (hab v sv).1 (hab v sv).2 h1 le_rfl
        exact ⟨sv, e1, e2, h2⟩
      · rintro ⟨sv, e1, e2, h2⟩
        have := (hab v sv).1; rw [e1, e2] at this; exact ⟨this, h2⟩
  exact ⟨low.trans B1.1, (mul_le_mul_of_nonneg_left low (by norm_num)).trans B1.2⟩

end SixCycles
