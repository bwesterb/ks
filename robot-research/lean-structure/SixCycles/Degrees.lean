import SixCycles.Odd4
import SixCycles.Rule
import SinksCandidates.Table

/-!
# The degrees of the bases (046c, section 3)

`lv T k` are the bases with `k` centres.  With 30 rays and at most 15 extra pairs: one base with one centre, four with two, five with
three, room 2, and `M` is 3 or 4.  With 29 rays and at most 13 extra pairs: four bases with two centres and six with three.
-/

open scoped InnerProductSpace

namespace SixCycles

set_option linter.unusedSectionVars false

open Classical TriangleRules SharedOnce SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget
open ReflectedRepairs (OfType priv ex)

variable {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}

/-- The number of centres of a base. -/
noncomputable def dg {V : Type} (T : Finset (Finset V)) (A : Finset V) : ℕ := (sharedIn T A).card

/-- The bases with a centre. -/
noncomputable def NN {V : Type} (T : Finset (Finset V)) : Finset (Finset V) := T.filter fun A => dg T A ≠ 0

omit [Fintype V] in
lemma mem_NN {A : Finset V} : A ∈ NN T ↔ A ∈ T ∧ dg T A ≠ 0 := Finset.mem_filter

omit [Fintype V] in
lemma mem_sharedIn {A : Finset V} {v : V} : v ∈ sharedIn T A ↔ v ∈ A ∧ Shared T v := Finset.mem_filter

omit [Fintype V] in
lemma through_NN {v : V} (hv : Shared T v) {A : Finset V} (hA : A ∈ through T v) : A ∈ NN T := by
  obtain ⟨h1, h2⟩ := mem_through.1 hA
  exact mem_NN.2 ⟨h1, (Finset.card_pos.2 ⟨v, mem_sharedIn.2 ⟨h2, hv⟩⟩).ne'⟩

/-- **A centre and its two bases**, the one with more centres first. -/
lemma centre (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) {v : V} (hv : Shared T v) : ∃ s t, s ∈ T ∧ t ∈ T ∧ s ≠ t ∧ through T v = {s, t} ∧
    v ∈ s ∧ v ∈ t ∧ dg T t ≤ dg T s ∧ 1 ≤ dg T t ∧ dg T s ≤ 3 ∧ OfType T v (dg T s - 1) (dg T t - 1) ∧ most T v = dg T s - 1 := by
  obtain ⟨a, b, h, h'⟩ := ReflectedRepairs.exists_type hF hv
  have m := most_eq h h'
  obtain ⟨s, t, hst, e, es, et⟩ := h
  have hs : s ∈ through T v := by rw [e]; simp
  have ht : t ∈ through T v := by rw [e]; simp
  obtain ⟨sT, vs⟩ := mem_through.1 hs
  obtain ⟨tT, vt⟩ := mem_through.1 ht
  have p1 : 0 < dg T s := Finset.card_pos.2 ⟨v, mem_sharedIn.2 ⟨vs, hv⟩⟩
  have p2 : 0 < dg T t := Finset.card_pos.2 ⟨v, mem_sharedIn.2 ⟨vt, hv⟩⟩
  have es' : dg T s - 1 = a := (card_mt hs hv).symm.trans es
  have et' : dg T t - 1 = b := (card_mt ht hv).symm.trans et
  exact ⟨s, t, sT, tT, hst, e, vs, vt, by omega, p2, card_sharedIn_le hT sT, ⟨s, t, hst, e, by rw [es, es'], by rw [et, et']⟩, by rw [m, es']⟩

section
variable (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T)
include hx hT hF

omit hx hT hF in
/-- The centres outside some bases. -/
lemma inner_out (R : Finset (Finset V)) : (inner T (NN T \ R)).card + (Finset.univ.filter fun v => Shared T v ∧ ∃ A ∈ R, A ∈ T ∧ v ∈ A).card = numShared T := by
  have e1 : inner T (NN T \ R) = (Finset.univ.filter (Shared T)).filter fun v => ¬∃ A ∈ R, A ∈ T ∧ v ∈ A := by
    ext v
    simp only [mem_inner, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun sv => ⟨?_, fun h A hA => ?_⟩
    · rintro h ⟨A, hA, AT, vA⟩
      exact (Finset.mem_sdiff.1 (h (mem_through.2 ⟨AT, vA⟩))).2 hA
    · exact Finset.mem_sdiff.2 ⟨through_NN sv hA, fun h' => h ⟨A, h', mem_through.1 hA⟩⟩
  have e2 : (Finset.univ.filter fun v => Shared T v ∧ ∃ A ∈ R, A ∈ T ∧ v ∈ A) = (Finset.univ.filter (Shared T)).filter fun v => ∃ A ∈ R, A ∈ T ∧ v ∈ A := by
    rw [Finset.filter_filter]
  rw [e1, e2, add_comm]
  exact Finset.card_filter_add_card_filter_not _

omit hx hT hF in
/-- Without one base. -/
lemma without_one {A : Finset V} (hA : A ∈ T) : (inner T (NN T \ {A})).card + dg T A = numShared T := by
  have e : (Finset.univ.filter fun v => Shared T v ∧ ∃ B ∈ ({A} : Finset (Finset V)), B ∈ T ∧ v ∈ B) = sharedIn T A := by
    ext v
    simp only [mem_sharedIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left]; tauto
  have i := inner_out (T := T) {A}
  rw [e] at i; exact i

/-- Without two bases that have a common centre. -/
lemma without_two {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (AB : A ≠ B) {v : V} (vA : v ∈ A) (vB : v ∈ B) :
    (inner T (NN T \ {A, B})).card + dg T A + dg T B = numShared T + 1 := by
  have i := inner_out (T := T) {A, B}
  have u := Finset.card_union_add_card_inter (sharedIn T A) (sharedIn T B)
  have e1 : (Finset.univ.filter fun v => Shared T v ∧ ∃ C ∈ ({A, B} : Finset (Finset V)), C ∈ T ∧ v ∈ C) = sharedIn T A ∪ sharedIn T B := by
    ext v; simp only [mem_sharedIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      exists_eq_or_imp, exists_eq_left]; tauto
  have sv : Shared T v := ⟨A, hA, B, hB, AB, vA, vB⟩
  have e2 : sharedIn T A ∩ sharedIn T B = {v} := by
    ext w; simp only [Finset.mem_inter, mem_sharedIn, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, -⟩, h2, -⟩
      by_contra n
      exact AB (OddCycles.share_two hx hT hA hB (Ne.symm n) vA h1 vB h2 |> fun h => h)
    · rintro rfl; exact ⟨⟨vA, sv⟩, vB, sv⟩
  rw [e1] at i; rw [e2, Finset.card_singleton] at u
  unfold dg; omega

omit hx hF in
lemma card_NN : (NN T).card = (lv T 1).card + (lv T 2).card + (lv T 3).card := by
  have := sum_lv hT fun k => if k ≠ 0 then 1 else 0
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] at this
  refine Eq.trans ?_ (this.trans (by norm_num))
  rfl

/-- Two more inequalities for the room. -/
lemma room_more : room T + 6 * (lv T 3).card ≤ 2 * numShared T + 2 * (inner T (lv T 3)).card ∧
    ((∀ v, Shared T v → most T v ≠ 0) → room T + 3 * (lv T 3).card ≤ numShared T + (inner T (lv T 3)).card) := by
  have c5 : _ = 6 * (lv T 3).card := (sum_ends hT fun k => if k = 3 then 2 else 0).trans (by norm_num; ring)
  have c6 : _ = 3 * (lv T 3).card := (sum_ends hT fun k => if k = 3 then 1 else 0).trans (by norm_num)
  have ew : ∑ v with Shared T v, 1 = numShared T := by rw [Finset.sum_const, smul_eq_mul, mul_one]; rfl
  have cin : (inner T (lv T 3)).card = ∑ v with Shared T v, if v ∈ inner T (lv T 3) then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨(mem_inner.1 h).1, h⟩, fun h => h.2⟩
  have key : ∀ v ∈ Finset.univ.filter (Shared T), ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i ≤ 3 ∧ j ≤ i ∧ most T v = i - 1 ∧
      (∀ f : ℕ → ℕ, ∑ A ∈ through T v, f (sharedIn T A).card = f i + f j) ∧ (i = 3 → j = 3 → v ∈ inner T (lv T 3)) := by
    intro v hv
    have sv := (Finset.mem_filter.1 hv).2
    obtain ⟨s, t, sT, tT, st, e, vs, vt, h1, h2, h3, -, m⟩ := centre hT hF sv
    refine ⟨dg T s, dg T t, by omega, h2, h3, h1, m, fun f => by rw [e, Finset.sum_pair st]; rfl, fun g1 g2 => mem_inner.2 ⟨sv, fun A hA => ?_⟩⟩
    rw [e] at hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact Finset.mem_filter.2 ⟨sT, g1⟩
    · exact Finset.mem_filter.2 ⟨tT, g2⟩
  constructor
  · have d : ∑ v with Shared T v, ((2 - most T v) + ∑ A ∈ through T v, if (sharedIn T A).card = 3 then 2 else 0) ≤
        ∑ v with Shared T v, (2 * 1 + 2 * if v ∈ inner T (lv T 3) then 1 else 0) := Finset.sum_le_sum fun v hv => by
      obtain ⟨i, j, h1, h2, h3, h4, h5, f, g⟩ := key v hv
      rw [f fun k => if k = 3 then 2 else 0, h5]
      by_cases c : v ∈ inner T (lv T 3)
      · rw [ite_eq_left c]; split_ifs <;> omega
      · have : ¬(i = 3 ∧ j = 3) := fun h => c (g h.1 h.2)
        rw [ite_eq_right c]; split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, c5, ← Finset.mul_sum, ← Finset.mul_sum, ew, ← cin] at d
    exact d
  · intro no
    have d : ∑ v with Shared T v, ((2 - most T v) + ∑ A ∈ through T v, if (sharedIn T A).card = 3 then 1 else 0) ≤
        ∑ v with Shared T v, (1 + if v ∈ inner T (lv T 3) then 1 else 0) := Finset.sum_le_sum fun v hv => by
      obtain ⟨i, j, h1, h2, h3, h4, h5, f, g⟩ := key v hv
      have := no v (Finset.mem_filter.1 hv).2
      rw [f fun k => if k = 3 then 1 else 0, h5]
      by_cases c : v ∈ inner T (lv T 3)
      · rw [ite_eq_left c]; split_ifs <;> omega
      · have : ¬(i = 3 ∧ j = 3) := fun h => c (g h.1 h.2)
        rw [ite_eq_right c]; split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, c6, ew, ← cin] at d
    exact d

lemma cap_inner {S : Finset (Finset V)} (hS : S ⊆ T) (h : S.card ≤ 9) : (inner T S).card ≤ cap S.card := by
  obtain ⟨h1, h2, h3⟩ := few_centres x T S hx hT hF hS
  exact cap_of h h1 h2 h3

omit hx hT hF in
lemma NN_sub : NN T ⊆ T := Finset.filter_subset _ _

omit hx hT hF in
lemma card_out {R : Finset (Finset V)} (h : R ⊆ NN T) : (NN T \ R).card + R.card = (NN T).card := Finset.card_sdiff_add_card_eq_card h

/-- **13 centres and at least four loose bases**: four bases with two centres, six with three; each centre has a base with three. -/
theorem shape29 (h14 : T.card = 14) (h13 : numShared T = 13) (h4 : 4 ≤ (T.filter fun t => (sharedIn T t).card = 0).card) :
    (lv T 1).card = 0 ∧ (lv T 2).card = 4 ∧ (lv T 3).card = 6 ∧ (NN T).card = 10 ∧ ∀ v, Shared T v → most T v = 2 := by
  obtain ⟨k1, -, k3, -, -, -⟩ := counts hT hF
  have c := card_NN hT
  have k0 : 4 ≤ (lv T 0).card := h4
  have i0 := inner_out (T := T) ∅
  rw [Finset.sdiff_empty] at i0
  have z : (Finset.univ.filter fun v => Shared T v ∧ ∃ A ∈ (∅ : Finset (Finset V)), A ∈ T ∧ v ∈ A).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro v - ⟨-, A, hA, -⟩; exact absurd hA (Finset.notMem_empty _)
  have c10 : (NN T).card = 10 := by
    refine le_antisymm (by omega) (not_lt.1 fun h => ?_)
    have := cap_inner hx hT hF NN_sub (show (NN T).card ≤ 9 by omega)
    have m : ∀ n ≤ 9, cap n ≤ 11 := by decide
    have := m (NN T).card (by omega)
    omega
  have a0 : (lv T 1).card = 0 := by
    by_contra h
    obtain ⟨A, hA⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
    obtain ⟨AT, A1⟩ := Finset.mem_filter.1 hA
    have dA : dg T A = 1 := A1
    have w := without_one AT
    have AN : A ∈ NN T := mem_NN.2 ⟨AT, by omega⟩
    have co := card_out (Finset.singleton_subset_iff.2 AN)
    rw [Finset.card_singleton] at co
    exact no_nine hx hT hF (Finset.sdiff_subset.trans NN_sub) (by omega) (by omega : (inner T (NN T \ {A})).card = 12)
  refine ⟨a0, by omega, by omega, c10, fun v hv => ?_⟩
  obtain ⟨s, t, sT, tT, st, e, vs, vt, h1, h2, h3, -, m⟩ := centre hT hF hv
  have no1 : ∀ A ∈ T, dg T A ≠ 1 := fun A hA h => by
    have : A ∈ lv T 1 := Finset.mem_filter.2 ⟨hA, h⟩
    rw [Finset.card_eq_zero.1 a0] at this; exact absurd this (Finset.notMem_empty _)
  by_contra hc
  have := no1 t tT
  have d1 : dg T s = 2 := by omega
  have d2 : dg T t = 2 := by omega
  have w := without_two hx hT hF sT tT st vs vt
  have co := card_out (T := T) (R := {s, t}) (by
    intro A hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl <;> exact mem_NN.2 ⟨by assumption, by omega⟩)
  rw [Finset.card_pair st] at co
  exact no_eight hx hT hF (Finset.sdiff_subset.trans NN_sub) (by omega) (by omega : (inner T (NN T \ {s, t})).card = 10)

end

/-! ### The arithmetic -/

set_option maxHeartbeats 4000000 in
/-- 30 rays. -/
lemma arith30 {a b c e₃ i L M o B : ℤ} (hB : B ≤ 15) (h1 : 0 ≤ 453048 * B - 142000 * 18 - 71000 * M + 311048 * (b + 3 * c) + 79420 * L - 10 ^ 7)
    (h2 : 0 ≤ 9686500 * B - 2414000 * 18 + 1373314 * M + 17 * (311048 * (b + 3 * c) + 79420 * L) + 16 * 122963 * (b + 3 * c) + 25 * 46429 * o - 25 * 10 ^ 7)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (h3 : 24 = a + 2 * b + 3 * c) (l1 : L ≤ a + b) (l2 : L + 6 * c ≤ 24 + 2 * e₃) (l4 : 2 * L + 6 * c ≤ 24 + 2 * e₃ + a)
    (l3 : 12 ≤ i + a) (c3 : c ≤ 9 → e₃ ≤ cap c.toNat) (c23 : b + c ≤ 9 → i ≤ cap (b + c).toNat) (ho : o ≤ 4) :
    a = 1 ∧ b = 4 ∧ c = 5 ∧ L = 2 ∧ 3 ≤ M ∧ M ≤ 4 := by
  have c9 : c ≤ 8 := by omega
  have b9 : b ≤ 12 := by omega
  interval_cases c <;> interval_cases b <;>
    simp only [cap, Int.toNat, Int.reduceAdd, Int.reduceLE, forall_const, false_implies, zero_add, add_zero] at c3 c23 <;> omega

set_option maxHeartbeats 4000000 in
/-- 29 rays. -/
lemma arith29 {a b c e₃ i L M o B : ℤ} (hB : B ≤ 13) (h1 : 0 ≤ 453048 * B - 142000 * 16 - 71000 * M + 311048 * (b + 3 * c) + 79420 * L - 10 ^ 7)
    (h2 : 0 ≤ 9686500 * B - 2414000 * 16 + 1373314 * M + 17 * (311048 * (b + 3 * c) + 79420 * L) + 16 * 122963 * (b + 3 * c) + 25 * 46429 * o - 25 * 10 ^ 7)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (h3 : 26 = a + 2 * b + 3 * c) (l1 : L ≤ a + b) (l2 : L + 6 * c ≤ 26 + 2 * e₃) (l4 : 2 * L + 6 * c ≤ 26 + 2 * e₃ + a)
    (l3 : 13 ≤ i + a) (c3 : c ≤ 9 → e₃ ≤ cap c.toNat) (c23 : b + c ≤ 9 → i ≤ cap (b + c).toNat) (o1 : a ≠ 0 → o ≤ 4) (o2 : o ≤ 8) :
    (a = 0 ∧ b = 4 ∧ c = 6) ∨ (a = 2 ∧ b = 3 ∧ c = 6 ∧ L = 2) := by
  have c9 : c ≤ 8 := by omega
  have b9 : b ≤ 13 := by omega
  interval_cases c <;> interval_cases b <;>
    simp only [cap, Int.toNat, Int.reduceAdd, Int.reduceLE, forall_const, false_implies, zero_add, add_zero] at c3 c23 <;> omega

end SixCycles
