import FlatBudget.Cover

/-!
# The budget for flat systems (math-model 013)

In units of `10⁻⁷`, `A = 155524`, `C = 39710`: a private ray with `m` extra neighbours costs at most
`mA` (`cost_private`), a shared one with `z` shared mates at most `(m + z) A + (4 - z) C`
(`cost_shared`).  The sum of the costs is at least 1; `∑ m = 2E`, `∑ z = 2W`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace FlatBudget

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)
open TakeOver PatternRule

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-! ### Counting -/

/-- The number of shared mates of `v`, over all its bases. -/
noncomputable def Z (T : Finset (Finset V)) (v : V) : ℕ := ∑ s ∈ through T v, (mt T s v).card

omit [Fintype V] in
lemma covered_iff {v : V} : Covered T v ↔ 1 ≤ (through T v).card := by
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  exact ⟨fun ⟨t, h, h'⟩ => ⟨t, mem_through.2 ⟨h, h'⟩⟩, fun ⟨t, h⟩ => ⟨t, mem_through.1 h⟩⟩

omit [Fintype V] in
lemma shared_iff {v : V} : Shared T v ↔ 2 ≤ (through T v).card := by
  rw [Nat.succ_le_iff, Finset.one_lt_card]
  constructor
  · rintro ⟨s, hs, t, ht, h, h1, h2⟩
    exact ⟨s, mem_through.2 ⟨hs, h1⟩, t, mem_through.2 ⟨ht, h2⟩, h⟩
  · rintro ⟨s, hs, t, ht, h⟩
    exact ⟨s, (mem_through.1 hs).1, t, (mem_through.1 ht).1, h, (mem_through.1 hs).2, (mem_through.1 ht).2⟩

omit [Fintype V] in
lemma card_mt {s : Finset V} {v : V} (hs : s ∈ through T v) (hv : Shared T v) :
    (mt T s v).card = (sharedIn T s).card - 1 := by
  unfold mt
  exact Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨(mem_through.1 hs).2, hv⟩)

omit [Fintype V] in
lemma card_sharedIn_le (hT : ∀ t ∈ T, G.IsNClique 3 t) {s : Finset V} (hs : s ∈ T) :
    (sharedIn T s).card ≤ 3 := by
  rw [← (hT s hs).card_eq]; exact Finset.card_filter_le _ _

/-- Sums over the rays of the bases of a ray, and over the bases of their rays. -/
lemma sum_swap {M : Type*} [AddCommMonoid M] (P : V → Prop) (f : V → Finset V → M) :
    ∑ v with P v, ∑ s ∈ through T v, f v s = ∑ s ∈ T, ∑ v ∈ s with P v, f v s := by
  refine Finset.sum_comm' fun v s => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_through]
  tauto

lemma sum_through (hT : ∀ t ∈ T, G.IsNClique 3 t) : ∑ v, (through T v).card = 3 * T.card := by
  have := sum_swap (T := T) (fun _ => True) fun _ _ => (1:ℕ)
  simp only [Finset.filter_true, Finset.sum_const, smul_eq_mul, mul_one] at this
  rw [this, Finset.sum_congr rfl fun t ht => (hT t ht).card_eq, Finset.sum_const, smul_eq_mul, mul_comm]

lemma sum_sharedIn (hF : ∀ v, (through T v).card ≤ 2) :
    ∑ s ∈ T, (sharedIn T s).card = 2 * numShared T := by
  have := sum_swap (T := T) (Shared T) fun _ _ => (1:ℕ)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
  rw [show ∑ s ∈ T, (sharedIn T s).card = _ from this.symm, numShared, mul_comm, ← smul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_congr rfl fun v hv =>
    le_antisymm (hF v) (shared_iff.1 (Finset.mem_filter.1 hv).2)

lemma sum_Z : ∑ v with Shared T v, Z T v = 2 * numPairs T := by
  unfold Z numPairs
  rw [sum_swap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have : ∀ v ∈ s.filter (Shared T), (mt T s v).card = (sharedIn T s).card - 1 := fun v hv =>
    card_mt (mem_through.2 ⟨hs, (Finset.mem_filter.1 hv).1⟩) (Finset.mem_filter.1 hv).2
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  show (sharedIn T s).card * ((sharedIn T s).card - 1) = _
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]

lemma sum_ext : ∑ v with Covered T v, (ext G T v).card = 2 * numExtra G T := by
  rw [numExtra, ← SimpleGraph.sum_degrees_eq_twice_card_edges, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e : (ext G T v).card = (extraGraph G T).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext u; simp [ext]
  split_ifs with h
  · exact e
  · rw [← e]; symm
    exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun u hu => h (mem_ext.1 hu).2.1)

/-- Rays in bases plus shared rays = `3T`. -/
lemma card_union (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : ∀ v, (through T v).card ≤ 2) :
    (T.biUnion id).card + numShared T = 3 * T.card := by
  have e : T.biUnion id = Finset.univ.filter (Covered T) := by
    ext v; simp [Covered]
  rw [← sum_through hT, e, numShared, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := hF v
  simp only [covered_iff, shared_iff]
  split_ifs <;> omega

/-! ### The cost of a ray -/

/-- A private ray: `A` for each extra neighbour. -/
theorem cost_private (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    {v : V} (hv : (through T v).card = 1) :
    dir.real (Lo G T x v) ≤ 155524 / 10 ^ 7 * (ext G T v).card := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hv
  refine (lo_deg hx hT v).trans_eq ?_
  rw [ht, Finset.sum_singleton, deg_eq hT hL (by rw [ht]; simp), ht]
  simp

/-- **A shared ray in two bases**, `m` extra neighbours and `z` shared mates: `(m+z) A + (4-z) C`. -/
theorem cost_shared (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    {v : V} (hv : (through T v).card = 2) :
    dir.real (Lo G T x v) ≤
      155524 / 10 ^ 7 * ((ext G T v).card + Z T v) + 39710 / 10 ^ 7 * (4 - Z T v) := by
  have hs := shared_iff.2 hv.ge
  have a1 := lo_all hT hL v (x := x)
  have a2 := lo_split hx hT hL v
  have c := card_blk (G := G) hL (Finset.Subset.refl (through T v))
  have adjb : ∀ u ∈ blk G T v (through T v), G.Adj v u := fun u hu => adj_blk hT subset_rfl hu
  have adje : ∀ u ∈ ext G T v, G.Adj v u := fun u hu => (mem_ext.1 hu).1.1
  change (blk G T v (through T v)).card = _ + Z T v at c
  have z4 : Z T v ≤ 4 := by
    refine (Finset.sum_le_card_nsmul _ _ 2 fun s h => ?_).trans (by rw [hv]; norm_num)
    rw [card_mt h hs]; have := card_sharedIn_le hT (mem_through.1 h).1; omega
  have e : ∑ t ∈ through T v, ∑ s ∈ (through T v).erase t, ((mt T s v).card : ℝ) = Z T v := by
    obtain ⟨s, t, hst, h⟩ := Finset.card_eq_two.1 hv
    unfold Z
    rw [h, Finset.sum_pair hst, Finset.sum_pair hst]
    have e1 : ({s, t} : Finset (Finset V)).erase s = {t} := by
      ext a; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2 | h2⟩ <;> tauto
      · rintro rfl; exact ⟨hst.symm, Or.inr rfl⟩
    have e2 : ({s, t} : Finset (Finset V)).erase t = {s} := by
      ext a; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2 | h2⟩ <;> tauto
      · rintro rfl; exact ⟨hst, Or.inl rfl⟩
    rw [e1, e2, Finset.sum_singleton, Finset.sum_singleton]; push_cast; ring
  rw [e] at a2
  have z4' : (Z T v : ℝ) ≤ 4 := by exact_mod_cast z4
  rcases le_or_gt 4 (blk G T v (through T v)).card with h4 | h4
  · have := lf_two_many hx (cl hT) adjb hv h4
    rw [c] at this; push_cast at this; linarith
  generalize hm : (ext G T v).card = m at *
  generalize Z T v = z at *
  rcases Nat.eq_zero_or_pos m with rfl | m0
  · rw [Finset.card_eq_zero.1 hm, lf_empty, measureReal_empty] at a2
    push_cast; linarith
  by_cases h1 : m = 1 ∧ z ≤ 2
  · obtain ⟨rfl, z2⟩ := h1
    have := lf_two_one hx (cl hT) adje hv hm
    have z2' : (z : ℝ) ≤ 2 := by exact_mod_cast z2
    push_cast; linarith
  have : m = 2 ∧ z = 0 ∨ m = 2 ∧ z = 1 ∨ m = 3 ∧ z = 0 := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := lf_two_two hx (cl hT) adjb hv (by omega); norm_num at *; linarith
  · have := lf_two_three hx (cl hT) adjb hv (by omega); norm_num at *; linarith
  · have := lf_two_three hx (cl hT) adjb hv (by omega); norm_num at *; linarith

/-! ### The budget -/

/-- **math-model 013.** -/
theorem budget : BudgetTheorem := by
  intro V _ x G T hx hT hL hF hG
  have h := cover hx hT hG
  have key : ∀ v ∈ Finset.univ.filter (Covered T), dir.real (Lo G T x v) ≤
      155524 / 10 ^ 7 * (ext G T v).card + if Shared T v then
        155524 / 10 ^ 7 * (Z T v : ℝ) + 39710 / 10 ^ 7 * (4 - Z T v) else 0 := by
    intro v hv
    have h1 := covered_iff.1 (Finset.mem_filter.1 hv).2
    have h2 := hF v
    split_ifs with hs
    · have := cost_shared hx hT hL (le_antisymm h2 (shared_iff.1 hs)); linarith
    · rw [shared_iff] at hs
      have := cost_private hx hT hL (x := x) (v := v) (by omega); linarith
  have h2 := h.trans (Finset.sum_le_sum key)
  have sub : (Finset.univ.filter (Covered T)).filter (Shared T) = Finset.univ.filter (Shared T) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hs => covered_iff.2 (by have := shared_iff.1 hs; omega)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, sub, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  have s1 : (∑ v with Covered T v, ((ext G T v).card : ℝ)) = 2 * numExtra G T := by
    exact_mod_cast sum_ext (G := G) (T := T)
  have s2 : (∑ v with Shared T v, (Z T v : ℝ)) = 2 * numPairs T := by
    exact_mod_cast sum_Z (T := T)
  rw [s1, s2] at h2
  have : (10 ^ 7 : ℝ) ≤ 311048 * numExtra G T + 231628 * numPairs T + 158840 * numShared T := by
    unfold numShared; linarith
  exact_mod_cast this

/-- `W = 2w - T + (loose bases) + (bases with three shared rays)`. -/
theorem numPairs_eq (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) :
    numPairs T + T.card = 2 * numShared T + {t ∈ T | (sharedIn T t).card = 0}.card +
      {t ∈ T | (sharedIn T t).card = 3}.card := by
  rw [← sum_sharedIn hF, numPairs, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have := card_sharedIn_le hT ht
  interval_cases (sharedIn T t).card <;> simp [Nat.choose]

theorem table : TableTheorem := by
  intro V _ x G T hx hT hF hG
  have b := budget x G T (pos_of hx) hT (linear_of_embedding hx hT) hF hG
  have c := card_union hT hF
  have e := numPairs_eq hT hF
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;>
    rw [h1, h2] at c <;> rw [h2] at e <;> (repeat' refine And.intro ?_ ?_) <;> (try intro _) <;> omega

end FlatBudget
