import EvenBases.Statement
import SevenAndThree.Shapes

/-!
# The star of a ray in a family of bases (057zzam, section 1)

`T` is any family of different bases of real unit rays.  `mates T v`: the other rays of the bases through `v`; `outer T v`: the bases that contain a mate of `v` but not `v`; `ends T v`: their other
rays.  `card_mates`, `card_outer`, `card_ends`: the numbers; `sum_ends`: the squared dots with `v` add up to one in each outer base; `tight`: the sum over all bases.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays NoSquare third same noSquare)

namespace EvenBases

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

/-- Unit vectors on different lines, and a family of bases. -/
structure Unit (x : V → E) (T : Finset (Finset V)) : Prop where
  one : ∀ v, ‖x v‖ = 1
  lines : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  base : ∀ t ∈ T, (orthGraph x).IsNClique 3 t

/-- The same rays with unit vectors. -/
theorem exists_unit (hx : RealRays x) : ∃ y : V → E, (∀ v, ‖y v‖ = 1) ∧ RealRays y ∧ orthGraph y = orthGraph x := by
  have n : ∀ v, ‖x v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (hx.1 v)
  refine ⟨fun v => ‖x v‖⁻¹ • x v, fun v => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (n v)], ⟨fun v => smul_ne_zero (inv_ne_zero (n v)) (hx.1 v), fun v w vw r e => hx.2 v w vw (‖x w‖ * (r * ‖x v‖⁻¹)) ?_⟩, ?_⟩
  · have := congrArg (fun z => ‖x w‖ • z) e
    simpa only [smul_inv_smul₀ (n w), smul_smul] using this
  · ext v w
    change v ≠ w ∧ _ ↔ v ≠ w ∧ _
    rw [real_inner_smul_left, real_inner_smul_right]
    simp [n]

/-- The other rays of the bases through `v`. -/
def mates (T : Finset (Finset V)) (v : V) : Finset V := (T.filter fun t => v ∈ t).biUnion fun t => t.erase v
/-- The bases that contain a mate of `v` but not `v`. -/
def outer (T : Finset (Finset V)) (v : V) : Finset (Finset V) := T.filter fun t => v ∉ t ∧ ∃ y ∈ t, y ∈ mates T v
/-- The other rays of the outer bases. -/
def ends (T : Finset (Finset V)) (v : V) : Finset V := (outer T v).biUnion fun t => t \ mates T v

theorem mem_mates {v y : V} : y ∈ mates T v ↔ ∃ t ∈ T, v ∈ t ∧ y ∈ t ∧ y ≠ v := by
  simp only [mates, mem_biUnion, mem_filter, mem_erase]; tauto

theorem mem_used {v : V} : v ∈ used T ↔ ∃ t ∈ T, v ∈ t := by simp [used]

theorem mult_pos {v : V} : v ∈ used T ↔ mult T v ≠ 0 := by
  rw [mem_used, mult, Ne, card_eq_zero, filter_eq_empty_iff]; push Not; rfl

namespace Unit
variable (h : Unit x T)
include h

theorem ne_zero (v : V) : x v ≠ 0 := fun e => by have := h.one v; rw [e, norm_zero] at this; exact zero_ne_one this
theorem sq : NoSquare (orthGraph x) := noSquare h.ne_zero h.lines

theorem adj {t : Finset V} (ht : t ∈ T) {v w : V} (hv : v ∈ t) (hw : w ∈ t) (vw : v ≠ w) : (orthGraph x).Adj v w := (h.base t ht).isClique hv hw vw

theorem eq_of {t t' : Finset V} (ht : t ∈ T) (ht' : t' ∈ T) {v w : V} (vw : v ≠ w) (h1 : v ∈ t) (h2 : w ∈ t) (h3 : v ∈ t') (h4 : w ∈ t') : t = t' := same h.sq (h.base t ht) (h.base t' ht') vw h1 h2 h3 h4

theorem adj_mate {v y : V} (hy : y ∈ mates T v) : (orthGraph x).Adj v y := by
  obtain ⟨t, ht, h1, h2, ne⟩ := mem_mates.1 hy; exact h.adj ht h1 h2 ne.symm

theorem card_mates (v : V) : (mates T v).card = 2 * mult T v := by
  rw [mates, card_biUnion]
  · rw [sum_congr rfl fun t ht => (by rw [card_erase_of_mem (mem_filter.1 ht).2, (h.base t (mem_filter.1 ht).1).card_eq] : (t.erase v).card = 2), sum_const, smul_eq_mul, mul_comm]; rfl
  · intro t ht t' ht' ne
    rw [mem_coe, mem_filter] at ht ht'
    refine disjoint_left.2 fun w hw hw' => ne ?_
    rw [mem_erase] at hw hw'
    exact h.eq_of ht.1 ht'.1 hw.1 hw.2 ht.2 hw'.2 ht'.2

/-- An outer base contains one mate. -/
theorem one_mate {v : V} {t : Finset V} (ht : t ∈ T) (hv : v ∉ t) {y y' : V} (hy : y ∈ t) (hy' : y' ∈ t) (m : y ∈ mates T v) (m' : y' ∈ mates T v) : y = y' := by
  by_contra ne
  obtain ⟨s, hs, h1, h2, h3⟩ := mem_mates.1 m
  have a : y' ∈ s := third h.sq (h.base s hs) h1 h2 h3.symm (h.adj_mate m') (h.adj ht hy hy' ne)
  exact hv (h.eq_of hs ht ne h2 a hy hy' ▸ h1)

theorem outer_split {v : V} {t : Finset V} (ht : t ∈ outer T v) : ∃ y, y ∈ mates T v ∧ y ∈ t ∧ t \ mates T v = t.erase y := by
  obtain ⟨h1, h2, y, hy, m⟩ := mem_filter.1 ht
  refine ⟨y, m, hy, ?_⟩
  ext z; rw [mem_sdiff, mem_erase]
  exact ⟨fun ⟨a, b⟩ => ⟨fun e => b (e ▸ m), a⟩, fun ⟨a, b⟩ => ⟨b, fun c => a (h.one_mate h1 h2 b hy c m)⟩⟩

theorem card_outer (v : V) : (outer T v).card = ∑ y ∈ mates T v, (mult T y - 1) := by
  have e : outer T v = (mates T v).biUnion fun y => T.filter fun t => y ∈ t ∧ v ∉ t := by
    ext t; simp only [outer, mem_filter, mem_biUnion]; tauto
  rw [e, card_biUnion]
  · refine sum_congr rfl fun y hy => ?_
    obtain ⟨s, hs, h1, h2, h3⟩ := mem_mates.1 hy
    have : (T.filter fun t => y ∈ t ∧ v ∉ t) = (T.filter fun t => y ∈ t).erase s := by
      ext t; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨a, b, c⟩ => ⟨fun e => c (e ▸ h1), a, b⟩, fun ⟨a, b, c⟩ => ⟨b, c, fun d => a (h.eq_of b hs h3 c d h2 h1)⟩⟩
    rw [this, card_erase_of_mem (mem_filter.2 ⟨hs, h2⟩)]; rfl
  · intro y hy y' hy' ne
    refine disjoint_left.2 fun t ht ht' => ne ?_
    rw [mem_filter] at ht ht'
    exact h.one_mate ht.1 ht.2.2 ht.2.1 ht'.2.1 hy hy'

theorem ends_adj {v z : V} (hz : z ∈ ends T v) : z ≠ v ∧ z ∉ mates T v ∧ ∃ y ∈ mates T v, (orthGraph x).Adj y z := by
  obtain ⟨t, ht, a⟩ := mem_biUnion.1 hz
  obtain ⟨y, m, hy, e⟩ := h.outer_split ht
  have a' := a; rw [e, mem_erase] at a'
  obtain ⟨h1, h2, -⟩ := mem_filter.1 ht
  exact ⟨fun k => h2 (k ▸ a'.2), (mem_sdiff.1 a).2, y, m, h.adj h1 hy a'.2 a'.1.symm⟩

/-- An end is not at a right angle to `v`. -/
theorem ends_ne {v z : V} (hz : z ∈ ends T v) : ⟪x v, x z⟫_ℝ ≠ 0 := fun k => by
  obtain ⟨h1, h2, y, m, a⟩ := h.ends_adj hz
  obtain ⟨s, hs, hv, hy, ne⟩ := mem_mates.1 m
  exact h2 (mem_mates.2 ⟨s, hs, hv, third h.sq (h.base s hs) hv hy ne.symm ⟨h1.symm, k⟩ a, h1⟩)

theorem ends_disjoint (v : V) : ((outer T v : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint fun t => t \ mates T v := by
  intro t ht t' ht' ne
  refine disjoint_left.2 fun z hz hz' => ne ?_
  have hz0 : z ∈ ends T v := mem_biUnion.2 ⟨t, ht, hz⟩
  obtain ⟨y, m, hy, e⟩ := h.outer_split ht; obtain ⟨y', m', hy', e'⟩ := h.outer_split ht'
  change z ∈ t \ mates T v at hz; change z ∈ t' \ mates T v at hz'
  rw [e, mem_erase] at hz; rw [e', mem_erase] at hz'
  have h1 := (mem_filter.1 ht).1; have h2 := (mem_filter.1 ht').1
  by_cases k : y = y'
  · subst k; exact h.eq_of h1 h2 hz.1 hz.2 hy hz'.2 hy'
  · exact absurd (h.sq y y' z v k (h.adj h1 hy hz.2 hz.1.symm) (h.adj h2 hy' hz'.2 hz'.1.symm) (h.adj_mate m).symm (h.adj_mate m').symm) (h.ends_adj hz0).1

theorem card_ends (v : V) : (ends T v).card = 2 * (outer T v).card := by
  rw [ends, card_biUnion (h.ends_disjoint v), sum_congr rfl fun t ht => (?_ : (t \ mates T v).card = 2), sum_const, smul_eq_mul, mul_comm]
  obtain ⟨y, m, hy, e⟩ := h.outer_split ht
  rw [e, card_erase_of_mem hy, (h.base t (mem_filter.1 ht).1).card_eq]

/-- `v`, its mates and its ends are different rays. -/
theorem card_star {v : V} (hv : v ∈ used T) : 1 + 2 * mult T v + 2 * (outer T v).card ≤ (used T).card := by
  have d1 : v ∉ mates T v := fun k => by obtain ⟨_, _, _, _, ne⟩ := mem_mates.1 k; exact ne rfl
  have d2 : Disjoint (insert v (mates T v)) (ends T v) := disjoint_left.2 fun z hz hz' => by
    rcases mem_insert.1 hz with e | e
    · exact (h.ends_adj hz').1 e
    · exact (h.ends_adj hz').2.1 e
  have : (insert v (mates T v) ∪ ends T v) ⊆ used T := by
    intro z hz
    rcases mem_union.1 hz with k | k
    · rcases mem_insert.1 k with rfl | k
      · exact hv
      · obtain ⟨t, ht, -, k, -⟩ := mem_mates.1 k; exact mem_used.2 ⟨t, ht, k⟩
    · obtain ⟨t, ht, k⟩ := mem_biUnion.1 k; exact mem_used.2 ⟨t, (mem_filter.1 ht).1, (mem_sdiff.1 k).1⟩
  have := card_le_card this
  rw [card_union_of_disjoint d2, card_insert_of_notMem d1, h.card_mates, h.card_ends] at this
  omega

/-! ### Squared dots -/

/-- In a base the squared dots with a unit vector add up to one. -/
theorem sum_base {t : Finset V} (ht : t ∈ T) {w : E} (hw : ‖w‖ = 1) : ∑ v ∈ t, ⟪w, x v⟫_ℝ ^ 2 = 1 := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 (h.base t ht)
  have one : ∀ v, ⟪x v, x v⟫_ℝ = 1 := fun v => by rw [real_inner_self_eq_norm_sq, h.one, one_pow]
  have := OneFailure.parseval (h.ne_zero a) (h.ne_zero b) (h.ne_zero c) ab.2 ac.2 bc.2 w w
  rw [real_inner_self_eq_norm_sq, hw, one, one, one, real_inner_comm w (x a), real_inner_comm w (x b), real_inner_comm w (x c)] at this
  rw [sum_insert (by simp [ab.1, ac.1]), sum_insert (by simp [bc.1]), sum_singleton]
  linarith

/-- **The sum over all bases.** -/
theorem tight {w : E} (hw : ‖w‖ = 1) : ∑ v ∈ used T, (mult T v : ℝ) * ⟪w, x v⟫_ℝ ^ 2 = T.card := by
  have : ∑ t ∈ T, ∑ v ∈ t, ⟪w, x v⟫_ℝ ^ 2 = T.card := by rw [sum_congr rfl fun t ht => h.sum_base ht hw]; simp
  rw [← this]
  simp only [mult, card_filter, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have e : (used T).filter (fun v => v ∈ t) = t := by
    ext v; rw [mem_filter, mem_used]; exact ⟨fun k => k.2, fun k => ⟨⟨t, ht, k⟩, k⟩⟩
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, e]

/-- The ends of one outer base have squared dots with `v` that add up to one. -/
theorem sum_ends (v : V) : ∑ z ∈ ends T v, ⟪x v, x z⟫_ℝ ^ 2 = (outer T v).card := by
  rw [ends, sum_biUnion (h.ends_disjoint v), sum_congr rfl fun t ht => (?_ : ∑ z ∈ t \ mates T v, ⟪x v, x z⟫_ℝ ^ 2 = 1)]
  · simp
  · obtain ⟨y, m, hy, e⟩ := h.outer_split ht
    have := h.sum_base (mem_filter.1 ht).1 (h.one v)
    rw [← add_sum_erase _ _ hy, (h.adj_mate m).2] at this
    rw [e]; linarith

/-- The sum over all bases, split at `v`: `v`, its ends, and the rest. -/
theorem split {v : V} (hv : v ∈ used T) : (mult T v : ℝ) + ∑ z ∈ ends T v, (mult T z : ℝ) * ⟪x v, x z⟫_ℝ ^ 2 +
    ∑ z ∈ ((used T).erase v) \ ends T v, (mult T z : ℝ) * ⟪x v, x z⟫_ℝ ^ 2 = T.card := by
  have sub : ends T v ⊆ (used T).erase v := fun z hz => by
    obtain ⟨t, ht, k⟩ := mem_biUnion.1 hz
    exact mem_erase.2 ⟨(h.ends_adj hz).1, mem_used.2 ⟨t, (mem_filter.1 ht).1, (mem_sdiff.1 k).1⟩⟩
  rw [← h.tight (h.one v), ← add_sum_erase _ _ hv, ← sum_sdiff sub, real_inner_self_eq_norm_sq, h.one]
  ring

end Unit
end EvenBases
