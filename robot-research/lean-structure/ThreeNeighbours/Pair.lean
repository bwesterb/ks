import ThreeNeighbours.Identity

/-!
# Two rays on opposite sides of a common mate (090, section 1, inequality (2))

READ THIS.  `pair_bound`: inequality (2), for a mate `z` in any number of bases; `pair_five`: `k(a) + k(b) ≥ 5` for ordinary rays and at most twelve bases; `pair_numbers`: 5, 6, 8, 10;
`one_side_high`: of two bases through an ordinary ray, all other rays ordinary, one has both other rays with `k ≥ 3`.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules Exchange
open SixResidual (times)

namespace ThreeNeighbours

variable {V : Type} {G : SimpleGraph V} {F : Finset (Finset V)}

/-- `a` and `b` are mates of `z` in two different bases `s`, `t` of the list. -/
structure Opposite (F : Finset (Finset V)) (s t : Finset V) (a b z : V) : Prop where
  left : s ∈ F
  right : t ∈ F
  ne : s ≠ t
  as : a ∈ s
  zs : z ∈ s
  bt : b ∈ t
  zt : z ∈ t
  az : a ≠ z
  bz : b ≠ z

section
variable (L : Listed G F) {s t : Finset V} {a b z : V} (O : Opposite F s t a b z)
include L O

/-- **They cannot be perpendicular** (and they are different, and in no common base). -/
theorem Opposite.apart : a ≠ b ∧ ¬G.Adj a b := by
  have h : a ∉ t := fun h => O.ne (L.base_eq O.left O.right O.az O.as O.zs h O.zt)
  exact ⟨fun e => h (by rw [e]; exact O.bt), fun h1 => h (L.close O.right O.bt O.zt O.bz h1 (L.adj O.left O.as O.zs O.az))⟩

theorem Opposite.indep : ∀ u ∈ ({a, b} : Finset V), ∀ v ∈ ({a, b} : Finset V), ¬G.Adj u v := by
  have h := (O.apart L).2
  intro u hu v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  exacts [G.loopless.irrefl _, h, fun k => h k.symm, G.loopless.irrefl _]

/-- The selection of both hits `r(a) + r(b)` bases. -/
theorem Opposite.hit_card : (hit F {a, b}).card = times F a + times F b := by
  have h := O.apart L
  unfold hit times
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; aesop
  · rw [Finset.disjoint_left]
    intro u h1 h2
    obtain ⟨h1, h3⟩ := Finset.mem_filter.1 h1
    exact h.2 (L.adj h1 h3 (Finset.mem_filter.1 h2).2 h.1)

theorem Opposite.cc_eq : cc F {a, b} z = 2 := by
  rw [← Finset.card_pair O.ne]
  unfold cc hit
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, v, rfl | rfl, h3⟩, h2⟩
    exacts [Or.inl (L.base_eq h1 O.left O.az h3 h2 O.as O.zs), Or.inr (L.base_eq h1 O.right O.bz h3 h2 O.bt O.zt)]
  · rintro (rfl | rfl)
    exacts [⟨⟨O.left, a, Or.inl rfl, O.as⟩, O.zs⟩, ⟨⟨O.right, b, Or.inr rfl, O.bt⟩, O.zt⟩]

theorem Opposite.dd_eq : dd G {a, b} z = 2 := by
  rw [← Finset.card_pair (O.apart L).1]
  unfold dd
  rw [Finset.filter_true_of_mem]
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  exacts [L.adj O.left O.as O.zs O.az, L.adj O.right O.bt O.zt O.bz]

/-- The contribution of `z` alone. -/
theorem Opposite.count : (survivors G F {a, b}).card + 2 * times F z ≤ reach G F a + reach G F b + 2 + if 2 < times F z then 1 else 0 := by
  have hz : z ∈ nbrs G F {a, b} := mem_nbrs.2 ⟨⟨s, O.left, O.zs⟩, a, by simp, L.adj O.left O.as O.zs O.az⟩
  have h := part_le L (O.indep L) (Finset.singleton_subset_iff.2 hz)
  rw [Finset.sum_singleton, O.cc_eq L, O.dd_eq L, Finset.sum_pair (O.apart L).1] at h
  zify
  split_ifs at h ⊢ <;> push_cast at h ⊢ <;> linarith
end

section
variable {x : V → E} (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : NineRequired.Uncolourable x F)
include hx hF hU

/-- **(2)**: `k(a) + k(b) ≥ 3 + 2 r(z) - 2 - [r(z) > 2]` if `r(a) + r(b) ≥ T - 8`. -/
theorem pair_bound {s t : Finset V} {a b z : V} (O : Opposite F s t a b z) (h8 : F.card ≤ times F a + times F b + 8) :
    3 + 2 * times F z ≤ reach (orthGraph x) F a + reach (orthGraph x) F b + 2 + if 2 < times F z then 1 else 0 := by
  have L := listed hx hF
  have h1 := O.count L
  have h2 := O.hit_card L
  have h3 := hit_add_unhit (F := F) (S := {a, b})
  have hS : Cutting.NoRightAngle x ((({a, b} : Finset V)) : Set V) := fun u hu v hv e h => O.indep L u hu v hv ⟨e, h⟩
  have h4 := three_le hx hF hU hS (by omega)
  omega

/-- The lower bounds 5, 6, 8, 10 at multiplicities 2, 3, 4, 5. -/
theorem pair_numbers {s t : Finset V} {a b z : V} (O : Opposite F s t a b z) (h8 : F.card ≤ times F a + times F b + 8) :
    (times F z = 2 → 5 ≤ reach (orthGraph x) F a + reach (orthGraph x) F b) ∧ (times F z = 3 → 6 ≤ reach (orthGraph x) F a + reach (orthGraph x) F b) ∧
    (times F z = 4 → 8 ≤ reach (orthGraph x) F a + reach (orthGraph x) F b) ∧ (times F z = 5 → 10 ≤ reach (orthGraph x) F a + reach (orthGraph x) F b) := by
  have h := pair_bound hx hF hU O h8
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h <;> norm_num at h <;> omega

/-- **`k(a) + k(b) ≥ 5`** for ordinary rays `a`, `b` on opposite sides of a ray `z` (ordinary or not), if there are at most twelve bases. -/
theorem pair_five (h12 : F.card ≤ 12) {s t : Finset V} {a b z : V} (O : Opposite F s t a b z) (ha : times F a = 2) (hb : times F b = 2) :
    5 ≤ reach (orthGraph x) F a + reach (orthGraph x) F b := by
  have h := pair_bound hx hF hU O (by omega)
  have h2 : 2 ≤ times F z := by
    have := cc_le (F := F) (S := {a, b}) z
    rwa [O.cc_eq (listed hx hF)] at this
  split_ifs at h <;> omega

/-- **One of two bases through an ordinary ray `z`**, the other four rays ordinary, has both other rays with `k ≥ 3`. -/
theorem one_side_high (h12 : F.card ≤ 12) {s t : Finset V} {z : V} (hs : s ∈ F) (ht : t ∈ F) (st : s ≠ t) (zs : z ∈ s) (zt : z ∈ t)
    (h2 : ∀ v, v ∈ s ∨ v ∈ t → v ≠ z → times F v = 2) :
    (∀ v ∈ s, v ≠ z → 3 ≤ reach (orthGraph x) F v) ∨ ∀ v ∈ t, v ≠ z → 3 ≤ reach (orthGraph x) F v := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨a, ha, az, h3⟩, b, hb, bz, h4⟩ := hn
  have := pair_five hx hF hU h12 ⟨hs, ht, st, ha, zs, hb, zt, az, bz⟩ (h2 a (Or.inl ha) az) (h2 b (Or.inr hb) bz)
  omega
end

end ThreeNeighbours
