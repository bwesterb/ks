import OrdinaryStars.Extra

/-!
# Section 5 of 056s, private rays: the ranges of `m`, `p`, `o`, and the number of rays with one extra neighbour
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace OrdinaryStars

open EndPrices
open SharedWinner (basesAt Shared)
open TurnsHarmonic (Com mem_par mate_base mem_mates_of adj_split noSq sum_adj)
open TwoThreefold (load)
open ThreeStars

variable {V : Type} [Fintype V] {x : V → E} {h : V}

local notation "𝔾" => orthGraph x

/-- `m + q`, `q = p + o` the number of all centres among the extra neighbours. -/
noncomputable def mq (x : V → E) (h v : V) : ℕ := mm (orthGraph x) v + pp x v + oo x h v

/-- The private rays with `m + q = 5`. -/
noncomputable def special (x : V → E) (h : V) : Finset V := {v | numBases (orthGraph x) v = 1 ∧ mq x h v = 5}

/-- The private rays with one extra neighbour. -/
noncomputable def ones (x : V → E) : Finset V := {v | numBases (orthGraph x) v = 1 ∧ mm (orthGraph x) v = 1}

namespace Stars
variable (S : Stars x h)
include S

/-- For a ray of `H`: only the stars not orthogonal to `h` can be met. -/
theorem nY_H {v : V} (hv : v ∈ Hr x h) : pp x v + nY x v + zc x h ≤ 3 := by
  obtain ⟨v1, -, v3⟩ := mem_H.1 hv
  obtain ⟨v0, v4⟩ := zh_one.1 v3
  have h1 := S.nY_le v
  have h2 : ∀ y ∈ hi x, (star x v y).card + zh x h y ≤ 1 := fun y hy => by
    have hy := mem_hi.1 hy
    have vy : v ≠ y := by rintro rfl; omega
    have := S.star_le vy
    by_cases k : zh x h y = 1
    · obtain ⟨k1, k2⟩ := zh_one.1 k
      rw [S.star_h v4 v0.symm vy (com_adj k2 k1.symm), k]; simp
    · have := zh_le (x := x) (h := h) y; omega
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_add_distrib, S.sum_zh, Finset.sum_const, S.three, smul_eq_mul] at h3
  omega

/-- **The range of `m`, `p`, `o` at a private ray**: `m + q ≤ 4`, and `q = 2` only with `m = 2`; or `m + q = 5`, `p = 0`, in a loose
base: then `k = 5`, a wing ray without other extra neighbour is an extra neighbour, and at most one extra neighbour has `m + q ≥ 3`. -/
theorem range {v : V} (hv : numBases 𝔾 v = 1) :
    (mq x h v ≤ 4 ∧ (pp x v + oo x h v = 2 → mm 𝔾 v = 2) ∧ pp x v + oo x h v ≤ 2) ∨
    (mq x h v = 5 ∧ pp x v = 0 ∧ v ∈ Lr x h ∧
      (∃ w, Partner 𝔾 v w ∧ w ∈ Yr x ∧ mm 𝔾 w = 1 ∧ pp x w = 0 ∧ oo x h w = 0 ∧ zh x h w = 0) ∧
      ((partners 𝔾 v).filter fun u => numBases 𝔾 u = 1 ∧ 3 ≤ mq x h u).card ≤ 1) := by
  have k := S.load_private hv
  have hq := pp_oo_le S.two (x := x) v
  have sp := S.mm_split v
  have y3 := S.nY_le3 (v := v) (by omega)
  have l1 := S.nL_le' v
  have h1 := S.nH_le (S.priv_ne hv)
  have s1 := S.s_le
  have o1 := oo_le (x := x) (h := h) v
  have hoz := S.oo_zh v
  have m1 := S.mm_ge hv
  unfold mq
  rcases S.kinds v with rfl | e | e | e | e
  · have := S.two; omega
  · omega
  · have := (mem_Y.1 e).2
    exact Or.inl (by omega)
  · have h0 := nH_zero (x := x) (Or.inr (H_adj e))
    have := S.nY_H e
    have := (mem_H.1 e).2.2
    exact Or.inl (by omega)
  · -- a ray of a loose base
    obtain ⟨-, e1, e2⟩ := mem_L.1 e
    have lL := S.nL_L e
    have hl : load 𝔾 v = mm 𝔾 v + 2 * pp x v + oo x h v := by rw [S.load_eq, e1, e2]; omega
    -- extra neighbours in `Y` have `k ≥ 3`
    have hY : ∀ w ∈ partners 𝔾 v, w ∈ Yr x → load 𝔾 v ≤ 5 ∧ (load 𝔾 v = 5 → mm 𝔾 w = 1 ∧ pp x w = 0 ∧ oo x h w = 0 ∧ zh x h w = 0) := by
      intro w hw hwY
      obtain ⟨w1, w2⟩ := mem_Y.1 hwY
      have a := S.load2 (mem_par.1 hw)
      rw [S.load_eq w] at a
      have := S.mm_ge w1
      exact ⟨by omega, fun _ => ⟨by omega, by omega, by omega, by omega⟩⟩
    have y0 : 6 ≤ load 𝔾 v → nY x v = 0 := fun h6 => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun w hw hn => by
      have := (hY w hw hn).1; omega)
    have hoh : oo x h v = 1 → nH x h v = 0 := fun o => nH_zero (Or.inr (oo_one.1 o).1)
    have H0 : 0 < pp x v → 6 ≤ load 𝔾 v → nH x h v = 0 := fun hp h6 => by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun w hw hn => ?_)
      obtain ⟨w1, w2, w3⟩ := mem_H.1 hn
      have a := S.load2 (mem_par.1 hw)
      rw [S.load_eq w] at a
      have := S.mm_ge w1
      obtain ⟨c, c1, c2⟩ := pp_pos.1 hp
      exact S.no_target w1 (by omega) (partner_symm (mem_par.1 hw)) c2 c1.1
    -- with `h` among the extra neighbours and `k = 6`: no mixed base
    have hS : oo x h v = 1 → 6 ≤ load 𝔾 v → zc x h = 0 := fun o h6 => by
      by_contra hn
      have := S.load_h_ge3 (Nat.pos_of_ne_zero hn)
      have := S.load2 (oo_one.1 o)
      omega
    by_cases h5 : mm 𝔾 v + pp x v + oo x h v ≤ 4 ∧ (pp x v + oo x h v = 2 → mm 𝔾 v = 2) ∧ pp x v + oo x h v ≤ 2
    · exact Or.inl h5
    refine Or.inr ?_
    have p0 : pp x v = 0 := by omega
    have k5 : mm 𝔾 v + oo x h v = 5 := by omega
    have l5 : load 𝔾 v = 5 := by omega
    refine ⟨by omega, p0, e, ?_, ?_⟩
    · obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < {u ∈ partners 𝔾 v | u ∈ Yr x}.card by
        have : 0 < nY x v := by omega
        exact this)
      obtain ⟨w1, w2⟩ := Finset.mem_filter.1 hw
      exact ⟨w, mem_par.1 w1, w2, (hY w w1 w2).2 l5⟩
    · refine le_trans (Finset.card_le_card fun u hu => ?_) (lL.trans s1)
      obtain ⟨u1, u2, u3⟩ := Finset.mem_filter.1 hu
      refine Finset.mem_filter.2 ⟨u1, ?_⟩
      rcases S.kinds u with rfl | k | k | k | k
      · have := S.two; omega
      · omega
      · have := (hY u u1 k).2 l5; omega
      · exfalso
        obtain ⟨-, -, k3⟩ := mem_H.1 k
        have a := S.load2 (mem_par.1 u1)
        rw [S.load_eq u] at a
        omega
      · exact k

/-- **`d ≥ A + (forced rays) + (rays with m + q = 5)`.** -/
theorem ones_ge : (arrows x).card + (forced x h).card + (special x h).card ≤ (ones x).card := by
  have key : ∀ v ∈ special x h, ∃ w, Partner 𝔾 v w ∧ w ∈ Yr x ∧ mm 𝔾 w = 1 ∧ pp x w = 0 ∧ oo x h w = 0 ∧ zh x h w = 0 := fun v hv => by
    obtain ⟨-, v1, v2⟩ := Finset.mem_filter.1 hv
    rcases S.range v1 with k | k
    · omega
    · exact k.2.2.2.1
  choose! f f1 f2 f3 f4 f5 f6 using key
  have h1 : ((special x h).image f).card = (special x h).card := Finset.card_image_of_injOn fun v hv w hw e => by
    have e : f v = f w := e
    exact Finset.card_le_one.1 (f3 v hv).le v (mem_par.2 (partner_symm (f1 v hv))) w (mem_par.2 (partner_symm (e ▸ f1 w hw)))
  have d1 : Disjoint (arrows x) (forced x h) := by
    rw [Finset.disjoint_left]; intro u u1 u2
    have := (S.arrow_mem u1).2.2.1; have := (Finset.mem_filter.1 u2).2.2.2.1; omega
  have d2 : Disjoint (arrows x ∪ forced x h) ((special x h).image f) := by
    rw [Finset.disjoint_left]; intro u u1 u2
    obtain ⟨v, v1, rfl⟩ := Finset.mem_image.1 u2
    have := f4 v v1; have := f5 v v1; have := f6 v v1
    rcases Finset.mem_union.1 u1 with k | k
    · have := (S.arrow_mem k).2.2.1; omega
    · have := (Finset.mem_filter.1 k).2.2.2.2; omega
  rw [← h1, ← Finset.card_union_of_disjoint d1, ← Finset.card_union_of_disjoint d2]
  refine Finset.card_le_card (Finset.union_subset (Finset.union_subset (fun u hu => ?_) fun u hu => ?_) fun u hu => ?_)
  · have := S.arrow_mem hu
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this.1, this.2.1⟩
  · have := (Finset.mem_filter.1 hu).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this.1, this.2.1⟩
  · obtain ⟨v, v1, rfl⟩ := Finset.mem_image.1 hu
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_Y.1 (f2 v v1)).1, f3 v v1⟩

end Stars
end OrdinaryStars
