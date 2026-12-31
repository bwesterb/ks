import EvenBases.Star

/-!
# Multiplicities in an even family (057zzam, section 1; 057zzap, section 1)

READ THIS.  `rowsThrough31`: through 31 rays the multiplicities are two and four, and rays in four bases can occur only for 22 bases on 31 rays (two of them) or on 30 rays (three).
`twiceThrough29`: none through 29 rays.  Nothing is assumed.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)

namespace EvenBases

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

/-- The rays in four bases. -/
def four (T : Finset (Finset V)) : Finset V := (used T).filter fun v => mult T v = 4

/-- The number of mates of `v` in four bases. -/
def fourMates (T : Finset (Finset V)) (v : V) : ℕ := ((mates T v).filter fun y => mult T y = 4).card

theorem used_of_mate {v y : V} (hy : y ∈ mates T v) : y ∈ used T := by obtain ⟨t, ht, -, k, -⟩ := mem_mates.1 hy; exact mem_used.2 ⟨t, ht, k⟩
theorem mates_symm {v y : V} (hy : y ∈ mates T v) : v ∈ mates T y := by obtain ⟨t, ht, a, b, c⟩ := mem_mates.1 hy; exact mem_mates.2 ⟨t, ht, b, a, c.symm⟩

theorem sum_mult (h : Unit x T) : ∑ v ∈ used T, mult T v = 3 * T.card := by
  simp only [mult, card_filter]
  rw [sum_comm, sum_congr rfl fun t ht => (?_ : _ = 3), sum_const, smul_eq_mul, mul_comm]
  rw [← card_filter, ← (h.base t ht).card_eq]
  congr 1; ext v; rw [mem_filter, mem_used]; exact ⟨fun k => k.2, fun k => ⟨⟨t, ht, k⟩, k⟩⟩

section
variable (h : Unit x T) (two : ∀ v ∈ used T, mult T v = 2 ∨ mult T v = 4)
include h two

/-- `3 t = 2 n + 2 q`. -/
theorem three_mul : 3 * T.card = 2 * (used T).card + 2 * numFour T := by
  rw [← sum_mult h, numFour, card_filter, card_eq_sum_ones, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  rcases two v hv with e | e <;> simp [e]

theorem outer_eq (v : V) : (outer T v).card = 2 * mult T v + 2 * fourMates T v := by
  rw [h.card_outer, ← h.card_mates, fourMates, card_filter, card_eq_sum_ones, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  rcases two y (used_of_mate hy) with e | e <;> simp [e]

/-- **The bound (1)**: at a ray in four bases, `t ≥ 4 + 2 (8 + 2h)`. -/
theorem le_card {v : V} (hv : v ∈ used T) : mult T v + 2 * (outer T v).card ≤ T.card := by
  have s := h.split hv
  have e := h.sum_ends v
  have a : (2 : ℝ) * ∑ z ∈ ends T v, ⟪x v, x z⟫_ℝ ^ 2 ≤ ∑ z ∈ ends T v, (mult T z : ℝ) * ⟪x v, x z⟫_ℝ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    obtain ⟨t, ht, k⟩ := mem_biUnion.1 hz
    have := two z (mem_used.2 ⟨t, (mem_filter.1 ht).1, (mem_sdiff.1 k).1⟩)
    exact_mod_cast (by omega : 2 ≤ mult T z)
  have b : 0 ≤ ∑ z ∈ ((used T).erase v) \ ends T v, (mult T z : ℝ) * ⟪x v, x z⟫_ℝ ^ 2 := sum_nonneg fun z _ => by positivity
  have : (mult T v : ℝ) + 2 * (outer T v).card ≤ T.card := by rw [e] at a; linarith
  exact_mod_cast this

/-- **Equality in (1)**: the star of `v` contains all rays, and its ends are in two bases. -/
theorem eq_card {v : V} (hv : v ∈ used T) (eq : mult T v + 2 * (outer T v).card = T.card) :
    (used T).card = 1 + 2 * mult T v + 2 * (outer T v).card ∧ ∀ z ∈ ends T v, mult T z = 2 := by
  have s := h.split hv
  have e := h.sum_ends v
  have eq' : (mult T v : ℝ) + 2 * (outer T v).card = T.card := by exact_mod_cast eq
  have ge : ∀ z ∈ ends T v, 2 ≤ mult T z := fun z hz => by
    obtain ⟨t, ht, k⟩ := mem_biUnion.1 hz
    have := two z (mem_used.2 ⟨t, (mem_filter.1 ht).1, (mem_sdiff.1 k).1⟩); omega
  have a : ∀ z ∈ ends T v, 0 ≤ ((mult T z : ℝ) - 2) * ⟪x v, x z⟫_ℝ ^ 2 := fun z hz => mul_nonneg (by have : (2 : ℝ) ≤ mult T z := by exact_mod_cast ge z hz
                                                                                                     linarith) (sq_nonneg _)
  have b : ∀ z ∈ ((used T).erase v) \ ends T v, 0 ≤ (mult T z : ℝ) * ⟪x v, x z⟫_ℝ ^ 2 := fun z _ => by positivity
  have sa := sum_nonneg a; have sb := sum_nonneg b
  have ra : ∑ z ∈ ends T v, ((mult T z : ℝ) - 2) * ⟪x v, x z⟫_ℝ ^ 2 = ∑ z ∈ ends T v, (mult T z : ℝ) * ⟪x v, x z⟫_ℝ ^ 2 - 2 * (outer T v).card := by
    rw [← e, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun z _ => by ring
  have za := (sum_eq_zero_iff_of_nonneg a).1 (by linarith)
  have zb := (sum_eq_zero_iff_of_nonneg b).1 (by linarith)
  refine ⟨?_, fun z hz => ?_⟩
  · -- a ray outside the star is at a right angle to `v`, and so are its mates
    have all : used T ⊆ insert v (mates T v) ∪ ends T v := by
      intro z hz
      by_contra no
      simp only [mem_union, mem_insert, not_or] at no
      obtain ⟨⟨n1, n2⟩, n3⟩ := no
      have perp : ∀ w ∈ used T, w ≠ v → w ∉ ends T v → ⟪x v, x w⟫_ℝ = 0 := fun w hw wv we => by
        have := zb w (mem_sdiff.2 ⟨mem_erase.2 ⟨wv, hw⟩, we⟩)
        have m : (mult T w : ℝ) ≠ 0 := by exact_mod_cast mult_pos.1 hw
        exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left m)
      obtain ⟨t, ht, zt⟩ := mem_used.1 hz
      have pz := perp z hz n1 n3
      have vt : v ∉ t := fun k => n2 (mem_mates.2 ⟨t, ht, k, zt, n1⟩)
      have mt : ∀ y ∈ t, y ∉ mates T v := fun y hy m => n3 (mem_biUnion.2 ⟨t, mem_filter.2 ⟨ht, vt, y, hy, m⟩, mem_sdiff.2 ⟨zt, n2⟩⟩)
      have et : ∀ y ∈ t, y ∉ ends T v := fun y hy k => by
        obtain ⟨yv, -, m, hm, a⟩ := h.ends_adj k
        have yz : y ≠ z := fun e => n3 (e ▸ k)
        have := h.sq v y z m yv.symm ⟨Ne.symm n1, pz⟩ (h.adj ht hy zt yz) (h.adj_mate hm) a.symm
        exact n2 (this ▸ hm)
      have := h.sum_base ht (h.one v)
      rw [sum_congr rfl fun y hy => (by rw [perp y (mem_used.2 ⟨t, ht, hy⟩) (fun e => vt (e ▸ hy)) (et y hy)]; norm_num : _ = (0 : ℝ)), sum_const_zero] at this
      exact zero_ne_one this
    have := card_le_card all
    have u1 := card_union_le (insert v (mates T v)) (ends T v); have u2 := card_insert_le v (mates T v)
    rw [h.card_mates] at u2; rw [h.card_ends] at u1
    have := h.card_star hv
    omega
  · have := (mul_eq_zero.1 (za z hz)).resolve_right (pow_ne_zero 2 (h.ends_ne hz))
    have : (mult T z : ℝ) = 2 := by linarith
    exact_mod_cast this

/-- At most one mate of a ray in four bases is in four bases, through 31 rays. -/
theorem fourMates_le (n31 : (used T).card ≤ 31) {v : V} (hv : v ∈ four T) : fourMates T v ≤ 1 := by
  have m := mem_filter.1 hv
  have := h.card_star m.1; rw [outer_eq h two, m.2] at this; omega

/-- Bases that meet the rays in four bases: `8 q ≤ 2 t + (sum of h)`. -/
theorem eight_mul : 8 * numFour T ≤ 2 * T.card + ∑ v ∈ four T, fourMates T v := by
  let k : Finset V → ℕ := fun t => (t.filter fun v => mult T v = 4).card
  have k1 : ∑ t ∈ T, k t = 4 * numFour T := by
    have : ∑ t ∈ T, k t = ∑ v ∈ four T, mult T v := by
      have a : ∀ t ∈ T, k t = ∑ v ∈ four T, if v ∈ t then 1 else 0 := fun t ht => by
        rw [← card_filter]; change (t.filter fun v => mult T v = 4).card = _
        congr 1; ext v; simp only [mem_filter, four, mem_used]
        exact ⟨fun a => ⟨⟨⟨t, ht, a.1⟩, a.2⟩, a.1⟩, fun a => ⟨a.2, a.1.2⟩⟩
      rw [sum_congr rfl a, sum_comm]
      exact sum_congr rfl fun v _ => (card_filter _ _).symm
    have b : ∀ v ∈ four T, mult T v = 4 := fun v hv => (mem_filter.1 hv).2
    rw [this, sum_congr rfl b, sum_const, smul_eq_mul, mul_comm]; rfl
  have k2 : ∑ v ∈ four T, fourMates T v = ∑ t ∈ T, k t * (k t - 1) := by
    have f : ∀ v ∈ four T, fourMates T v = ∑ t ∈ T, if v ∈ t then k t - 1 else 0 := fun v hv => by
      rw [← sum_filter, fourMates, mates, filter_biUnion, card_biUnion]
      · refine sum_congr rfl fun t ht => ?_
        rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨(mem_filter.1 ht).2, (mem_filter.1 hv).2⟩)]
      · intro t ht t' ht' ne
        rw [mem_coe, mem_filter] at ht ht'
        refine disjoint_left.2 fun w hw hw' => ne ?_
        rw [mem_filter, mem_erase] at hw hw'
        exact h.eq_of ht.1 ht'.1 hw.1.1 hw.1.2 ht.2 hw'.1.2 ht'.2
    rw [sum_congr rfl f, sum_comm]
    refine sum_congr rfl fun t ht => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]; congr 2
    ext v; simp only [mem_filter, four, mem_used]
    exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨⟨t, ht, a.1⟩, a.2⟩, a.1⟩⟩
  rw [k2, show 8 * numFour T = 2 * (4 * numFour T) by ring, ← k1, mul_sum, card_eq_sum_ones, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rcases Nat.lt_or_ge (k t) 2 with q | q
  · omega
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le q
    rw [hm, show 2 + m - 1 = m + 1 by omega]; nlinarith

/-- **The mates of the rays in four bases**, when no two of these are in a common base: `8 q ≤ n - q + q (q - 1) / 2`. -/
theorem sixteen_mul (zero : ∀ v ∈ four T, fourMates T v = 0) : 16 * numFour T + 2 * numFour T ≤ 2 * (used T).card + numFour T * (numFour T - 1) := by
  let c : V → ℕ := fun y => ((four T).filter fun v => y ∈ mates T v).card
  have out : ∀ v ∈ four T, ∀ y ∈ mates T v, y ∉ four T := fun v hv y hy k => by
    have := card_eq_zero.1 (zero v hv)
    exact notMem_empty y (this ▸ mem_filter.2 ⟨hy, (mem_filter.1 k).2⟩)
  have c1 : ∑ y ∈ used T \ four T, c y = 8 * numFour T := by
    simp only [c, card_filter]
    rw [sum_comm, sum_congr rfl fun v hv => (?_ : _ = 8), sum_const, smul_eq_mul, mul_comm]; · rfl
    rw [← card_filter]
    have e : (used T \ four T).filter (fun y => y ∈ mates T v) = mates T v := by
      ext y; rw [mem_filter, mem_sdiff]; exact ⟨fun k => k.2, fun k => ⟨⟨used_of_mate k, out v hv y k⟩, k⟩⟩
    rw [e, h.card_mates, (mem_filter.1 hv).2]
  have c2 : ∑ y ∈ used T \ four T, c y * (c y - 1) ≤ numFour T * (numFour T - 1) := by
    have : ∀ y, c y * (c y - 1) = ((four T).offDiag.filter fun p => y ∈ mates T p.1 ∧ y ∈ mates T p.2).card := fun y => by
      rw [Nat.mul_sub_one, ← offDiag_card]; congr 1; ext p; simp only [mem_offDiag, mem_filter]; tauto
    simp only [this, card_filter]
    rw [sum_comm]
    have oc : (four T).offDiag.card = numFour T * (numFour T - 1) := by rw [offDiag_card, Nat.mul_sub_one]; rfl
    rw [← oc, card_eq_sum_ones]
    refine sum_le_sum fun p hp => ?_
    rw [← card_filter]
    refine card_le_one.2 fun y hy z hz => ?_
    rw [mem_filter] at hy hz
    exact h.sq p.1 p.2 y z (mem_offDiag.1 hp).2.2 (h.adj_mate hy.2.1) (h.adj_mate hy.2.2) (h.adj_mate hz.2.1) (h.adj_mate hz.2.2)
  have n : (used T \ four T).card + numFour T = (used T).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have : 2 * ∑ y ∈ used T \ four T, c y ≤ 2 * (used T \ four T).card + ∑ y ∈ used T \ four T, c y * (c y - 1) := by
    rw [mul_sum, card_eq_sum_ones, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rcases Nat.lt_or_ge (c y) 2 with q | q
    · omega
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le q
      rw [hm, show 2 + m - 1 = m + 1 by omega]; nlinarith
  omega

end

/-- Through 31 rays: two or four. -/
theorem two_or_four (h : Unit x T) (even : ∀ v, Even (mult T v)) (n31 : (used T).card ≤ 31) : ∀ v ∈ used T, mult T v = 2 ∨ mult T v = 4 := fun v hv => by
  have ge : ∀ w ∈ used T, 2 ≤ mult T w := fun w hw => by have := mult_pos.1 hw; obtain ⟨k, hk⟩ := even w; omega
  have a := h.card_star hv
  have b : 2 * mult T v ≤ (outer T v).card := by
    rw [h.card_outer, ← h.card_mates, card_eq_sum_ones]
    exact sum_le_sum fun y hy => by have := ge y (used_of_mate hy); omega
  have := ge v hv; obtain ⟨k, hk⟩ := even v; omega

/-- The count for unit vectors. -/
theorem rows (h : Unit x T) (even : ∀ v, Even (mult T v)) (n31 : (used T).card ≤ 31) :
    numFour T = 0 ∨ T.card = 22 ∧ ((used T).card = 31 ∧ numFour T = 2 ∨ (used T).card = 30 ∧ numFour T = 3) := by
  have two := two_or_four h even n31
  by_cases q0 : numFour T = 0
  · exact Or.inl q0
  right
  have e3 := three_mul h two
  have e8 := eight_mul h two
  have hs : ∑ v ∈ four T, fourMates T v ≤ numFour T := by
    have := sum_le_sum fun v hv => fourMates_le h two n31 hv
    rwa [sum_const, smul_eq_mul, mul_one] at this
  have t24 : T.card ≤ 24 := by omega
  -- the bound (1) is strict
  have gt : ∀ v ∈ four T, 20 + 4 * fourMates T v < T.card := fun v hv => by
    have m := mem_filter.1 hv
    have o := outer_eq h two v; rw [m.2] at o
    have le := le_card h two m.1; rw [m.2] at le
    refine lt_of_le_of_ne (by omega) fun e => ?_
    obtain ⟨n, ends2⟩ := eq_card h two m.1 (by rw [m.2]; omega)
    -- then the only rays in four bases are `v` and its mates
    have : four T ⊆ insert v ((mates T v).filter fun y => mult T y = 4) := fun w hw => by
      have mw := mem_filter.1 hw
      rw [mem_insert, mem_filter]
      by_cases a : w = v
      · exact Or.inl a
      by_cases b : w ∈ mates T v
      · exact Or.inr ⟨b, mw.2⟩
      -- `w` would be an end
      exfalso
      have d2 : Disjoint (insert v (mates T v)) (ends T v) := disjoint_left.2 fun z hz hz' => by
        rcases mem_insert.1 hz with e | e
        · exact (h.ends_adj hz').1 e
        · exact (h.ends_adj hz').2.1 e
      have d1 : v ∉ mates T v := fun k => by obtain ⟨_, _, _, _, ne⟩ := mem_mates.1 k; exact ne rfl
      have sub : insert v (mates T v) ∪ ends T v ⊆ used T := fun z hz => by
        rcases mem_union.1 hz with k | k
        · rcases mem_insert.1 k with rfl | k
          · exact m.1
          · exact used_of_mate k
        · obtain ⟨t, ht, k⟩ := mem_biUnion.1 k; exact mem_used.2 ⟨t, (mem_filter.1 ht).1, (mem_sdiff.1 k).1⟩
      have eqs := eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint d2, card_insert_of_notMem d1, h.card_mates, h.card_ends]; omega)
      have : w ∈ insert v (mates T v) ∪ ends T v := eqs ▸ mw.1
      rcases mem_union.1 this with k | k
      · rcases mem_insert.1 k with k | k
        · exact a k
        · exact b k
      · have := ends2 w k; have := mw.2; omega
    have := (card_le_card this).trans (card_insert_le _ _)
    change numFour T ≤ fourMates T v + 1 at this
    rw [m.2] at n; omega
  obtain ⟨v, hv⟩ : (four T).Nonempty := card_pos.1 (Nat.pos_of_ne_zero q0)
  have zero : ∀ v ∈ four T, fourMates T v = 0 := fun v hv => by have := gt v hv; omega
  have g := gt v hv
  rw [sum_congr rfl zero, sum_const_zero] at e8
  have e16 := sixteen_mul h two zero
  generalize numFour T = q at *; generalize T.card = t at *; generalize (used T).card = n at *
  have : q ≤ 6 := by omega
  interval_cases q <;> omega

/-- An even family with unit vectors. -/
theorem unit_of (hx : RealRays x) (h : EvenFamily x T) : ∃ y : V → E, Unit y T ∧ orthGraph y = orthGraph x := by
  obtain ⟨y, y1, y2, e⟩ := exists_unit hx
  exact ⟨y, ⟨y1, y2.2, fun t ht => e ▸ h.base t ht⟩, e⟩

/-- **057zzap, section 1.** -/
theorem rowsThrough31 : RowsThrough31 := fun V _ x T hx h n31 => by
  obtain ⟨y, u, -⟩ := unit_of hx h
  exact ⟨two_or_four u h.even n31, rows u h.even n31⟩

/-- **057zzam, section 1.** -/
theorem twiceThrough29 : TwiceThrough29 := fun V _ x T hx h n29 v hv => by
  obtain ⟨a, b⟩ := rowsThrough31 V x T hx h (by omega)
  have q0 : numFour T = 0 := by omega
  refine (a v hv).resolve_right fun k => ?_
  have := card_eq_zero.1 q0
  exact notMem_empty v (this ▸ mem_filter.2 ⟨hv, k⟩)

end EvenBases
