import ParityBlocks.Boundary
import PathSigns.Rays

/-!
# Separation and the possible numbers (057zzay sections 1 and 2, 057zzaz section 1)

READ THIS.  `minimal_pair`: in a smallest list with one or two rays in the boundary there are two, not in a common basis and without a common mate.  `pair_rows`: then on at most 24 rays only the rows of the table in
057zzay are left (without its row of six bases, which needs only ten rays: at a ray in two bases there are at least eleven).  `quad_rows`: the same for three or four separated rays on at most 18 rays.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays NoSquare third same noSquare)
open EvenBases (mult used mem_used mult_pos mates outer ends mem_mates)
open ListedSigns (frameGraph)

namespace ParityBlocks

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

/-- A smallest list with a property. -/
theorem least {p : Finset (Finset V) → Prop} (h : p T) : ∃ T₀ ⊆ T, p T₀ ∧ ∀ T₁ ⊆ T, T₁.card < T₀.card → ¬p T₁ := by
  classical
  obtain ⟨T₀, h0, m⟩ := exists_min_image (T.powerset.filter p) card ⟨T, mem_filter.2 ⟨mem_powerset.2 Subset.rfl, h⟩⟩
  rw [mem_filter, mem_powerset] at h0
  exact ⟨T₀, h0.1, h0.2, fun T₁ s l k => absurd (m T₁ (mem_filter.2 ⟨mem_powerset.2 s, k⟩)) (not_le.2 l)⟩

/-- **Separation**: no two rays of the boundary in a common member or with a common mate. -/
structure Separated (T : Finset (Finset V)) : Prop where
  apart : ∀ v ∈ boundary T, ∀ w ∈ boundary T, ¬(frameGraph T).Adj v w
  mates : ∀ v ∈ boundary T, ∀ w ∈ boundary T, v ≠ w → ∀ u, ¬((frameGraph T).Adj v u ∧ (frameGraph T).Adj w u)

/-- **057zzay, section 1.** -/
theorem minimal_pair (hx : RealRays x) (h : Bases x T) (b : (boundary T).card = 1 ∨ (boundary T).card = 2) : ∃ T₀ ⊆ T, (boundary T₀).card = 2 ∧ Separated T₀ := by
  obtain ⟨T₀, sub, b0, min⟩ := least (p := fun T => (boundary T).card = 1 ∨ (boundary T).card = 2) b
  have h0 := h.sub sub
  have less : ∀ t ∈ T₀, T₀.erase t ⊆ T ∧ (T₀.erase t).card < T₀.card := fun t ht => ⟨(erase_subset _ _).trans sub, card_erase_lt_of_mem ht⟩
  have two : (boundary T₀).card = 2 := by
    refine b0.resolve_left fun one => ?_
    obtain ⟨v, e⟩ := card_eq_one.1 one
    obtain ⟨t, ht, vt⟩ := mem_used.1 (boundary_used (T := T₀) (e ▸ mem_singleton_self v))
    refine min _ (less t ht).1 (less t ht).2 (Or.inr ?_)
    have := symm_card (boundary T₀) t
    rw [boundary_erase ht]
    rw [e, inter_eq_left.2 (singleton_subset_iff.2 vt), (h0 t ht).card_eq, card_singleton] at this
    rw [e]; omega
  have ap : ∀ v ∈ boundary T₀, ∀ w ∈ boundary T₀, ¬(frameGraph T₀).Adj v w := by
    rintro v hv w hw ⟨vw, t, ht, vt, wt⟩
    have e : boundary T₀ = {v, w} := (eq_of_subset_of_card_le (insert_subset hv (singleton_subset_iff.2 hw)) (by rw [two, card_pair vw])).symm
    refine min _ (less t ht).1 (less t ht).2 (Or.inl ?_)
    have := symm_card (boundary T₀) t
    have i : boundary T₀ ∩ t = boundary T₀ := inter_eq_left.2 (by rw [e]; exact insert_subset vt (singleton_subset_iff.2 wt))
    rw [i, (h0 t ht).card_eq, two] at this
    rw [boundary_erase ht]; omega
  refine ⟨T₀, sub, two, ap, fun v hv w hw vw u ⟨h1, h2⟩ => ?_⟩
  obtain ⟨s, hs, t, ht, a, b, -, -, ab, -, -, -, -, -, -, -, e⟩ := swap (noSquare hx.1 hx.2) h0 hv hw vw ap h1 h2
  refine min _ ((erase_subset _ _).trans (less s hs).1) ((card_erase_lt_of_mem ht).trans (less s hs).2) (Or.inr ?_)
  have e0 : boundary T₀ = {v, w} := (eq_of_subset_of_card_le (insert_subset hv (singleton_subset_iff.2 hw)) (by rw [two, card_pair vw])).symm
  have : ((boundary T₀).erase v).erase w = ∅ := by rw [e0]; ext z; simp; tauto
  rw [e, this, insert_empty, card_pair ab]

/-! ### The two counts at a ray -/

/-- The rays in just one member. -/
def single (T : Finset (Finset V)) : Finset V := (used T).filter fun v => mult T v = 1

theorem mem_single {v : V} : v ∈ single T ↔ mult T v = 1 := by
  rw [single, mem_filter, mult_pos]; exact ⟨fun h => h.2, fun h => ⟨by rw [h]; decide, h⟩⟩

theorem mate_used {v y : V} (hy : y ∈ mates T v) : y ∈ used T := by obtain ⟨t, ht, -, k, -⟩ := mem_mates.1 hy; exact mem_used.2 ⟨t, ht, k⟩
theorem mate_adj {v y : V} (hy : y ∈ mates T v) : (frameGraph T).Adj v y := by obtain ⟨t, ht, a, b, c⟩ := mem_mates.1 hy; exact frame_adj ht a b c.symm

/-- The surplus `d` of the text without the private mates. -/
def surplus (T : Finset (Finset V)) (v : V) : ℕ := ∑ y ∈ mates T v, (mult T y - 2)
/-- `m` of the text. -/
def privates (T : Finset (Finset V)) (v : V) : ℕ := (mates T v ∩ single T).card

section
variable (h : EvenBases.Unit x T)
include h

theorem outer_add (v : V) : (outer T v).card + privates T v = 2 * mult T v + surplus T v := by
  have e : privates T v = ∑ y ∈ mates T v, if mult T y = 1 then 1 else 0 := by
    rw [← card_filter, privates]; congr 1; ext y; rw [mem_inter, mem_filter, mem_single]
  rw [h.card_outer, ← h.card_mates, e, surplus, card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  have := mult_pos.1 (mate_used hy)
  split_ifs <;> omega

/-- **The first count**: `n ≥ 1 + 6 r + 2 d`. -/
theorem count_rays {v : V} (hv : v ∈ used T) : 1 + 6 * mult T v + 2 * surplus T v ≤ (used T).card + 2 * privates T v := by
  have := h.card_star hv; have := outer_add h v; omega

/-- A private end has a squared dot less than one with `v`. -/
theorem end_lt {v z : V} (hz : z ∈ ends T v) : ⟪x v, x z⟫_ℝ ^ 2 < 1 := by
  have ne := (h.ends_adj hz).1
  refine lt_of_le_of_ne ?_ (PathSigns.sq_ne_one (h.one v) (h.one z) (h.lines v z ne.symm))
  have := abs_real_inner_le_norm (x v) (x z)
  rw [h.one, h.one, mul_one] at this
  exact (sq_le_one_iff_abs_le_one _).2 this

/-- **The second count**: `t ≥ 5 r + 2 d - (p - m)`, and strict for `p > m`. -/
theorem count_bases {v : V} (hv : v ∈ used T) : mult T v + 2 * (outer T v).card + privates T v ≤ T.card + (single T).card ∧
    (privates T v < (single T).card → mult T v + 2 * (outer T v).card + privates T v < T.card + (single T).card) := by
  set Q := ends T v ∩ single T with hQ
  have q : Q.card + privates T v ≤ (single T).card := by
    rw [privates, ← card_union_of_disjoint]
    · exact card_le_card (union_subset inter_subset_right inter_subset_right)
    · exact disjoint_left.2 fun z h1 h2 => (h.ends_adj (mem_inter.1 h1).1).2.1 (mem_inter.1 h2).1
  have s := h.split hv
  have e := h.sum_ends v
  have b : 0 ≤ ∑ z ∈ ((used T).erase v) \ ends T v, (mult T z : ℝ) * ⟪x v, x z⟫_ℝ ^ 2 := sum_nonneg fun z _ => by positivity
  have a : (2 : ℝ) * ∑ z ∈ ends T v, ⟪x v, x z⟫_ℝ ^ 2 ≤ ∑ z ∈ ends T v, (mult T z : ℝ) * ⟪x v, x z⟫_ℝ ^ 2 + ∑ z ∈ Q, ⟪x v, x z⟫_ℝ ^ 2 := by
    rw [hQ, ← filter_mem_eq_inter, sum_filter, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨t, ht, k⟩ := mem_biUnion.1 hz
    have p1 := mult_pos.1 (mem_used.2 ⟨t, (mem_filter.1 ht).1, (mem_sdiff.1 k).1⟩)
    have n := sq_nonneg ⟪x v, x z⟫_ℝ
    split_ifs with g
    · rw [mem_single.1 g]; push_cast; linarith
    · have g1 : mult T z ≠ 1 := fun k => g (mem_single.2 k)
      have : 2 ≤ mult T z := by omega
      have : (2 : ℝ) ≤ mult T z := by exact_mod_cast this
      nlinarith
  rw [e] at a
  have c : ∑ z ∈ Q, ⟪x v, x z⟫_ℝ ^ 2 ≤ Q.card := by
    rw [card_eq_sum_ones]; push_cast
    exact sum_le_sum fun z hz => (end_lt h (mem_inter.1 hz).1).le
  have r1 : mult T v + 2 * (outer T v).card ≤ T.card + Q.card := by
    have : (mult T v : ℝ) + 2 * (outer T v).card ≤ T.card + Q.card := by linarith
    exact_mod_cast this
  refine ⟨by omega, fun lt => ?_⟩
  rcases Q.eq_empty_or_nonempty with k | k
  · rw [k, card_empty] at r1; omega
  · have c' : ∑ z ∈ Q, ⟪x v, x z⟫_ℝ ^ 2 < Q.card := by
      rw [card_eq_sum_ones]; push_cast
      exact sum_lt_sum_of_nonempty k fun z hz => end_lt h (mem_inter.1 hz).1
    have : (mult T v : ℝ) + 2 * (outer T v).card < T.card + Q.card := by linarith
    have : mult T v + 2 * (outer T v).card < T.card + Q.card := by exact_mod_cast this
    omega

end

section
variable (s : Separated T)
include s

theorem single_boundary {v : V} (h : v ∈ single T) : v ∈ boundary T := mem_boundary.2 (by rw [mem_single.1 h]; decide)

/-- At most one private mate. -/
theorem privates_le (v : V) : privates T v ≤ 1 := card_le_one.2 fun a ha b hb => by
  rw [mem_inter] at ha hb
  by_contra ab
  exact s.mates a (single_boundary s ha.2) b (single_boundary s hb.2) ab v ⟨(mate_adj ha.1).symm, (mate_adj hb.1).symm⟩

theorem privates_zero {v : V} (hv : v ∈ boundary T) : privates T v = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun a ha => by
  rw [mem_inter] at ha
  exact s.apart v hv a (single_boundary s ha.2) (mate_adj ha.1))

/-- If the boundary is not empty, there is a used ray outside it, in at least two members. -/
theorem exists_even (three : ∀ t ∈ T, t.card = 3) (b : (boundary T).Nonempty) : ∃ v ∈ used T, 2 ≤ mult T v := by
  obtain ⟨v, hv⟩ := b
  obtain ⟨t, ht, vt⟩ := mem_used.1 (boundary_used hv)
  obtain ⟨a, b, -, av, -, e⟩ := split3 (three t ht) vt
  have ta : a ∈ t := by rw [e]; simp
  have ua := mem_used.2 ⟨t, ht, ta⟩
  refine ⟨a, ua, ?_⟩
  have := mult_pos.1 ua
  have : mult T a ≠ 1 := fun k => s.apart v hv a (mem_boundary.2 (by rw [k]; decide)) (frame_adj ht vt ta av.symm)
  omega

end

/-- The sum of the multiplicities, when they are at most four. -/
theorem incidences (three : ∀ t ∈ T, t.card = 3) (le : ∀ v ∈ used T, mult T v ≤ 4) : 3 * T.card + (single T).card = 2 * (used T).card + ((boundary T).filter fun v => mult T v = 3).card + 2 * ((used T).filter fun v => mult T v = 4).card ∧
    (boundary T).card = (single T).card + ((boundary T).filter fun v => mult T v = 3).card := by
  have e3 : ((boundary T).filter fun v => mult T v = 3) = (used T).filter fun v => mult T v = 3 := by
    ext v; rw [mem_filter, mem_filter, mem_boundary, mult_pos]
    exact ⟨fun k => ⟨by omega, k.2⟩, fun k => ⟨by rw [k.2]; decide, k.2⟩⟩
  constructor
  · rw [e3, ← sum_mult three, single, card_filter, card_filter, card_filter, card_eq_sum_ones, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    have := le v hv; have := mult_pos.1 hv
    obtain k | k | k | k : mult T v = 1 ∨ mult T v = 2 ∨ mult T v = 3 ∨ mult T v = 4 := by omega
    all_goals simp [k]
  · rw [e3, single, ← card_union_of_disjoint]
    · congr 1; ext v; rw [mem_union, mem_filter, mem_filter, mem_boundary]
      constructor
      · intro k
        have u : v ∈ used T := mult_pos.2 fun e => by rw [e] at k; exact absurd k (by decide)
        have := le v u; obtain ⟨j, hj⟩ := k
        have : mult T v = 1 ∨ mult T v = 3 := by omega
        exact this.imp (fun k => ⟨u, k⟩) fun k => ⟨u, k⟩
      · rintro (k | k) <;> rw [k.2] <;> decide
    · exact disjoint_left.2 fun v h1 h2 => by have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega

/-- The parts of `Family` that hold for any separated list of bases. -/
theorem family (hx : RealRays x) (h : Bases x T) (s : Separated T) {t b p : ℕ} (c : T.card = t) (cb : (boundary T).card = b) (cp : (single T).card = p) (odd : ∀ v ∈ boundary T, mult T v = 1 ∨ mult T v = 3)
    (rest : ∀ v ∈ used T, v ∉ boundary T → mult T v = 2) : Family t b p T where
  three := h.three
  card := c
  size := cb
  odd := odd
  single := by
    rw [← cp]; congr 1; ext v; rw [mem_filter, mem_single]; exact ⟨fun k => k.2, fun k => ⟨single_boundary s (mem_single.2 k), k⟩⟩
  rest := rest
  apart := s.apart
  mates := s.mates
  square a b c d ab cd k := cd (noSquare hx.1 hx.2 a b c d ab (frame_le h k.1) (frame_le h k.2.1) (frame_le h k.2.2.1) (frame_le h k.2.2.2))

/-- **057zzay, section 2**: the table of the profiles. -/
theorem pair_rows (hx : RealRays x) (h : Bases x T) (s : Separated T) (b : (boundary T).card = 2) (n : (used T).card ≤ 24) :
    (Family 8 2 2 T ∨ Family 10 2 2 T ∨ Family 12 2 2 T ∨ Family 14 2 2 T) ∨ Family 16 2 1 T ∨ Family 16 2 0 T := by
  obtain ⟨y, u, -⟩ := unit_of hx h
  have le : ∀ v ∈ used T, mult T v ≤ 4 := fun v hv => by have := count_rays u hv; have := privates_le s v; omega
  obtain ⟨i1, i2⟩ := incidences h.three le
  have p2 : (single T).card ≤ 2 := by omega
  -- rays in four bases
  have four : ∀ v ∈ (used T).filter fun v => mult T v = 4, privates T v = 1 ∧ surplus T v = 0 := fun v hv => by
    obtain ⟨hv, m⟩ := mem_filter.1 hv
    have := count_rays u hv; have := privates_le s v; omega
  have none : ((used T).filter fun v => mult T v = 4).card = 0 := by
    by_contra k0
    have k1 : ((used T).filter fun v => mult T v = 4).card ≤ (single T).card := by
      have ex : ∀ v ∈ (used T).filter fun v => mult T v = 4, ∃ z, z ∈ mates T v ∧ z ∈ single T := fun v hv => by
        obtain ⟨z, hz⟩ := card_pos.1 (by have := (four v hv).1; rw [privates] at this; omega : 0 < (mates T v ∩ single T).card)
        exact ⟨z, mem_inter.1 hz⟩
      choose! g g1 g2 using ex
      refine card_le_card_of_injOn g (fun v hv => g2 v hv) fun v hv w hw e => ?_
      by_contra vw
      obtain ⟨r, hr, a1, a2, a3⟩ := mem_mates.1 (g1 v hv); obtain ⟨r', hr', b1, b2, b3⟩ := mem_mates.1 (g1 w hw)
      have rr : r = r' := card_le_one.1 (by have := mem_single.1 (g2 v hv); rw [mult] at this; exact this.le) r (mem_filter.2 ⟨hr, a2⟩) r' (mem_filter.2 ⟨hr', e ▸ b2⟩)
      have wm : w ∈ mates T v := mem_mates.2 ⟨r, hr, a1, rr ▸ b1, Ne.symm vw⟩
      have z := (four v hv).2; rw [surplus, sum_eq_zero_iff] at z
      have := z w wm; have := (mem_filter.1 hw).2; omega
    obtain ⟨v, hv⟩ := card_pos.1 (Nat.pos_of_ne_zero k0)
    obtain ⟨m, e⟩ := four v hv; obtain ⟨hv, r⟩ := mem_filter.1 hv
    have o := outer_add u v
    obtain ⟨c1, c2⟩ := count_bases u hv
    rw [m] at c1 c2 o; rw [r] at c1 c2 o; rw [e] at o
    have : 18 ≤ T.card := by
      by_cases p : 1 < (single T).card
      · have := c2 p; omega
      · omega
    omega
  have rest : ∀ v ∈ used T, v ∉ boundary T → mult T v = 2 := fun v hv nb => by
    have := le v hv; have := mult_pos.1 hv
    have n4 : mult T v ≠ 4 := fun k => notMem_empty v (card_eq_zero.1 none ▸ mem_filter.2 ⟨hv, k⟩)
    have : ¬Odd (mult T v) := fun k => nb (mem_boundary.2 k)
    rw [Nat.not_odd_iff_even] at this; obtain ⟨j, hj⟩ := this; omega
  have odd : ∀ v ∈ boundary T, mult T v = 1 ∨ mult T v = 3 := fun v hv => by
    have := le v (boundary_used hv); obtain ⟨j, hj⟩ := mem_boundary.1 hv; omega
  have three : (single T).card < 2 → 15 ≤ T.card + (single T).card ∧ (0 < (single T).card → 15 < T.card + (single T).card) := fun p => by
    obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < ((boundary T).filter fun v => mult T v = 3).card)
    obtain ⟨hv, r⟩ := mem_filter.1 hv
    have o := outer_add u v; have z := privates_zero s hv
    obtain ⟨c1, c2⟩ := count_bases u (boundary_used hv)
    rw [z] at c1 c2 o; rw [r] at c1 c2 o
    exact ⟨by omega, fun k => by have := c2 k; omega⟩
  obtain ⟨v, hv, v2⟩ := exists_even s h.three (card_pos.1 (by omega))
  have := count_rays u hv; have := privates_le s v
  have F := fun {t p} (c : T.card = t) (cp : (single T).card = p) => family hx h s c b cp odd rest
  obtain p | p | p : (single T).card = 2 ∨ (single T).card = 1 ∨ (single T).card = 0 := by omega
  · left
    obtain c | c | c | c : T.card = 8 ∨ T.card = 10 ∨ T.card = 12 ∨ T.card = 14 := by omega
    exacts [Or.inl (F c p), Or.inr (Or.inl (F c p)), Or.inr (Or.inr (Or.inl (F c p))), Or.inr (Or.inr (Or.inr (F c p)))]
  · have := three (by omega)
    exact Or.inr (Or.inl (F (by omega) p))
  · have := three (by omega)
    exact Or.inr (Or.inr (F (by omega) p))

/-- **057zzaz, section 1, the numbers**: three or four separated rays on at most 18 rays. -/
theorem quad_rows (hx : RealRays x) (h : Bases x T) (s : Separated T) (n : (used T).card ≤ 18) :
    ((boundary T).card = 3 → Family 7 3 3 T ∨ Family 9 3 3 T ∨ Family 11 3 3 T) ∧ ((boundary T).card = 4 → Family 6 4 4 T ∨ Family 8 4 4 T ∨ Family 10 4 4 T) ∧
    ((boundary T).Nonempty → 3 * T.card + (boundary T).card = 2 * (used T).card) := by
  obtain ⟨y, u, -⟩ := unit_of hx h
  have le : ∀ v ∈ used T, mult T v ≤ 2 := fun v hv => by
    have := count_rays u hv; have := privates_le s v
    by_contra k
    have r : mult T v = 3 := by omega
    have := privates_zero s (mem_boundary.2 (by rw [r]; decide)); omega
  obtain ⟨i1, i2⟩ := incidences h.three fun v hv => (le v hv).trans (by omega)
  have z3 : ((boundary T).filter fun v => mult T v = 3).card = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv k => by have := le v (boundary_used hv); omega)
  have z4 : ((used T).filter fun v => mult T v = 4).card = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv k => by have := le v hv; omega)
  have rest : ∀ v ∈ used T, v ∉ boundary T → mult T v = 2 := fun v hv nb => by
    have := le v hv; have := mult_pos.1 hv
    have : mult T v ≠ 1 := fun k => nb (mem_boundary.2 (by rw [k]; decide))
    omega
  have odd : ∀ v ∈ boundary T, mult T v = 1 ∨ mult T v = 3 := fun v hv => by
    have := le v (boundary_used hv); obtain ⟨j, hj⟩ := mem_boundary.1 hv; omega
  have F := fun {t b p} (c : T.card = t) (b : (boundary T).card = b) (cp : (single T).card = p) => family hx h s c b cp odd rest
  have low : (boundary T).Nonempty → 11 ≤ (used T).card := fun k => by
    obtain ⟨v, hv, v2⟩ := exists_even s h.three k
    have := count_rays u hv; have := privates_le s v; omega
  refine ⟨fun b => ?_, fun b => ?_, fun _ => by omega⟩ <;> have := low (card_pos.1 (by omega))
  · obtain c | c | c : T.card = 7 ∨ T.card = 9 ∨ T.card = 11 := by omega
    exacts [Or.inl (F c b (by omega)), Or.inr (Or.inl (F c b (by omega))), Or.inr (Or.inr (F c b (by omega)))]
  · obtain c | c | c : T.card = 6 ∨ T.card = 8 ∨ T.card = 10 := by omega
    exacts [Or.inl (F c b (by omega)), Or.inr (Or.inl (F c b (by omega))), Or.inr (Or.inr (F c b (by omega)))]

end ParityBlocks
