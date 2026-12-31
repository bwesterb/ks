import ThreeTerminals.Table
import SevenApart.Forced
import BowTies.Space

/-! # The three short clauses (section 1) and the bound of five bases (section 2) -/

open scoped InnerProductSpace
open TriangleRules Cutting Exchange

namespace ThreeTerminals

variable {V : Type} {x : V → E} {m : Fin 3 → V}

/-- The number of 1s of a string. -/
def wt (s : Fin 3 → Bool) : ℕ := (if s 0 then 1 else 0) + (if s 1 then 1 else 0) + if s 2 then 1 else 0

/-! ### Full pair projections -/

theorem FullPairs.ne (h : FullPairs x m) {i j : Fin 3} (hij : i ≠ j) : m i ≠ m j := fun e => by
  obtain ⟨s, ⟨c, -, hs⟩, h1, h2⟩ := h i j hij true false
  have := (hs j).2 (e ▸ (hs i).1 h1)
  rw [h2] at this; exact absurd this (by decide)

theorem FullPairs.injective (h : FullPairs x m) : Function.Injective m := fun i j e => by
  by_contra hij; exact h.ne hij e

/-- **The marks are pairwise not at a right angle.** -/
theorem FullPairs.not_orth (h : FullPairs x m) {i j : Fin 3} (hij : i ≠ j) : ⟪x (m i), x (m j)⟫_ℝ ≠ 0 := by
  obtain ⟨s, ⟨c, hc, hs⟩, h1, h2⟩ := h i j hij true true
  exact hc.noRightAngle _ ((hs i).1 h1) _ ((hs j).1 h2) (h.ne hij)

/-- Permuting the marks. -/
theorem FullPairs.perm (h : FullPairs x m) (σ : Equiv.Perm (Fin 3)) : FullPairs x (m ∘ σ) := fun i j hij p q => by
  obtain ⟨s, ⟨c, hc, hs⟩, h1, h2⟩ := h (σ i) (σ j) (σ.injective.ne hij) p q
  exact ⟨s ∘ σ, ⟨c, hc, fun k => hs (σ k)⟩, h1, h2⟩

theorem typ_perm (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : s ∘ σ ∈ typ x (m ∘ σ) ↔ s ∈ typ x m := by
  constructor
  · rintro ⟨c, hc, hs⟩
    exact ⟨c, hc, fun i => by simpa using hs (σ.symm i)⟩
  · rintro ⟨c, hc, hs⟩
    exact ⟨c, hc, fun i => hs (σ i)⟩

/-- A ray outside all bases can be set to 0. -/
theorem drop {c : Set V} (hc : IsColouring x Set.univ c) {z : V} (hz : ∀ t, IsBase x t → z ∉ t) :
    IsColouring x Set.univ (c \ {z}) :=
  isColouring_of (fun _ _ => trivial) (fun a ha b hb => hc.noRightAngle a ha.1 b hb.1) fun t ht _ => by
    obtain ⟨a, ⟨ha, hac⟩, -⟩ := hc.base t ht fun _ _ => trivial
    exact ⟨a, ha, hac, fun e => hz t ht (e ▸ ha)⟩

/-- If a string is missing, but occurs after the bit at `i` is changed from 0 to 1, then the mark `i` lies in a base. -/
theorem in_base (h : Function.Injective m) {s : Fin 3 → Bool} (hs : s ∉ typ x m) {i : Fin 3} (h0 : s i = false)
    {s' : Fin 3 → Bool} (hs' : s' ∈ typ x m) (he : ∀ j, j ≠ i → s' j = s j) : ∃ t, IsBase x t ∧ m i ∈ t := by
  by_contra hno
  push Not at hno
  obtain ⟨c, hc, hb⟩ := hs'
  apply hs
  refine ⟨_, drop hc (z := m i) hno, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; simp [h0]
  · rw [← he j hj, hb]
    exact ⟨fun h' => ⟨h', fun e => hj (h e)⟩, fun h' => h'.1⟩

/-! ### 111 -/

/-- **A set `M` of rays, no two at a right angle, that are never all 1 leaves a whole base outside.**  Any number of rays; the text
has three. -/
theorem all_ones {M : Set V} (hM : NoRightAngle x M) (h : ¬∃ c, IsColouring x Set.univ c ∧ M ⊆ c) :
    ∃ t, IsBase x t ∧ ∀ a ∈ t, a ∉ M := by
  by_contra hno
  push Not at hno
  exact h ⟨M, isColouring_of (fun _ _ => trivial) hM fun t ht _ => hno t ht, le_rfl⟩

theorem mem_bases [Fintype V] {t : Finset V} : t ∈ bases x ↔ IsBase x t := by classical simp [bases]

theorem card_bases_pos [Fintype V] {t : Finset V} (ht : IsBase x t) : 1 ≤ (bases x).card :=
  Finset.card_pos.2 ⟨t, mem_bases.2 ht⟩

/-- `k` rays that are never all 1: at least `k + 3` rays. -/
theorem all_ones_card [Fintype V] {M : Finset V} (hM : NoRightAngle x M) (h : ¬∃ c, IsColouring x Set.univ c ∧ (M : Set V) ⊆ c) :
    1 ≤ (bases x).card ∧ M.card + 3 ≤ Fintype.card V := by
  classical
  obtain ⟨t, ht, hd⟩ := all_ones hM h
  refine ⟨card_bases_pos ht, ?_⟩
  rw [← (isBase_iff.1 ht).1, ← Finset.card_union_of_disjoint (Finset.disjoint_right.2 fun a ha hb => hd a ha (by simpa using hb))]
  exact Finset.card_le_univ _

theorem marks_card [DecidableEq V] (h : FullPairs x m) : (Finset.univ.image m).card = 3 := by
  rw [Finset.card_image_of_injective _ h.injective]; rfl

theorem lower111 [Fintype V] (h : FullPairs x m) (h1 : s111 ∉ typ x m) : 1 ≤ (bases x).card ∧ 6 ≤ Fintype.card V := by
  classical
  have := all_ones_card (x := x) (M := Finset.univ.image m) (by
    intro a ha b hb hab
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact h.not_orth fun e => hab (by rw [e])) (by
    rintro ⟨c, hc, hs⟩
    refine h1 ⟨c, hc, fun i => ⟨fun _ => hs (by simp), fun _ => by fin_cases i <;> rfl⟩⟩)
  rwa [marks_card h] at this

/-! ### 110 -/

theorem lower110 [Fintype V] (h : FullPairs x m) (h1 : s110 ∉ typ x m) : 1 ≤ (bases x).card ∧ 5 ≤ Fintype.card V := by
  classical
  obtain ⟨s, hs, e0, e1⟩ := h 0 1 (by decide) true true
  obtain ⟨t, ht, ht2⟩ := in_base h.injective h1 (i := 2) rfl hs (by
    intro j hj; fin_cases j
    exacts [e0, e1, absurd rfl hj])
  refine ⟨card_bases_pos ht, ?_⟩
  have o := (isBase_iff.1 ht).2
  have n0 : m 0 ∉ t := fun h' => h.not_orth (i := 0) (j := 2) (by decide) (o _ h' _ ht2 (h.ne (by decide)))
  have n1 : m 1 ∉ insert (m 0) t := by
    rw [Finset.mem_insert, not_or]
    exact ⟨h.ne (by decide), fun h' => h.not_orth (i := 1) (j := 2) (by decide) (o _ h' _ ht2 (h.ne (by decide)))⟩
  have : (insert (m 1) (insert (m 0) t)).card = 5 := by
    rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n0, (isBase_iff.1 ht).1]
  rw [← this]; exact Finset.card_le_univ _

/-! ### 100 -/

/-- Two rays at right angles to the same two rays of a base are the third ray. -/
theorem same_third (hx : IsRays x) {a b y z : V} (ab : ⟪x a, x b⟫_ℝ = 0) (ya : ⟪x y, x a⟫_ℝ = 0) (yb : ⟪x y, x b⟫_ℝ = 0)
    (za : ⟪x z, x a⟫_ℝ = 0) (zb : ⟪x z, x b⟫_ℝ = 0) : z = y := by
  by_contra hne
  obtain ⟨r, e⟩ := BowTies.third (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero y) ab (BowTies.sym0 ya) (BowTies.sym0 yb) za zb
  exact hx.not_parallel y z (Ne.symm hne) r e

theorem lower100 [Fintype V] (hx : IsRays x) (h : FullPairs x m) (h1 : s100 ∉ typ x m) :
    2 ≤ (bases x).card ∧ 7 ≤ Fintype.card V := by
  classical
  -- both other marks lie in a base
  obtain ⟨t, ht, hy⟩ : ∃ t, IsBase x t ∧ m 1 ∈ t := by
    obtain ⟨s, hs, e0, e1⟩ := h 0 2 (by decide) true false
    exact in_base h.injective h1 (i := 1) rfl hs (by intro j hj; fin_cases j; exacts [e0, absurd rfl hj, e1])
  obtain ⟨u, hu, hz⟩ : ∃ t, IsBase x t ∧ m 2 ∈ t := by
    obtain ⟨s, hs, e0, e1⟩ := h 0 1 (by decide) true false
    exact in_base h.injective h1 (i := 2) rfl hs (by intro j hj; fin_cases j; exacts [e0, e1, absurd rfl hj])
  obtain ⟨t3, ot⟩ := isBase_iff.1 ht
  obtain ⟨u3, ou⟩ := isBase_iff.1 hu
  have yz := h.not_orth (i := 1) (j := 2) (by decide)
  have xy := h.not_orth (i := 0) (j := 1) (by decide)
  have xz := h.not_orth (i := 0) (j := 2) (by decide)
  have nyz : m 1 ≠ m 2 := h.ne (by decide)
  have nxy : m 0 ≠ m 1 := h.ne (by decide)
  have nxz : m 0 ≠ m 2 := h.ne (by decide)
  have hzt : m 2 ∉ t := fun h' => yz (ot _ hy _ h' nyz)
  have hyu : m 1 ∉ u := fun h' => yz (ou _ h' _ hz nyz)
  have hxt : m 0 ∉ t := fun h' => xy (ot _ h' _ hy nxy)
  have hxu : m 0 ∉ u := fun h' => xz (ou _ h' _ hz nxz)
  have htu : t ≠ u := fun e => hzt (e ▸ hz)
  refine ⟨?_, ?_⟩
  · have : ({t, u} : Finset (Finset V)).card = 2 := Finset.card_pair htu
    rw [← this]
    refine Finset.card_le_card fun s hs => ?_
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact mem_bases.2 ht
    · rw [Finset.mem_singleton.1 hs]; exact mem_bases.2 hu
  by_contra hc
  push Not at hc
  -- at most six rays: the bases share a ray `b`, and nothing else is there
  have c1 : (insert (m 0) (t ∪ u)).card = (t ∪ u).card + 1 := Finset.card_insert_of_notMem (by simp [hxt, hxu])
  have c2 := Finset.card_union_add_card_inter t u
  have c3 := Finset.card_le_univ (insert (m 0) (t ∪ u))
  obtain ⟨b, hb⟩ : (t ∩ u).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨hbt, hbu⟩ := Finset.mem_inter.1 hb
  have by' : b ≠ m 1 := fun e => hyu (e ▸ hbu)
  have bz' : b ≠ m 2 := fun e => hzt (e ▸ hbt)
  obtain ⟨a, ha⟩ : ((t.erase (m 1)).erase b).Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨by', hbt⟩), Finset.card_erase_of_mem hy]; omega)
  obtain ⟨d, hd⟩ : ((u.erase (m 2)).erase b).Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨bz', hbu⟩), Finset.card_erase_of_mem hz]; omega)
  simp only [Finset.mem_erase] at ha hd
  obtain ⟨ab, ay, hat⟩ := ha
  obtain ⟨db, dz, hdu⟩ := hd
  have et : t = {m 1, a, b} := (Finset.eq_of_subset_of_card_le (by
    intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl <;> assumption) (by
    rw [t3, Finset.card_eq_three.2 ⟨m 1, a, b, ay.symm, by'.symm, ab, rfl⟩])).symm
  have eu : u = {m 2, d, b} := (Finset.eq_of_subset_of_card_le (by
    intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl | rfl <;> assumption) (by
    rw [u3, Finset.card_eq_three.2 ⟨m 2, d, b, dz.symm, bz'.symm, db, rfl⟩])).symm
  have oab := ot _ hat _ hbt ab
  have oya := ot _ hy _ hat ay.symm
  have oyb := ot _ hy _ hbt by'.symm
  have odb := ou _ hdu _ hbu db
  have ozd := ou _ hz _ hdu dz.symm
  have ozb := ou _ hz _ hbu bz'.symm
  have dy : d ≠ m 1 := fun e => hyu (e ▸ hdu)
  have oad : ⟪x a, x d⟫_ℝ ≠ 0 := fun e => dy (same_third hx oab oya oyb (BowTies.sym0 e) odb)
  have nad : a ≠ d := fun e => oad (by
    exfalso
    have := same_third hx odb ozd ozb (y := m 2) (z := m 1) (by rw [← e]; exact oya) oyb
    exact nyz this)
  have all : ∀ v, v = m 0 ∨ v = m 1 ∨ v = a ∨ v = b ∨ v = m 2 ∨ v = d := by
    intro v
    by_contra hv
    have : v ∉ insert (m 0) (t ∪ u) := by rw [et, eu]; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
    have := Finset.card_insert_of_notMem this
    have := Finset.card_le_univ (insert v (insert (m 0) (t ∪ u)))
    have : (t ∩ u).card ≤ 1 := Finset.card_le_one.2 fun p hp q hq => by
      by_contra hpq
      obtain ⟨p1, p2⟩ := Finset.mem_inter.1 hp
      obtain ⟨q1, q2⟩ := Finset.mem_inter.1 hq
      obtain ⟨w, hw⟩ : ((u.erase p).erase q).Nonempty := Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hpq, q2⟩), Finset.card_erase_of_mem p2]; omega)
      simp only [Finset.mem_erase] at hw
      obtain ⟨w', hw'⟩ : ((t.erase p).erase q).Nonempty := Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hpq, q1⟩), Finset.card_erase_of_mem p1]; omega)
      simp only [Finset.mem_erase] at hw'
      have e := same_third hx (ot _ p1 _ q1 hpq) (ou _ hw.2.2 _ p2 hw.2.1) (ou _ hw.2.2 _ q2 hw.1)
        (ot _ hw'.2.2 _ p1 hw'.2.1) (ot _ hw'.2.2 _ q1 hw'.1)
      apply htu
      have k : ∀ s : Finset V, s.card = 3 → p ∈ s → q ∈ s → w ∈ s → s = {p, q, w} := fun s hs hp hq hw' =>
        (Finset.eq_of_subset_of_card_le (by
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl | rfl <;> assumption) (by
          rw [hs, Finset.card_eq_three.2 ⟨p, q, w, hpq, hw.2.1.symm, hw.1.symm, rfl⟩])).symm
      rw [k t t3 p1 q1 (e ▸ hw'.2.2), k u u3 p2 q2 hw.2.2]
    omega
  have xa : m 0 ≠ a := fun e => hxt (e ▸ hat)
  have xb : m 0 ≠ b := fun e => hxt (e ▸ hbt)
  have xd : m 0 ≠ d := fun e => hxu (e ▸ hdu)
  have az : a ≠ m 2 := fun e => hzt (e ▸ hat)
  have str100 : ∀ i, s100 i = true ↔ i = 0 := by decide
  by_cases hxb : ⟪x (m 0), x b⟫_ℝ = 0
  · -- select x, a, c
    have oxa : ⟪x (m 0), x a⟫_ℝ ≠ 0 := fun e => nxy (same_third hx oab oya oyb e hxb)
    have oxd : ⟪x (m 0), x d⟫_ℝ ≠ 0 := fun e => nxz (same_third hx odb ozd ozb e hxb)
    refine h1 ⟨{m 0, a, d}, isColouring_of (fun _ _ => trivial) ?_ ?_, ?_⟩
    · rintro p hp q hq hpq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> first
        | exact absurd rfl hpq
        | assumption
        | (rwa [real_inner_comm])
    · intro s hs _
      by_contra hno
      push Not at hno
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hno
      have : s ⊆ {m 1, m 2, b} := fun v hv => by
        have := hno v hv; have := all v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have e := Finset.eq_of_subset_of_card_le this (by rw [(isBase_iff.1 hs).1]; exact Finset.card_le_three)
      exact yz ((isBase_iff.1 hs).2 _ (by rw [e]; simp) _ (by rw [e]; simp) nyz)
    · intro i
      rw [str100, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases i
      · simp
      · simp [nxy.symm, ay.symm, dy.symm]
      · simp [nxz.symm, az.symm, dz.symm]
  · refine h1 ⟨{m 0, b}, isColouring_of (fun _ _ => trivial) ?_ ?_, ?_⟩
    · rintro p hp q hq hpq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> first
        | exact absurd rfl hpq
        | assumption
        | (rwa [real_inner_comm])
    · intro s hs _
      by_contra hno
      push Not at hno
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hno
      obtain ⟨s3, os⟩ := isBase_iff.1 hs
      have sub : s ⊆ {m 1, a, m 2, d} := fun v hv => by
        have := hno v hv; have := all v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have had : a ∈ s ∧ d ∈ s := by
        by_contra hn
        have hyz : ¬(m 1 ∈ s ∧ m 2 ∈ s) := fun h' => yz (os _ h'.1 _ h'.2 nyz)
        have : s.card ≤ 2 := by
          have h4 : ∃ p q, s ⊆ {p, q} := by
            by_cases k1 : m 1 ∈ s <;> by_cases k2 : a ∈ s
            · exact ⟨m 1, a, fun v hv => by
                have := sub hv; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with r | r | r | r
                exacts [Or.inl r, Or.inr r, absurd ⟨k1, r ▸ hv⟩ hyz, absurd ⟨k2, r ▸ hv⟩ hn]⟩
            · exact ⟨m 1, d, fun v hv => by
                have := sub hv; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with r | r | r | r
                exacts [Or.inl r, absurd (r ▸ hv) k2, absurd ⟨k1, r ▸ hv⟩ hyz, Or.inr r]⟩
            · exact ⟨a, m 2, fun v hv => by
                have := sub hv; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with r | r | r | r
                exacts [absurd (r ▸ hv) k1, Or.inl r, Or.inr r, absurd ⟨k2, r ▸ hv⟩ hn]⟩
            · exact ⟨m 2, d, fun v hv => by
                have := sub hv; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with r | r | r | r
                exacts [absurd (r ▸ hv) k1, absurd (r ▸ hv) k2, Or.inl r, Or.inr r]⟩
          obtain ⟨p, q, h4⟩ := h4
          exact (Finset.card_le_card h4).trans Finset.card_le_two
        omega
      exact oad (os _ had.1 _ had.2 nad)
    · intro i
      rw [str100, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases i
      · simp
      · simp [nxy.symm, by'.symm]
      · simp [nxz.symm, bz'.symm]

/-! ### 000: five bases -/

/-- **Four required bases never force one of three marks.**  `F` is any list of at most four bases (more bases may exist), the
marks are pairwise not at a right angle; the rays may be infinite in number.  From `four_triples` (027e). -/
theorem four_bases (hx : IsRays x) (hm : ∀ i j, i ≠ j → ⟪x (m i), x (m j)⟫_ℝ ≠ 0) (F : Finset (Finset V))
    (hF : ∀ t ∈ F, IsBase x t) (h4 : F.card ≤ 4) :
    ∃ c : Set V, NoRightAngle x c ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ c) ∧ ∀ i, m i ∉ c := by
  classical
  obtain ⟨c, c1, c2, c3⟩ := SevenApart.four_triples (SevenApart.noSquare hx) F hF h4 {v | ∀ i, v ≠ m i} (by
    intro t ht
    obtain ⟨t3, ot⟩ := isBase_iff.1 (hF t ht)
    -- at most one mark lies in `t`
    have one : (t.filter fun v => ∃ i, v = m i).card ≤ 1 := Finset.card_le_one.2 fun p hp q hq => by
      obtain ⟨p1, i, rfl⟩ := Finset.mem_filter.1 hp
      obtain ⟨q1, j, rfl⟩ := Finset.mem_filter.1 hq
      by_contra hne
      exact hm i j (fun e => hne (by rw [e])) (ot _ p1 _ q1 hne)
    have two := Finset.card_filter_add_card_filter_not (s := t) fun v => ∃ i, v = m i
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (t.filter fun v => ¬∃ i, v = m i).card by omega)
    simp only [Finset.mem_filter, not_exists] at ha hb
    exact ⟨a, ha.1, b, hb.1, hab, ha.2, hb.2⟩)
  exact ⟨c, fun a ha b hb hab e => c2 a ha b hb ⟨hab, e⟩, c3, fun i hi => c1 hi i rfl⟩

/-- **To exclude 000 one needs five bases**; only "the marks are pairwise not at a right angle" is used. -/
theorem lower000_bases' [Fintype V] (hx : IsRays x) (hm : ∀ i j, i ≠ j → ⟪x (m i), x (m j)⟫_ℝ ≠ 0) (h0 : s000 ∉ typ x m) :
    5 ≤ (bases x).card := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨c, c1, c2, c3⟩ := four_bases hx hm (bases x) (fun t ht => mem_bases.1 ht) (by omega)
  refine h0 ⟨c, isColouring_of (fun _ _ => trivial) c1 fun t ht _ => c2 t (mem_bases.2 ht), fun i => ?_⟩
  exact ⟨fun h => by fin_cases i <;> exact absurd h (by decide), fun h => absurd h (c3 i)⟩

theorem lower000_bases [Fintype V] (hx : IsRays x) (h : FullPairs x m) (h0 : s000 ∉ typ x m) : 5 ≤ (bases x).card :=
  lower000_bases' hx (fun _ _ => h.not_orth) h0

end ThreeTerminals
