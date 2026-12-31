import Tetrahedra.Pattern

/-!
# From the arrangement to the lists

READ THIS.  `twoPatterns`: the theorem of 057zzbk; `reduction`: the two operations.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays NoSquare third same noSquare)
open EvenBases (mult used mem_used mult_pos)
open ListedSigns (frameGraph)
open ParityBlocks

namespace Tetrahedra

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

/-- Three different rays of a triple are all of it. -/
theorem all3 {t : Finset V} (h : t.card = 3) {a b c : V} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : t = {a, b, c} :=
  (eq_of_subset_of_card_le (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption) (by rw [h, card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩])).symm

/-- A copy from the right members and the right number of rays. -/
theorem copy_of {n : ℕ} {l : List (List (Fin n))} {f : Fin n → V} (e : T = (l.map fun s => (s.map f).toFinset).toFinset) (c : n ≤ (used T).card) : IsCopy l f T := by
  have e' : T = (fam l).image (Finset.image f) := by
    rw [e, fam]; ext t; simp only [List.mem_toFinset, List.mem_map, mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨_, ⟨s, hs, rfl⟩, by ext z; simp⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, by ext z; simp⟩
  refine ⟨?_, e'⟩
  have u : used T ⊆ univ.image f := fun v hv => by
    obtain ⟨t, ht, vt⟩ := mem_used.1 hv
    rw [e'] at ht; obtain ⟨s, -, rfl⟩ := mem_image.1 ht
    obtain ⟨i, -, rfl⟩ := mem_image.1 vt; exact mem_image_of_mem f (mem_univ i)
  have k : (univ.image f).card = (univ : Finset (Fin n)).card := le_antisymm card_image_le (by rw [card_univ, Fintype.card_fin]; exact c.trans (card_le_card u))
  exact fun a b ab => card_image_iff.1 k (mem_coe.2 (mem_univ a)) (mem_coe.2 (mem_univ b)) ab

section
variable (hx : RealRays x) (h : Bases x T) (th : Thin T)

/-- The base of a terminal. -/
theorem Link.base_ne {c d : Finset V} {v p q : V} (l : Link T c d v p q) {e : Finset V} (he : e ∈ cores T) : e ≠ {v, p, q} := fun k =>
  (mem_cores.1 he).2 v (by rw [k]; simp) l.term

include th in
/-- The base of a terminal is the only one. -/
theorem Link.uniq {c d : Finset V} {v p q : V} (l : Link T c d v p q) {t : Finset V} (ht : t ∈ T) (vt : v ∈ t) : t = {v, p, q} :=
  card_le_one.1 (th.one v l.term).le t (mem_filter.2 ⟨ht, vt⟩) _ (mem_filter.2 ⟨l.mem, by simp⟩)

include th in
/-- Rays at different cores are different. -/
theorem Link.off {c d e : Finset V} {v p q : V} (l : Link T c d v p q) (hc : c ∈ cores T) (he : e ∈ cores T) (ce : c ≠ e) : p ∉ e := fun k => by
  have := mult_le (mem_cores.1 hc).1 (mem_cores.1 he).1 l.mem l.pc k (by simp) ce (l.base_ne hc) (l.base_ne he)
  have := th.le p; omega

include th in
/-- Two links at one core have different rays there. -/
theorem Link.apart {c d d' : Finset V} {v p q v' p' q' : V} (l : Link T c d v p q) (l' : Link T c d' v' p' q') (hc : c ∈ cores T) (hd : d ∈ cores T) (hd' : d' ∈ cores T) (dd : d ≠ d') (_ : c ≠ d) (_ : c ≠ d') : p ≠ p' := fun e => by
  subst e
  by_cases k : ({v, p, q} : Finset V) = {v', p, q'}
  · have q1 : q ∈ ({v', p, q'} : Finset V) := by rw [← k]; simp
    simp only [mem_insert, mem_singleton] at q1
    rcases q1 with rfl | rfl | rfl
    · exact l.qb l'.term
    · exact l.pq rfl
    · exact l.symm.off th hd hd' dd l'.qd
  · have := mult_le (mem_cores.1 hc).1 l.mem l'.mem l.pc (by simp) (by simp) (l.base_ne hc) (l'.base_ne hc) k
    have := th.le p; omega

end

set_option maxHeartbeats 4000000 in
/-- **The theorem of 057zzbk.** -/
theorem twoPatterns : TwoPatterns := fun V _ x T hx h s n b => by
  obtain ⟨th, nums⟩ := numbers hx h s n b
  obtain ⟨c₀, c₁, c₂, c₃, n01, n02, n03, n12, n13, n23, ec, out, ⟨v0, a5, a6, l0⟩, ⟨v1, a7, a8, l1⟩, ⟨v2, a10, a9, l2⟩, ⟨v3, a11, a12, l3⟩, ⟨v4, a14, a13, l4⟩, last⟩ :=
    layout hx h s th (by omega) (by omega)
  have k0 : c₀ ∈ cores T := by rw [ec]; simp
  have k1 : c₁ ∈ cores T := by rw [ec]; simp
  have k2 : c₂ ∈ cores T := by rw [ec]; simp
  have k3 : c₃ ∈ cores T := by rw [ec]; simp
  have t0 := (mem_cores.1 k0).1; have t1 := (mem_cores.1 k1).1; have t2 := (mem_cores.1 k2).1; have t3 := (mem_cores.1 k3).1
  have e0 : c₀ = {a5, a7, a10} := all3 (h.three _ t0) l0.pc l1.pc l2.pc (l0.apart th l1 k0 k1 k2 n12 n01 n02) (l0.apart th l2 k0 k1 k3 n13 n01 n03) (l1.apart th l2 k0 k2 k3 n23 n02 n03)
  have e1 : c₁ = {a6, a11, a14} := all3 (h.three _ t1) l0.qd l3.pc l4.pc (l0.symm.apart th l3 k1 k0 k2 n02 n01.symm n12) (l0.symm.apart th l4 k1 k0 k3 n03 n01.symm n13) (l3.apart th l4 k1 k2 k3 n23 n12 n13)
  have x2 : a8 ≠ a12 := l1.symm.apart th l3.symm k2 k0 k1 n01 n02.symm n12.symm
  have x3 : a9 ≠ a13 := l2.symm.apart th l4.symm k3 k0 k1 n01 n03.symm n13.symm
  -- different terminals: their bases meet different pairs of cores
  have dv : ∀ {c d c' d' : Finset V} {v p q v' p' q' : V}, Link T c d v p q → Link T c' d' v' p' q' → c ∈ cores T → d ∈ cores T → c' ∈ cores T → d' ∈ cores T → c ≠ c' → c ≠ d' → v ≠ v' :=
    fun {c d c' d' v p q v' p' q'} l l' hc hd hc' hd' n1 n2 e => by
      have k := l'.uniq th l.mem (by rw [e]; simp)
      have p1 : p ∈ ({v', p', q'} : Finset V) := by rw [← k]; simp
      simp only [mem_insert, mem_singleton] at p1
      rcases p1 with rfl | rfl | rfl
      · exact l.pb l'.term
      · exact l.off th hc hc' n1 l'.pc
      · exact l.off th hc hd' n2 l'.qd
  have d01 : v0 ≠ v1 := dv l0.symm l1 k1 k0 k0 k2 n01.symm n12
  have d02 : v0 ≠ v2 := dv l0.symm l2 k1 k0 k0 k3 n01.symm n13
  have d03 : v0 ≠ v3 := dv l0 l3 k0 k1 k1 k2 n01 n02
  have d04 : v0 ≠ v4 := dv l0 l4 k0 k1 k1 k3 n01 n03
  have d12 : v1 ≠ v2 := dv l1.symm l2 k2 k0 k0 k3 n02.symm n23
  have d13 : v1 ≠ v3 := dv l1 l3 k0 k2 k1 k2 n01 n02
  have d14 : v1 ≠ v4 := dv l1 l4 k0 k2 k1 k3 n01 n03
  have d23 : v2 ≠ v3 := dv l2 l3 k0 k3 k1 k2 n01 n02
  have d24 : v2 ≠ v4 := dv l2 l4 k0 k3 k1 k3 n01 n03
  have d34 : v3 ≠ v4 := dv l3.symm l4 k2 k1 k1 k3 n12.symm n23
  have five : ({v0, v1, v2, v3, v4} : Finset V).card = 5 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [*]
  have sub : ({v0, v1, v2, v3, v4} : Finset V) ⊆ boundary T := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    exacts [l0.term, l1.term, l2.term, l3.term, l4.term]
  rcases nums with ⟨b5, n16, c9⟩ | ⟨b6, n18, c10⟩
  · left; refine ⟨b5, n16, c9, ?_⟩
    have eb : boundary T = {v0, v1, v2, v3, v4} := (eq_of_subset_of_card_le sub (by rw [b5, five])).symm
    have mem : ∀ t ∈ T, t = {v0, a5, a6} ∨ t = {v1, a7, a8} ∨ t = {v2, a10, a9} ∨ t = {v3, a11, a12} ∨ t = {v4, a14, a13} ∨ t = c₀ ∨ t = c₁ ∨ t = c₂ ∨ t = c₃ := fun t ht => by
      by_cases k : t ∈ cores T
      · rw [ec] at k; simp only [mem_insert, mem_singleton] at k; rcases k with k | k | k | k <;> simp only [k, true_or, or_true]
      · obtain ⟨v, hv, vt⟩ := out t ht k
        rw [eb] at hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (l0.uniq th ht vt)
        · exact Or.inr (Or.inl (l1.uniq th ht vt))
        · exact Or.inr (Or.inr (Or.inl (l2.uniq th ht vt)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (l3.uniq th ht vt))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (l4.uniq th ht vt)))))
    -- the common ray of the last two cores
    obtain ⟨z, zc, z8, z12⟩ : ∃ z ∈ c₂, z ≠ a8 ∧ z ≠ a12 := by
      by_contra k; push Not at k
      have : c₂ ⊆ {a8, a12} := fun z hz => by
        by_cases e : z = a8
        · simp [e]
        · simp [k z hz e]
      have := card_le_card this; rw [h.three _ t2] at this; have := card_le_two (a := a8) (b := a12); omega
    have zb := (mem_cores.1 k2).2 z zc
    obtain ⟨r, hr, r2⟩ := exists_mem_ne (by rw [← mult, th.two z (mem_used.2 ⟨_, t2, zc⟩) zb]; decide : 1 < (T.filter fun t => z ∈ t).card) c₂
    obtain ⟨rT, zr⟩ := mem_filter.1 hr
    have no : ∀ {c d v p q}, Link T c d v p q → c ∈ cores T → c ≠ c₂ → z ≠ p := fun {c d v p q} l hc n e => l.off th hc k2 n (e ▸ zc)
    have z5 : z ≠ a5 := no l0 k0 n02
    have z6 : z ≠ a6 := no l0.symm k1 n12
    have z7 : z ≠ a7 := no l1 k0 n02
    have z10 : z ≠ a10 := no l2 k0 n02
    have z9 : z ≠ a9 := no l2.symm k3 n23.symm
    have z11 : z ≠ a11 := no l3 k1 n12
    have z14 : z ≠ a14 := no l4 k1 n12
    have z13 : z ≠ a13 := no l4.symm k3 n23.symm
    have w0 : z ≠ v0 := fun e => zb (e ▸ l0.term)
    have w1 : z ≠ v1 := fun e => zb (e ▸ l1.term)
    have w2 : z ≠ v2 := fun e => zb (e ▸ l2.term)
    have w3 : z ≠ v3 := fun e => zb (e ▸ l3.term)
    have w4 : z ≠ v4 := fun e => zb (e ▸ l4.term)
    have z3 : z ∈ c₃ := by
      rcases mem r rT with e | e | e | e | e | e | e | e | e
      · rw [e] at zr; simp [w0, z5, z6] at zr
      · rw [e] at zr; simp [w1, z7, z8] at zr
      · rw [e] at zr; simp [w2, z10, z9] at zr
      · rw [e] at zr; simp [w3, z11, z12] at zr
      · rw [e] at zr; simp [w4, z14, z13] at zr
      · rw [e, e0] at zr; simp [z5, z7, z10] at zr
      · rw [e, e1] at zr; simp [z6, z11, z14] at zr
      · exact absurd e r2
      · exact e ▸ zr
    have e2 : c₂ = {a8, a12, z} := all3 (h.three _ t2) l1.qd l3.qd zc x2 z8.symm z12.symm
    have e3 : c₃ = {a9, a13, z} := all3 (h.three _ t3) l2.qd l4.qd z3 x3 z9.symm z13.symm
    refine ⟨![v0, v1, v2, v3, v4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, z], copy_of ?_ (by omega), ?_⟩
    · have e : (nine.map fun s => (s.map ![v0, v1, v2, v3, v4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, z]).toFinset) =
          [{v0, a5, a6}, {v1, a7, a8}, {v2, a9, a10}, {v3, a11, a12}, {v4, a13, a14}, {a5, a7, a10}, {a6, a11, a14}, {a8, a12, z}, {a9, a13, z}] := by simp [nine]
      rw [e, pair_comm a9 a10, pair_comm a13 a14, ← e0, ← e1, ← e2, ← e3]
      ext t; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨mem t, ?_⟩
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [l0.mem, l1.mem, l2.mem, l3.mem, l4.mem, t0, t1, t2, t3]
    · rw [eb]; simp [ends5]
  · right; refine ⟨b6, n18, c10, ?_⟩
    obtain ⟨v5, a15, a16, l5⟩ := last b6
    have g0 : v0 ≠ v5 := dv l0 l5 k0 k1 k2 k3 n02 n03
    have g1 : v1 ≠ v5 := dv l1 l5 k0 k2 k2 k3 n02 n03
    have g2 : v2 ≠ v5 := dv l2 l5 k0 k3 k2 k3 n02 n03
    have g3 : v3 ≠ v5 := dv l3 l5 k1 k2 k2 k3 n12 n13
    have g4 : v4 ≠ v5 := dv l4 l5 k1 k3 k2 k3 n12 n13
    have e2 : c₂ = {a8, a12, a15} := all3 (h.three _ t2) l1.qd l3.qd l5.pc x2 (l1.symm.apart th l5 k2 k0 k3 n03 n02.symm n23) (l3.symm.apart th l5 k2 k1 k3 n13 n12.symm n23)
    have e3 : c₃ = {a9, a13, a16} := all3 (h.three _ t3) l2.qd l4.qd l5.qd x3 (l2.symm.apart th l5.symm k3 k0 k2 n02 n03.symm n23.symm) (l4.symm.apart th l5.symm k3 k1 k2 n12 n13.symm n23.symm)
    have nm : v5 ∉ ({v0, v1, v2, v3, v4} : Finset V) := by simp [g0.symm, g1.symm, g2.symm, g3.symm, g4.symm]
    have eb : boundary T = insert v5 {v0, v1, v2, v3, v4} := (eq_of_subset_of_card_le (insert_subset l5.term sub) (by rw [b6, card_insert_of_notMem nm, five])).symm
    have mem : ∀ t ∈ T, t = {v0, a5, a6} ∨ t = {v1, a7, a8} ∨ t = {v2, a10, a9} ∨ t = {v3, a11, a12} ∨ t = {v4, a14, a13} ∨ t = c₀ ∨ t = c₁ ∨ t = c₂ ∨ t = c₃ ∨ t = {v5, a15, a16} := fun t ht => by
      by_cases k : t ∈ cores T
      · rw [ec] at k; simp only [mem_insert, mem_singleton] at k; rcases k with k | k | k | k <;> simp only [k, true_or, or_true]
      · obtain ⟨v, hv, vt⟩ := out t ht k
        rw [eb] at hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [l5.uniq th ht vt, true_or, or_true]
        · simp only [l0.uniq th ht vt, true_or, or_true]
        · simp only [l1.uniq th ht vt, true_or, or_true]
        · simp only [l2.uniq th ht vt, true_or, or_true]
        · simp only [l3.uniq th ht vt, true_or, or_true]
        · simp only [l4.uniq th ht vt, true_or, or_true]
    refine ⟨![v0, v1, v2, v3, v4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, v5], copy_of ?_ (by omega), ?_⟩
    · have e : (six.map fun s => (s.map ![v0, v1, v2, v3, v4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, v5]).toFinset) =
          [{v0, a5, a6}, {v1, a7, a8}, {v2, a9, a10}, {v3, a11, a12}, {v4, a13, a14}, {a5, a7, a10}, {a6, a11, a14}, {a8, a12, a15}, {a9, a13, a16}, {a15, a16, v5}] := by simp [six]
      have r : ({a15, a16, v5} : Finset V) = {v5, a15, a16} := by ext z; simp only [mem_insert, mem_singleton]; tauto
      rw [e, r, pair_comm a9 a10, pair_comm a13 a14, ← e0, ← e1, ← e2, ← e3]
      ext t; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨mem t, ?_⟩
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [l0.mem, l1.mem, l2.mem, l3.mem, l4.mem, t0, t1, t2, t3, l5.mem]
    · rw [eb]; ext z; simp [ends6]; tauto

theorem used_sub {T' : Finset (Finset V)} (s : T' ⊆ T) : used T' ⊆ used T := fun v hv => by
  obtain ⟨t, ht, k⟩ := mem_used.1 hv; exact mem_used.2 ⟨t, s ht, k⟩

/-- **The reduction.** -/
theorem reduction : Reduction := fun V _ x T => by
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hx h n b
    have go : ∀ T' ⊂ T, Step T T' → (boundary T').card ≤ 5 → ∃ T'' ⊆ T, Relation.ReflTransGen Step T T'' ∧ ((boundary T'').card ≤ 4 ∨ ∃ f, IsCopy nine f T'' ∧ boundary T'' = ends5.image f) := fun T' ss st b' => by
      rcases Nat.lt_or_ge (boundary T').card 5 with k | k
      · exact ⟨T', ss.subset, .single st, Or.inl (by omega)⟩
      · obtain ⟨T'', s'', r, e⟩ := ih T' ss hx (h.sub ss.subset) ((card_le_card (used_sub ss.subset)).trans n) (by omega)
        exact ⟨T'', s''.trans ss.subset, .head st r, e⟩
    by_cases one : ∀ r ∈ T, (boundary T ∩ r).card ≤ 1
    · have ap : ∀ v ∈ boundary T, ∀ w ∈ boundary T, ¬(frameGraph T).Adj v w := by
        rintro v hv w hw ⟨vw, t, ht, vt, wt⟩
        exact vw (card_le_one.1 (one t ht) v (mem_inter.2 ⟨hv, vt⟩) w (mem_inter.2 ⟨hw, wt⟩))
      by_cases m : ∀ v ∈ boundary T, ∀ w ∈ boundary T, v ≠ w → ∀ u, ¬((frameGraph T).Adj v u ∧ (frameGraph T).Adj w u)
      · rcases twoPatterns V x T hx h ⟨ap, m⟩ n (by omega) with ⟨-, -, -, f, c, e⟩ | ⟨k, -⟩
        · exact ⟨T, Subset.rfl, .refl, Or.inr ⟨f, c, e⟩⟩
        · omega
      · push Not at m
        obtain ⟨v, hv, w, hw, vw, u, h1, h2⟩ := m
        obtain ⟨s, hs, t, ht, a, b', es, et, ab, ha, hb, -, -, -, -, -, e⟩ := swap (noSquare hx.1 hx.2) h hv hw vw ap h1 h2
        have card : (boundary ((T.erase s).erase t)).card = (boundary T).card := by
          have w1 : w ∈ (boundary T).erase v := mem_erase.2 ⟨vw.symm, hw⟩
          have c1 := card_erase_add_one hv; have c2 := card_erase_add_one w1
          rw [e, card_insert_of_notMem, card_insert_of_notMem]
          · omega
          · exact fun k => hb (mem_of_mem_erase (mem_of_mem_erase k))
          · rw [mem_insert, not_or]; exact ⟨ab, fun k => ha (mem_of_mem_erase (mem_of_mem_erase k))⟩
        exact go _ (_root_.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hs)) (.exchange T s t v w u a b' hs (mem_of_mem_erase ht) (ne_of_mem_erase ht).symm hv hw vw es et one e card) (by omega)
    · push Not at one
      obtain ⟨t, ht, k⟩ := one
      refine go _ (erase_ssubset ht) (.drop T t ht k) ?_
      have := symm_card (boundary T) t
      rw [boundary_erase ht]; have := h.three t ht; omega

end Tetrahedra
