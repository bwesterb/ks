import SinksCandidates.Statement
import SharedOnce.Core

/-!
# The graph of bases: (6), and the impossible subgraphs `(8, 10)`, `(9, 12)`

For `(8, 10)`: removing a base with at most one centre violates (6), so the degrees are 2 and 3, four of each; the ball of radius two around
a base of degree three has at most eight bases, so at most one of its neighbours has degree three; counting makes this exactly one.  This is
the configuration of obstruction A.  For `(9, 12)`: removing a base of degree at most two gives `(8, 10)` or violates (6).
-/

open scoped InnerProductSpace

namespace SinksCandidates

open Classical TriangleRules SharedOnce
open NoFourfold (Covered Shared through)
open FlatBudget (Flat mem_through shared_iff covered_iff)

/-! ### 1. Graphs without triangles and four-cycles -/

section Graph
variable {W : Type} {H : SimpleGraph W} {S : Finset W}

lemma Thin.sub (h : Thin H S) {S' : Finset W} (hs : S' ⊆ S) : Thin H S' :=
  ⟨fun a ha b hb c hc => h.three a (hs ha) b (hs hb) c (hs hc),
    fun a ha b hb c hc d hd => h.four a (hs ha) b (hs hb) c (hs hc) d (hs hd)⟩

lemma sum_nb (f : W → ℕ) : ∑ a ∈ S, ∑ b ∈ nb H S a, f b = ∑ b ∈ S, (nb H S b).card * f b := by
  have : ∀ b ∈ S, (nb H S b).card * f b = ∑ a ∈ nb H S b, f b := fun b _ => by rw [Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl this]
  exact Finset.sum_comm' fun a b => by simp only [mem_nb]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3.symm⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3.symm⟩⟩

/-- **(6)**, with `2e` the sum of the degrees. -/
theorem moore (h : Thin H S) : (∑ a ∈ S, (nb H S a).card) ^ 2 ≤ S.card ^ 2 * (S.card - 1) := by
  have b := Finset.sum_le_card_nsmul S (fun a => 1 + ∑ b ∈ nb H S a, (nb H S b).card) S.card fun a ha =>
    ball h subset_rfl (fun b _ => Finset.filter_subset _ _) ha
  rw [Finset.sum_add_distrib, sum_nb, Finset.sum_const, smul_eq_mul, mul_one, smul_eq_mul] at b
  have c := sq_sum_le_card_mul_sum_sq (s := S) (f := fun a => ((nb H S a).card : ℤ))
  have e : ∑ a ∈ S, ((nb H S a).card : ℤ) ^ 2 = ((∑ a ∈ S, (nb H S a).card * (nb H S a).card : ℕ) : ℤ) := by
    push_cast; exact Finset.sum_congr rfl fun a _ => sq _
  rw [e] at c
  have c' : (∑ a ∈ S, (nb H S a).card) ^ 2 ≤ S.card * ∑ a ∈ S, (nb H S a).card * (nb H S a).card := by exact_mod_cast c
  refine c'.trans ?_
  rw [sq, mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  rw [Nat.mul_sub, mul_one]; omega

/-- Removing a vertex. -/
lemma sum_erase {W : Type} [DecidableEq W] {H : SimpleGraph W} {S : Finset W} {a : W} (ha : a ∈ S) :
    ∑ b ∈ S.erase a, (nb H (S.erase a) b).card + 2 * (nb H S a).card = ∑ b ∈ S, (nb H S b).card := by
  have e : ∀ b ∈ S.erase a, (nb H S b).card = (nb H (S.erase a) b).card + if H.Adj a b then 1 else 0 := by
    intro b hb
    have : nb H (S.erase a) b = (nb H S b).erase a := by ext c; simp only [mem_nb, Finset.mem_erase]; tauto
    rw [this]
    split_ifs with h
    · rw [Finset.card_erase_add_one (mem_nb.2 ⟨ha, h.symm⟩)]
    · rw [Finset.erase_eq_of_notMem fun h' => h (mem_nb.1 h').2.symm, add_zero]
  rw [← Finset.add_sum_erase S _ ha, Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have : (S.erase a).filter (fun b => H.Adj a b) = nb H S a := by
    ext b; simp only [mem_nb, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h2.ne', h1⟩, h2⟩⟩
  rw [this]; omega

/-- **The only shape with 8 vertices and 10 edges**: two edges `a a'`, `b b'` joined by all four paths of length two. -/
theorem eight (h : Thin H S) (h3 : ∀ a ∈ S, (nb H S a).card ≤ 3) (h8 : S.card = 8) (h10 : ∑ a ∈ S, (nb H S a).card = 20) :
    ∃ a ∈ S, ∃ a' ∈ S, ∃ b ∈ S, ∃ b' ∈ S, ∃ l₁ ∈ S, ∃ l₂ ∈ S, ∃ m₁ ∈ S, ∃ m₂ ∈ S, H.Adj a a' ∧ H.Adj b b' ∧
      H.Adj a l₁ ∧ H.Adj a l₂ ∧ H.Adj a' m₁ ∧ H.Adj a' m₂ ∧ H.Adj l₁ b ∧ H.Adj l₂ b' ∧ H.Adj m₁ b ∧ H.Adj m₂ b' ∧
      [a, a', b, b', l₁, l₂, m₁, m₂].Nodup := by
  have h2 : ∀ a ∈ S, 2 ≤ (nb H S a).card := by
    intro a ha
    by_contra hc
    have e := sum_erase (H := H) ha
    have m := moore (Thin.sub h (Finset.erase_subset a S))
    rw [Finset.card_erase_of_mem ha, h8] at m
    have : 18 ≤ ∑ b ∈ S.erase a, (nb H (S.erase a) b).card := by omega
    have := Nat.pow_le_pow_left this 2
    omega
  set C := S.filter fun a => (nb H S a).card = 3 with hC
  set D := S.filter fun a => ¬(nb H S a).card = 3 with hD
  have mC : ∀ a, a ∈ C ↔ a ∈ S ∧ (nb H S a).card = 3 := fun a => Finset.mem_filter
  have mD : ∀ a, a ∈ D ↔ a ∈ S ∧ (nb H S a).card = 2 := fun a => by
    rw [hD, Finset.mem_filter]
    exact and_congr_right fun ha => ⟨fun h => by have := h2 a ha; have := h3 a ha; omega, fun h => by omega⟩
  have cs : C.card + D.card = 8 := by rw [← h8]; exact Finset.card_filter_add_card_filter_not _
  have tot : 3 * C.card + 2 * D.card = 20 := by
    rw [← h10, ← Finset.sum_filter_add_sum_filter_not S (fun a => (nb H S a).card = 3), Finset.sum_congr rfl fun a ha => ((mC a).1 ha).2,
      Finset.sum_congr rfl fun a ha => ((mD a).1 ha).2, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    ring
  -- the neighbours of degree three
  let u : W → ℕ := fun a => ((nb H S a).filter (· ∈ C)).card
  have w1 : ∀ a ∈ S, ∑ b ∈ nb H S a, (nb H S b).card = 2 * (nb H S a).card + u a := by
    intro a _
    have : ∀ b ∈ nb H S a, (nb H S b).card = 2 + if b ∈ C then 1 else 0 := fun b hb => by
      have bS := (mem_nb.1 hb).1
      split_ifs with hh
      · exact ((mC b).1 hh).2
      · exact ((mD b).1 (Finset.mem_filter.2 ⟨bS, fun e => hh ((mC b).2 ⟨bS, e⟩)⟩)).2
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, u]; ring
  have u1 : ∀ a ∈ C, u a ≤ 1 := fun a ha => by
    obtain ⟨aS, a3⟩ := (mC a).1 ha
    have := ball h subset_rfl (fun b _ => Finset.filter_subset _ _) aS
    rw [w1 a aS, a3, h8] at this; omega
  have uD : ∀ a ∈ D, u a ≤ 2 := fun a ha => by
    have := ((mD a).1 ha).2
    exact (Finset.card_filter_le _ _).trans this.le
  have us : ∑ a ∈ C, u a + ∑ a ∈ D, u a = 12 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    have e : ∀ a ∈ S, u a = ∑ b ∈ nb H S a, if b ∈ C then 1 else 0 := fun a _ => by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl e, sum_nb]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (Finset.filter_subset _ _),
      Finset.sum_congr rfl fun a ha => ((mC a).1 ha).2, Finset.sum_const, smul_eq_mul]
    omega
  have cC : C.card = 4 := by omega
  have cD : D.card = 4 := by omega
  have s1 : ∑ a ∈ C, u a ≤ C.card • 1 := Finset.sum_le_card_nsmul C u 1 u1
  have s2 : ∑ a ∈ D, u a ≤ D.card • 2 := Finset.sum_le_card_nsmul D u 2 uD
  rw [cC, smul_eq_mul] at s1
  rw [cD, smul_eq_mul] at s2
  have e1 : ∀ a ∈ C, u a = 1 := (Finset.sum_eq_sum_iff_of_le u1).1 (by rw [Finset.sum_const, cC, smul_eq_mul]; omega)
  have e2 : ∀ a ∈ D, u a = 2 := (Finset.sum_eq_sum_iff_of_le uD).1 (by rw [Finset.sum_const, cD, smul_eq_mul]; omega)
  -- a vertex of degree two has only neighbours of degree three
  have low : ∀ l ∈ D, ∀ b ∈ S, H.Adj l b → b ∈ C := fun l hl b hb lb => by
    have := Finset.eq_of_subset_of_card_le (Finset.filter_subset (· ∈ C) (nb H S l)) (by rw [((mD l).1 hl).2]; exact (e2 l hl).ge)
    have hb' := mem_nb.2 ⟨hb, lb⟩
    rw [← this] at hb'; exact (Finset.mem_filter.1 hb').2
  -- a vertex of degree three: its partner and two neighbours of degree two
  have mate : ∀ a ∈ C, ∃ a' ∈ C, ∃ l ∈ D, ∃ m ∈ D, l ≠ m ∧ H.Adj a a' ∧ H.Adj a l ∧ H.Adj a m ∧ ∀ z ∈ C, H.Adj a z → z = a' := by
    intro a ha
    obtain ⟨aS, a3⟩ := (mC a).1 ha
    obtain ⟨a', ea⟩ := Finset.card_eq_one.1 (e1 a ha)
    have h1 : a' ∈ (nb H S a).filter (· ∈ C) := by rw [ea]; simp
    obtain ⟨h1, h1'⟩ := Finset.mem_filter.1 h1
    have r := Finset.card_filter_add_card_filter_not (s := nb H S a) (· ∈ C)
    have : u a = 1 := e1 a ha
    obtain ⟨l, m, lm, er⟩ := Finset.card_eq_two.1 (show ((nb H S a).filter fun b => ¬b ∈ C).card = 2 by
      change u a + _ = _ at r; omega)
    have q : ∀ z, z ∈ (nb H S a).filter (fun b => ¬b ∈ C) → z ∈ D ∧ H.Adj a z := fun z hz => by
      obtain ⟨g1, g2⟩ := Finset.mem_filter.1 hz
      obtain ⟨g1, g3⟩ := mem_nb.1 g1
      exact ⟨Finset.mem_filter.2 ⟨g1, fun e => g2 ((mC z).2 ⟨g1, e⟩)⟩, g3⟩
    obtain ⟨l1, l2⟩ := q l (by rw [er]; simp)
    obtain ⟨m1, m2⟩ := q m (by rw [er]; simp)
    refine ⟨a', h1', l, l1, m, m1, lm, (mem_nb.1 h1).2, l2, m2, fun z hz az => ?_⟩
    have : z ∈ (nb H S a).filter (· ∈ C) := Finset.mem_filter.2 ⟨mem_nb.2 ⟨((mC z).1 hz).1, az⟩, hz⟩
    rwa [ea, Finset.mem_singleton] at this
  obtain ⟨a, aC⟩ := Finset.card_pos.1 (show 0 < C.card by omega)
  obtain ⟨a', a'C, l, lD, m, mDD, lm, aa', al, am, ua⟩ := mate a aC
  obtain ⟨a'', a''C, k, kD, n, nD, kn, a'a'', a'k, a'n, ua'⟩ := mate a' a'C
  have CS : ∀ {z}, z ∈ C → z ∈ S := fun hz => ((mC _).1 hz).1
  have DS : ∀ {z}, z ∈ D → z ∈ S := fun hz => ((mD _).1 hz).1
  have CD : ∀ {z y}, z ∈ C → y ∈ D → z ≠ y := fun hz hy e => by
    have := ((mC _).1 hz).2; have := ((mD _).1 hy).2; subst e; omega
  -- the other neighbour of a vertex of degree two
  have far : ∀ l ∈ D, ∀ a ∈ C, H.Adj l a → ∃ b ∈ C, b ≠ a ∧ H.Adj l b := by
    intro l hl a ha la
    obtain ⟨b, hb, ba⟩ := Finset.exists_mem_ne (show 1 < (nb H S l).card by rw [((mD l).1 hl).2]; norm_num) a
    obtain ⟨b1, b2⟩ := mem_nb.1 hb
    exact ⟨b, low l hl b b1 b2, ba, b2⟩
  have tri := h.three
  have sq := h.four
  obtain ⟨b, bC, ba, lb⟩ := far l lD a aC al.symm
  obtain ⟨b', b'C, b'a, mb'⟩ := far m mDD a aC am.symm
  have ba' : b ≠ a' := by rintro rfl; exact tri a (CS aC) _ (CS a'C) l (DS lD) aa' lb.symm al.symm
  have b'a' : b' ≠ a' := by rintro rfl; exact tri a (CS aC) _ (CS a'C) m (DS mDD) aa' mb'.symm am.symm
  have bb' : b ≠ b' := by rintro rfl; exact sq a (CS aC) l (DS lD) b (CS bC) m (DS mDD) ba.symm lm al lb mb'.symm am.symm
  have eC : C = {a, a', b, b'} := (Finset.eq_of_subset_of_card_le (by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption) (by
    rw [cC, Finset.card_insert_of_notMem (by simp [aa'.ne, ba.symm, b'a.symm]), Finset.card_insert_of_notMem (by simp [ba'.symm, b'a'.symm]),
      Finset.card_pair bb'])).symm
  -- `b` and `b'` are partners
  have adj : H.Adj b b' := by
    obtain ⟨c, cC', -, -, -, -, -, bc, -, -, -⟩ := mate b bC
    have : c ∈ ({a, a', b, b'} : Finset W) := eC ▸ cC'
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact absurd (ua b bC bc.symm) ba'
    · exact absurd ((ua' b bC bc.symm).trans (ua' a aC aa'.symm).symm) ba
    · exact absurd rfl bc.ne
    · exact bc
  have farb : ∀ k ∈ D, H.Adj a' k → H.Adj k b ∨ H.Adj k b' := by
    intro k hk ak
    obtain ⟨c, cC', ca, kc⟩ := far k hk a' a'C ak.symm
    have : c ∈ ({a, a', b, b'} : Finset W) := eC ▸ cC'
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact (tri _ (CS aC) _ (CS a'C) _ (DS hk) aa' ak kc).elim
    · exact absurd rfl ca
    · exact Or.inl kc
    · exact Or.inr kc
  have fin : ∀ k ∈ D, ∀ n ∈ D, H.Adj a' k → H.Adj a' n → H.Adj k b → H.Adj n b' → [a, a', b, b', l, m, k, n].Nodup := by
    intro k hk n hn ak an kb nb'
    have t : ∀ y, H.Adj a y → y ∈ S → ¬H.Adj a' y := fun y h1 h2 h3 => tri a (CS aC) a' (CS a'C) y h2 aa' h3 h1.symm
    have lk : l ≠ k := by rintro rfl; exact t _ al (DS lD) ak
    have ln : l ≠ n := by rintro rfl; exact t _ al (DS lD) an
    have mk : m ≠ k := by rintro rfl; exact t _ am (DS mDD) ak
    have mn : m ≠ n := by rintro rfl; exact t _ am (DS mDD) an
    have kn : k ≠ n := by rintro rfl; exact tri _ (DS hk) b (CS bC) b' (CS b'C) kb adj nb'.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨aa'.ne, ba.symm, b'a.symm, CD aC lD, CD aC mDD, CD aC hk, CD aC hn⟩, ⟨ba'.symm, b'a'.symm, CD a'C lD, CD a'C mDD, CD a'C hk, CD a'C hn⟩,
      ⟨bb', CD bC lD, CD bC mDD, CD bC hk, CD bC hn⟩, ⟨CD b'C lD, CD b'C mDD, CD b'C hk, CD b'C hn⟩, ⟨lm, lk, ln⟩, ⟨mk, mn⟩, kn⟩
  have dup : ∀ {c}, c ∈ C → c ≠ a' → H.Adj k c → H.Adj n c → False := fun hc ca h1 h2 =>
    sq a' (CS a'C) k (DS kD) _ (CS hc) n (DS nD) ca.symm kn a'k h1 h2.symm a'n.symm
  rcases farb k kD a'k with kb | kb <;> rcases farb n nD a'n with nb' | nb'
  · exact (dup bC ba' kb nb').elim
  · exact ⟨a, CS aC, a', CS a'C, b, CS bC, b', CS b'C, l, DS lD, m, DS mDD, k, DS kD, n, DS nD, aa', adj, al, am, a'k, a'n, lb, mb', kb, nb',
      fin k kD n nD a'k a'n kb nb'⟩
  · exact ⟨a, CS aC, a', CS a'C, b, CS bC, b', CS b'C, l, DS lD, m, DS mDD, n, DS nD, k, DS kD, aa', adj, al, am, a'n, a'k, lb, mb', nb', kb,
      fin n nD k kD a'n a'k nb' kb⟩
  · exact (dup b'C b'a' kb nb').elim

end Graph

/-! ### 2. Bases -/

section Bases
variable {V : Type} [Fintype V] {x : V → E} {T S : Finset (Finset V)}

/-- The graph of bases. -/
abbrev GB (V : Type) [Fintype V] : SimpleGraph (Finset V) := coreG (Finset.univ : Finset V)

lemma gb_adj {A B : Finset V} : (GB V).Adj A B ↔ A ≠ B ∧ ∃ v, v ∈ A ∧ v ∈ B := by simp [coreG]

lemma mem_inner {v : V} : v ∈ inner T S ↔ Shared T v ∧ through T v ⊆ S := by simp [inner]

variable (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T)
include hx hT hF

lemma thinT : Thin (GB V) T := by
  have : core T (Finset.univ : Finset V) = T := by
    refine Finset.filter_true_of_mem fun A hA => ?_
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < A.card by rw [(hT A hA).card_eq]; norm_num)
    exact ⟨v, hv, Finset.mem_univ _⟩
  have h := thin hx hT hF (Finset.univ : Finset V)
  rwa [this] at h

/-- The degree of a base in `S`: its centres with both bases in `S`. -/
lemma deg_inner (hS : S ⊆ T) {A : Finset V} (hA : A ∈ S) : (nb (GB V) S A).card = (A.filter (· ∈ inner T S)).card := by
  have h : ∀ v ∈ inner T S, ∃ B ∈ S, B ≠ A ∧ v ∈ B := fun v hv => by
    obtain ⟨h1, h2⟩ := mem_inner.1 hv
    obtain ⟨B, hB, BA⟩ := Finset.exists_mem_ne (show 1 < (through T v).card by have := shared_iff.1 h1; omega) A
    exact ⟨B, h2 hB, BA, (mem_through.1 hB).2⟩
  choose! f f1 f2 f3 using h
  symm
  refine Finset.card_bij (fun v _ => f v) (fun v hv => ?_) (fun v hv u hu e => ?_) fun B hB => ?_
  · obtain ⟨vA, vU⟩ := Finset.mem_filter.1 hv
    exact mem_nb.2 ⟨f1 v vU, gb_adj.2 ⟨(f2 v vU).symm, v, vA, f3 v vU⟩⟩
  · obtain ⟨vA, vU⟩ := Finset.mem_filter.1 hv
    obtain ⟨uA, uU⟩ := Finset.mem_filter.1 hu
    by_contra n
    exact f2 v vU (OddCycles.share_two hx hT (hS (f1 v vU)) (hS hA) n (f3 v vU) (by rw [e]; exact f3 u uU) vA uA)
  · obtain ⟨hB, h⟩ := mem_nb.1 hB
    obtain ⟨n, v, vA, vB⟩ := gb_adj.1 h
    have vU : v ∈ inner T S := mem_inner.2 ⟨⟨A, hS hA, B, hS hB, n, vA, vB⟩, fun D hD => by
      obtain ⟨hD, vD⟩ := mem_through.1 hD
      by_cases e : A = D
      · exact e ▸ hA
      · exact flat_three hF (hS hA) (hS hB) hD vA vB vD n e ▸ hB⟩
    exact ⟨v, Finset.mem_filter.2 ⟨vA, vU⟩, flat_three hF (hS hA) (hS (f1 v vU)) (hS hB) vA (f3 v vU) vB (f2 v vU).symm n⟩

lemma handshake (hS : S ⊆ T) : ∑ A ∈ S, (nb (GB V) S A).card = 2 * (inner T S).card := by
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := inner T S) (fun A v => v ∈ A)
  rw [Finset.sum_congr rfl fun A hA => deg_inner hx hT hF hS hA]
  refine Eq.trans (Finset.sum_congr rfl fun A _ => ?_) (this.trans ?_)
  · congr 1; ext v; simp only [Finset.bipartiteAbove, Finset.mem_filter]; tauto
  · rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨h1, h2⟩ := mem_inner.1 hv
    rw [← le_antisymm (hF v) (shared_iff.1 h1)]
    congr 1; ext A
    rw [Finset.bipartiteBelow, Finset.mem_filter, mem_through]
    exact ⟨fun h => ⟨hS h.1, h.2⟩, fun h => ⟨h2 (mem_through.2 h), h.2⟩⟩

lemma six (hS : S ⊆ T) : 4 * (inner T S).card ^ 2 ≤ S.card ^ 2 * (S.card - 1) := by
  have := moore (Thin.sub (thinT hx hT hF) hS)
  rw [handshake hx hT hF hS] at this
  refine le_trans (le_of_eq ?_) this; ring

lemma deg_three (hS : S ⊆ T) {A : Finset V} (hA : A ∈ S) : (nb (GB V) S A).card ≤ 3 := by
  rw [deg_inner hx hT hF hS hA, ← (hT A (hS hA)).card_eq]; exact Finset.card_filter_le _ _

/-- `(8, 10)` is obstruction A. -/
lemma no_eight (hS : S ⊆ T) (h8 : S.card = 8) : (inner T S).card ≠ 10 := by
  intro h10
  obtain ⟨a, ha, a', ha', b, hb, b', hb', l₁, h1, l₂, h2, m₁, h3, m₂, h4, e0, e0', e1, e2, e3, e4, f1, f2, f3, f4, nd⟩ :=
    eight (Thin.sub (thinT hx hT hF) hS) (fun A hA => deg_three hx hT hF hS hA) h8 (by rw [handshake hx hT hF hS, h10])
  replace ha := hS ha; replace ha' := hS ha'; replace hb := hS hb; replace hb' := hS hb'
  replace h1 := hS h1; replace h2 := hS h2; replace h3 := hS h3; replace h4 := hS h4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at nd
  obtain ⟨⟨n1, n2, n3, n4, n5, n6, n7⟩, ⟨n8, n9, n10, n11, n12, n13⟩, ⟨n14, n15, n16, n17, n18⟩, ⟨n19, n20, n21, n22⟩, ⟨n23, n24, n25⟩,
    ⟨n26, n27⟩, n28⟩ := nd
  obtain ⟨-, v, va, va'⟩ := gb_adj.1 e0
  obtain ⟨-, y, yb, yb'⟩ := gb_adj.1 e0'
  obtain ⟨-, p₁, pa, pl⟩ := gb_adj.1 e1
  obtain ⟨-, p₂, qa, ql⟩ := gb_adj.1 e2
  obtain ⟨-, q₁, ra, rl⟩ := gb_adj.1 e3
  obtain ⟨-, q₂, sa, sl⟩ := gb_adj.1 e4
  obtain ⟨-, r₁, tl, tb⟩ := gb_adj.1 f1
  obtain ⟨-, s₁, ul, ub⟩ := gb_adj.1 f2
  obtain ⟨-, r₂, vl, vb⟩ := gb_adj.1 f3
  obtain ⟨-, s₂, wl, wb⟩ := gb_adj.1 f4
  -- a ray in three different bases
  have no : ∀ {u : V} {A B C : Finset V}, A ∈ T → B ∈ T → C ∈ T → u ∈ A → u ∈ B → u ∈ C → A ≠ B → A ≠ C → B ≠ C → False :=
    fun hA hB hC uA uB uC AB AC BC => BC (flat_three hF hA hB hC uA uB uC AB AC)
  have d : ∀ {u w : V} {A B C : Finset V}, A ∈ T → B ∈ T → C ∈ T → u ∈ A → u ∈ B → w ∈ C → A ≠ B → A ≠ C → B ≠ C → u ≠ w :=
    fun hA hB hC uA uB wC AB AC BC e => no hA hB hC uA uB (e ▸ wC) AB AC BC
  have adj : ∀ {A u w}, A ∈ T → u ∈ A → w ∈ A → u ≠ w → (orthGraph x).Adj u w := fun hA h1 h2 n => (hT _ hA).isClique h1 h2 n
  have vp₁ : v ≠ p₁ := d ha ha' h1 va va' pl n1 n4 n10
  have vp₂ : v ≠ p₂ := d ha ha' h2 va va' ql n1 n5 n11
  have vq₁ : v ≠ q₁ := d ha ha' h3 va va' rl n1 n6 n12
  have vq₂ : v ≠ q₂ := d ha ha' h4 va va' sl n1 n7 n13
  have vy : v ≠ y := d ha ha' hb va va' yb n1 n2 n8
  have vr₁ : v ≠ r₁ := d ha ha' hb va va' tb n1 n2 n8
  have vr₂ : v ≠ r₂ := d ha ha' hb va va' vb n1 n2 n8
  have vs₁ : v ≠ s₁ := d ha ha' hb' va va' ub n1 n3 n9
  have vs₂ : v ≠ s₂ := d ha ha' hb' va va' wb n1 n3 n9
  have yr₁ : y ≠ r₁ := d hb hb' h1 yb yb' tl n14 n15 n19
  have yr₂ : y ≠ r₂ := d hb hb' h3 yb yb' vl n14 n17 n21
  have ys₁ : y ≠ s₁ := d hb hb' h2 yb yb' ul n14 n16 n20
  have ys₂ : y ≠ s₂ := d hb hb' h4 yb yb' wl n14 n18 n22
  have yp₁ : y ≠ p₁ := d hb hb' ha yb yb' pa n14 (Ne.symm n2) (Ne.symm n3)
  have yp₂ : y ≠ p₂ := d hb hb' ha yb yb' qa n14 (Ne.symm n2) (Ne.symm n3)
  have yq₁ : y ≠ q₁ := d hb hb' ha' yb yb' ra n14 (Ne.symm n8) (Ne.symm n9)
  have yq₂ : y ≠ q₂ := d hb hb' ha' yb yb' sa n14 (Ne.symm n8) (Ne.symm n9)
  have p₁p₂ : p₁ ≠ p₂ := d ha h1 h2 pa pl ql n4 n5 n23
  have q₁q₂ : q₁ ≠ q₂ := d ha' h3 h4 ra rl sl n12 n13 n28
  have r₁r₂ : r₁ ≠ r₂ := d hb h1 h3 tb tl vl n15 n17 n24
  have s₁s₂ : s₁ ≠ s₂ := d hb' h2 h4 ub ul wl n20 n22 n27
  have p₁q₁ : p₁ ≠ q₁ := d ha h1 ha' pa pl ra n4 n1 (Ne.symm n10)
  have p₁q₂ : p₁ ≠ q₂ := d ha h1 ha' pa pl sa n4 n1 (Ne.symm n10)
  have p₂q₁ : p₂ ≠ q₁ := d ha h2 ha' qa ql ra n5 n1 (Ne.symm n11)
  have p₂q₂ : p₂ ≠ q₂ := d ha h2 ha' qa ql sa n5 n1 (Ne.symm n11)
  have p₁r₁ : p₁ ≠ r₁ := d ha h1 hb pa pl tb n4 n2 (Ne.symm n15)
  have p₁r₂ : p₁ ≠ r₂ := d ha h1 hb pa pl vb n4 n2 (Ne.symm n15)
  have p₁s₁ : p₁ ≠ s₁ := d ha h1 hb' pa pl ub n4 n3 (Ne.symm n19)
  have p₁s₂ : p₁ ≠ s₂ := d ha h1 hb' pa pl wb n4 n3 (Ne.symm n19)
  have p₂r₁ : p₂ ≠ r₁ := d ha h2 hb qa ql tb n5 n2 (Ne.symm n16)
  have p₂r₂ : p₂ ≠ r₂ := d ha h2 hb qa ql vb n5 n2 (Ne.symm n16)
  have p₂s₁ : p₂ ≠ s₁ := d ha h2 hb' qa ql ub n5 n3 (Ne.symm n20)
  have p₂s₂ : p₂ ≠ s₂ := d ha h2 hb' qa ql wb n5 n3 (Ne.symm n20)
  have q₁r₁ : q₁ ≠ r₁ := d ha' h3 hb ra rl tb n12 n8 (Ne.symm n17)
  have q₁r₂ : q₁ ≠ r₂ := d ha' h3 hb ra rl vb n12 n8 (Ne.symm n17)
  have q₁s₁ : q₁ ≠ s₁ := d ha' h3 hb' ra rl ub n12 n9 (Ne.symm n21)
  have q₁s₂ : q₁ ≠ s₂ := d ha' h3 hb' ra rl wb n12 n9 (Ne.symm n21)
  have q₂r₁ : q₂ ≠ r₁ := d ha' h4 hb sa sl tb n13 n8 (Ne.symm n18)
  have q₂r₂ : q₂ ≠ r₂ := d ha' h4 hb sa sl vb n13 n8 (Ne.symm n18)
  have q₂s₁ : q₂ ≠ s₁ := d ha' h4 hb' sa sl ub n13 n9 (Ne.symm n22)
  have q₂s₂ : q₂ ≠ s₂ := d ha' h4 hb' sa sl wb n13 n9 (Ne.symm n22)
  have r₁s₁ : r₁ ≠ s₁ := d hb h1 hb' tb tl ub n15 n14 (Ne.symm n19)
  have r₁s₂ : r₁ ≠ s₂ := d hb h1 hb' tb tl wb n15 n14 (Ne.symm n19)
  have r₂s₁ : r₂ ≠ s₁ := d hb h3 hb' vb vl ub n17 n14 (Ne.symm n21)
  have r₂s₂ : r₂ ≠ s₂ := d hb h3 hb' vb vl wb n17 n14 (Ne.symm n21)
  refine OddCycles.obstruction hx (v := v) (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) (y := y) (r₁ := r₁) (r₂ := r₂) (s₁ := s₁) (s₂ := s₂) ?_
    (adj ha va pa vp₁) (adj ha va qa vp₂) (adj ha pa qa p₁p₂) (adj ha' va' ra vq₁) (adj ha' va' sa vq₂) (adj ha' ra sa q₁q₂)
    (adj hb yb tb yr₁) (adj hb yb vb yr₂) (adj hb tb vb r₁r₂) (adj hb' yb' ub ys₁) (adj hb' yb' wb ys₂) (adj hb' ub wb s₁s₂)
    (adj h1 pl tl p₁r₁) (adj h3 rl vl q₁r₂) (adj h2 ql ul p₂s₁) (adj h4 sl wl q₂s₂)
  rw [← List.nodup_ofFn]
  simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> first | assumption | (apply Ne.symm; assumption)

/-- `(9, 12)`: without a base of degree at most two it is `(8, 10)` or violates (6). -/
lemma no_nine (hS : S ⊆ T) (h9 : S.card = 9) : (inner T S).card ≠ 12 := by
  intro h12
  have hs := handshake hx hT hF hS
  rw [h12] at hs
  obtain ⟨A, hA, h2⟩ : ∃ A ∈ S, (nb (GB V) S A).card ≤ 2 := by
    by_contra hc
    push Not at hc
    have := Finset.card_nsmul_le_sum S (fun A => (nb (GB V) S A).card) 3 fun A hA => hc A hA
    rw [h9, smul_eq_mul] at this; omega
  have e := sum_erase (H := GB V) hA
  have sub := (Finset.erase_subset A S).trans hS
  have c : (S.erase A).card = 8 := by rw [Finset.card_erase_of_mem hA, h9]
  rw [handshake hx hT hF sub] at e
  have h6 := six hx hT hF sub
  have := no_eight hx hT hF sub c
  rw [c] at h6
  have : 11 ≤ (inner T (S.erase A)).card := by omega
  have := Nat.pow_le_pow_left this 2
  omega

end Bases

/-- **(6)** and the two impossible subgraphs. -/
theorem few_centres : FewCentres := fun _ _ _ hx hT hF hS =>
  ⟨six hx hT hF hS, fun h => no_eight hx hT hF hS h.1 h.2, fun h => no_nine hx hT hF hS h.1 h.2⟩

end SinksCandidates
