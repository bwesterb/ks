import TwoAverages.Represent
import Turns.Rays
import BowTies.Main

/-! # Counting contacts -/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwoAverages

section
variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- Rays in 3-space: a ray outside a base is orthogonal to at most one of its rays. -/
theorem separate_of_rays (hx : BowTies.IsRays x) (hT : Turns.Bases x T) : Separate (orthGraph x) T := by
  intro t ht y hy a ha c hc hya hyc
  by_contra hac
  obtain ⟨w, hw, hwn⟩ : ∃ w ∈ t, w ∉ ({a, c} : Finset V) := by
    by_contra h
    push Not at h
    have := (Finset.card_le_card h).trans Finset.card_le_two
    rw [(hT t ht).card_eq] at this; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
  have cl := (hT t ht).isClique
  exact BowTies.no_ring_of_four hx (a := y) (b := a) (c := w) (d := c) (fun h => hy (h ▸ hw)) hac hya.2
    (cl ha hw (Ne.symm hwn.1)).2 (cl hw hc hwn.2).2 hyc.symm.2

theorem clique (hT : Turns.Bases x T) : ∀ t ∈ T, t.Nonempty ∧ (orthGraph x).IsClique t := fun t ht =>
  ⟨Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num), (hT t ht).isClique⟩

variable (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
include hx hT

/-- The right angle of a contact is unique. -/
theorem unique_angle {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (dis : Disjoint A B) {a a' b b' : V} (ha : a ∈ A)
    (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hab : (orthGraph x).Adj a b) (hab' : (orthGraph x).Adj a' b') :
    a = a' ∧ b = b' := by
  have sep := separate_of_rays hx hT
  have nB : ∀ {v}, v ∈ A → v ∉ B := fun h h' => Finset.disjoint_left.1 dis h h'
  have nA : ∀ {v}, v ∈ B → v ∉ A := fun h h' => Finset.disjoint_left.1 dis h' h
  by_cases e1 : a = a'
  · subst e1; exact ⟨rfl, sep B hB a (nB ha) b hb b' hb' hab hab'⟩
  · by_cases e2 : b = b'
    · subst e2; exact absurd (sep A hA b (nA hb) a ha a' ha' hab.symm hab'.symm) e1
    · exact (BowTies.no_ring_of_four hx (a := a) (b := b) (c := b') (d := a')
        (fun h => nB ha (h ▸ hb')) (fun h => nB ha' (h ▸ hb)) hab.2
        ((hT B hB).isClique hb hb' e2).2 hab'.symm.2 ((hT A hA).isClique ha' ha (Ne.symm e1)).2).elim

omit hx hT in
/-- `A` and `B` are in contact. -/
def Con (x : V → E) (A B : Finset V) : Prop := Disjoint A B ∧ ∃ a ∈ A, ∃ b ∈ B, (orthGraph x).Adj a b

omit hx hT in
lemma Con.symm {A B : Finset V} (h : Con x A B) : Con x B A :=
  let ⟨d, a, ha, b, hb, e⟩ := h; ⟨d.symm, b, hb, a, ha, e.symm⟩

omit hx hT in
lemma Con.ne {A B : Finset V} (h : Con x A B) : A ≠ B := by
  obtain ⟨d, a, ha, -⟩ := h
  rintro rfl; exact Finset.disjoint_left.1 d ha ha

omit hx hT in
/-- Every contact has two orders. -/
lemma card_ordered : ((T ×ˢ T).filter fun q => Con x q.1 q.2).card = 2 * numContacts x T := by
  let φ : Finset V × Finset V → Finset (Finset V) := fun q => {q.1, q.2}
  have maps : ∀ q ∈ (T ×ˢ T).filter fun q => Con x q.1 q.2, φ q ∈ (T.powersetCard 2).filter fun P => ∃ A ∈ P, ∃ B ∈ P,
      Disjoint A B ∧ ∃ a ∈ A, ∃ b ∈ B, (orthGraph x).Adj a b := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, Finset.card_pair (Con.ne h2)⟩, q.1, by simp [φ], q.2, by simp [φ], h2⟩
    intro A hA
    rcases Finset.mem_insert.1 hA with rfl | hA
    · exact h3
    · rw [Finset.mem_singleton.1 hA]; exact h4
  rw [Finset.card_eq_sum_card_fiberwise maps, numContacts, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hP
  obtain ⟨⟨hPT, hP2⟩, A, hA, B, hB, con⟩ := hP
  have con : Con x A B := con
  have ne := Con.ne con
  have eP : P = {A, B} := (Finset.eq_of_subset_of_card_le (by
    intro C hC
    rcases Finset.mem_insert.1 hC with rfl | hC
    · exact hA
    · rw [Finset.mem_singleton.1 hC]; exact hB) (by rw [hP2, Finset.card_pair ne])).symm
  have : ((T ×ˢ T).filter fun q => Con x q.1 q.2).filter (fun q => φ q = P) = {(A, B), (B, A)} := by
    ext ⟨C, D⟩
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, e⟩
      have e : ({C, D} : Finset (Finset V)) = {A, B} := e.trans eP
      have : ({C, D} : Set (Finset V)) = {A, B} := by
        have := congrArg (fun F : Finset (Finset V) => (F : Set (Finset V))) e
        simpa using this
      rcases Set.pair_eq_pair_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2]
      · right; rw [h1, h2]
    · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact ⟨⟨⟨hPT hA, hPT hB⟩, con⟩, eP.symm⟩
      · exact ⟨⟨⟨hPT hB, hPT hA⟩, con.symm⟩, by rw [eP]; exact Finset.pair_comm _ _⟩
  rw [this, Finset.card_pair fun h => ne (Prod.mk.inj h).1]

/-- **`∑ m = 2N`.** -/
theorem sum_partners : ∑ A ∈ T, ∑ v ∈ A, (partners x T A v).card = 2 * numContacts x T := by
  rw [← card_ordered, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun A hA => ?_
  unfold partners
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B hB => ?_
  by_cases c : Con x A B
  · obtain ⟨d, a, ha, b, hb, e⟩ := id c
    rw [ite_eq_left c, Finset.sum_eq_single a]
    · exact ite_eq_left ⟨d, b, hb, e⟩
    · intro a' ha' ne
      exact ite_eq_right fun ⟨_, b', hb', e'⟩ => ne (unique_angle hx hT hA hB d ha' ha hb' hb e' e).1
    · intro h; exact absurd ha h
  · rw [ite_eq_right c]
    exact Finset.sum_eq_zero fun a ha => ite_eq_right fun ⟨d, b, hb, e⟩ => c ⟨d, a, ha, b, hb, e⟩

omit hx hT in
/-- `r ≤ m`. -/
lemma marks_le_partners (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {A : Finset V} (hA : A ∈ T) {v : V} (hv : v ∈ A) :
    (marks x T A v).card ≤ (partners x T A v).card := by
  have ex : ∀ y ∈ marks x T A v, ∃ B ∈ partners x T A v, y ∈ B := by
    intro y hy
    obtain ⟨-, h1, B, hB, d, hyB⟩ := Finset.mem_filter.1 hy
    exact ⟨B, Finset.mem_filter.2 ⟨hB, d, y, hyB, h1⟩, hyB⟩
  choose! f h1 h2 using ex
  refine Finset.card_le_card_of_injOn f h1 fun y hy z hz e => ?_
  have b := Finset.mem_filter.1 (h1 y hy)
  exact (unique_angle hx hT hA b.1 b.2.1 hv hv (h2 y hy) (e ▸ h2 z hz) (Finset.mem_filter.1 hy).2.1
    (Finset.mem_filter.1 hz).2.1).2

/-! ### Disjoint bases -/

omit hx hT in
/-- For pairwise disjoint bases different contacts have different extra right angles. -/
theorem contacts_le_extra (hd : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) : numContacts x T ≤ (extraAngles x T).card := by
  unfold numContacts
  have ex : ∀ P ∈ (T.powersetCard 2).filter fun P => ∃ A ∈ P, ∃ B ∈ P, Disjoint A B ∧ ∃ a ∈ A, ∃ b ∈ B, (orthGraph x).Adj a b,
      ∃ e ∈ extraAngles x T, ∀ C ∈ T, C ∈ P ↔ ∃ v ∈ e, v ∈ C := by
    intro P hP
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hP
    obtain ⟨⟨hPT, hP2⟩, A, hA, B, hB, con⟩ := hP
    have con : Con x A B := con
    have ne := Con.ne con
    obtain ⟨dis, a, ha, b, hb, e⟩ := con
    have eP : P = {A, B} := (Finset.eq_of_subset_of_card_le (by
      intro C hC
      rcases Finset.mem_insert.1 hC with rfl | hC
      · exact hA
      · rw [Finset.mem_singleton.1 hC]; exact hB) (by rw [hP2, Finset.card_pair ne])).symm
    have only : ∀ {C D v}, C ∈ T → D ∈ T → v ∈ C → v ∈ D → C = D := fun hC hD h1 h2 => by
      by_contra n; exact Finset.disjoint_left.1 (hd _ hC _ hD n) h1 h2
    refine ⟨s(a, b), Finset.mem_filter.2 ⟨?_, e, fun C hC h => ?_⟩, fun C hC => ?_⟩
    · rw [Finset.mk_mem_sym2_iff]
      exact ⟨Finset.mem_biUnion.2 ⟨A, hPT hA, ha⟩, Finset.mem_biUnion.2 ⟨B, hPT hB, hb⟩⟩
    · exact ne ((only (hPT hA) hC ha (h a (by simp))).trans (only hC (hPT hB) (h b (by simp)) hb))
    · rw [eP, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨a, by simp, ha⟩
        · exact ⟨b, by simp, hb⟩
      · rintro ⟨v, hv, hC'⟩
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact Or.inl (only hC (hPT hA) hC' ha)
        · exact Or.inr (only hC (hPT hB) hC' hb)
  rcases Finset.eq_empty_or_nonempty ((T.powersetCard 2).filter fun P => ∃ A ∈ P, ∃ B ∈ P, Disjoint A B ∧
      ∃ a ∈ A, ∃ b ∈ B, (orthGraph x).Adj a b) with h | ⟨P, hP⟩
  · rw [h]; simp
  obtain ⟨-, -, -, -, -, -, a, -⟩ := Finset.mem_filter.1 hP
  have : Nonempty (Sym2 V) := ⟨s(a, a)⟩
  choose! f h1 h2 using ex
  refine Finset.card_le_card_of_injOn f h1 fun P hP Q hQ e => ?_
  have sub : ∀ {P}, P ∈ (T.powersetCard 2).filter (fun P => ∃ A ∈ P, ∃ B ∈ P, Disjoint A B ∧ ∃ a ∈ A, ∃ b ∈ B, (orthGraph x).Adj a b) → P ⊆ T :=
    fun h => (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h).1).1
  ext C
  constructor
  · intro h; exact (h2 Q hQ C (sub hP h)).2 (e ▸ (h2 P hP C (sub hP h)).1 h)
  · intro h; exact (h2 P hP C (sub hQ h)).2 (e ▸ (h2 Q hQ C (sub hQ h)).1 h)

end

end TwoAverages
