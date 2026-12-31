import NineCover.Space

/-!
# The budget of contacts (056bj section 3)

`contacts_le_budget`: twice the number of contacts is at most `budget2`.  Each ordered pair of different bases has a common ray, or supplies at most one contact, or
neither.  A pair of `F` is supplied by `r(a) r(b)` ordered pairs of disjoint bases, two mates by at least `(r(a)-1)(r(b)-1)`.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold (bases NoSquare)
open ActiveProblem (Mates times)

set_option linter.unusedSectionVars false

namespace NineCover

variable {Y : Type} [Fintype Y] {G : SimpleGraph Y} {P : Finset Y} {F : SimpleGraph Y}

/-- **A contact**: two variables that are joined by `F`, or mates that are both in two or more triples. -/
def Contacts {L : Type} (B : Finset (Finset L)) (P : Finset L) (F : SimpleGraph L) (a b : L) : Prop :=
  a ∉ P ∧ b ∉ P ∧ (F.Adj a b ∨ Mates B a b ∧ 2 ≤ times B a ∧ 2 ≤ times B b)

theorem adj_in {t : Finset Y} (ht : t ∈ bases G) {a b : Y} (ha : a ∈ t) (hb : b ∈ t) (n : a ≠ b) : G.Adj a b := (TwoThreefold.mem_bases.1 ht).1 a ha b hb n

theorem mates_adj {a b : Y} (h : Mates (bases G) a b) : G.Adj a b := by obtain ⟨n, t, ht, h1, h2⟩ := h; exact adj_in ht h1 h2 n

/-- A ray joined to two rays of a base is in it. -/
theorem in_of_two (hq : NoSquare G) {t : Finset Y} (ht : t ∈ bases G) {a b c : Y} (hb : b ∈ t) (hc : c ∈ t) (n : b ≠ c) (h1 : G.Adj a b) (h2 : G.Adj a c) : a ∈ t := by
  have := TwoThreefold.triangle h1 h2 (adj_in ht hb hc n)
  rw [← TwoThreefold.base_eq hq this ht n (by simp) (by simp) hb hc]; simp

/-- Two disjoint bases supply at most one right angle. -/
theorem one_contact (hq : NoSquare G) {A B : Finset Y} (hA : A ∈ bases G) (hB : B ∈ bases G) (d : Disjoint A B) {a b a' b' : Y} (ha : a ∈ A) (hb : b ∈ B)
    (ha' : a' ∈ A) (hb' : b' ∈ B) (h : G.Adj a b) (h' : G.Adj a' b') : a = a' ∧ b = b' := by
  have nA : ∀ {c}, c ∈ B → c ∉ A := fun h1 h2 => Finset.disjoint_left.1 d h2 h1
  have nB : ∀ {c}, c ∈ A → c ∉ B := fun h1 h2 => Finset.disjoint_left.1 d h1 h2
  by_cases e : a = a'
  · subst e
    refine ⟨rfl, ?_⟩
    by_contra n
    exact nB ha (in_of_two hq hB hb hb' n h h')
  by_cases e' : b = b'
  · subst e'
    exact absurd (in_of_two hq hA ha ha' e h.symm h'.symm) (nA hb)
  · exact absurd (adj_in hA ha' ha fun k => e k.symm) (hq a b b' a' (fun k => nB ha (k ▸ hb')) (fun k => nA hb (k ▸ ha')) h (adj_in hB hb hb' e') h'.symm)

/-- The ordered pairs of disjoint bases that supply `a, b`. -/
noncomputable def supply (G : SimpleGraph Y) (p : Y × Y) : Finset (Finset Y × Finset Y) :=
  (bases G).offDiag.filter fun q => p.1 ∈ q.1 ∧ p.2 ∈ q.2 ∧ Disjoint q.1 q.2

theorem supply_extra {a b : Y} (h : G.Adj a b) (hn : ¬Mates (bases G) a b) : times (bases G) a * times (bases G) b ≤ (supply G (a, b)).card := by
  unfold times
  rw [← Finset.card_product]
  refine Finset.card_le_card fun q hq' => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq'
  obtain ⟨h1, h3⟩ := Finset.mem_filter.1 h1
  obtain ⟨h2, h4⟩ := Finset.mem_filter.1 h2
  have not : ∀ t ∈ bases G, a ∈ t → b ∉ t := fun t ht k k' => hn ⟨h.ne, t, ht, k, k'⟩
  refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h1, h2, fun e => not _ h2 (e ▸ h3) h4⟩, h3, h4, Finset.disjoint_left.2 fun z z1 z2 => ?_⟩
  have za : a ≠ z := by rintro rfl; exact not _ h2 z2 h4
  have zb : b ≠ z := by rintro rfl; exact not _ h1 h3 z1
  exact not _ (TwoThreefold.triangle h (adj_in h1 h3 z1 za) (adj_in h2 h4 z2 zb)) (by simp) (by simp)

theorem supply_mates (hq : NoSquare G) {a b : Y} (h : Mates (bases G) a b) : (times (bases G) a - 1) * (times (bases G) b - 1) ≤ (supply G (a, b)).card := by
  have hab := mates_adj h
  have one : ∀ a b, a ≠ b → times (bases G) a - 1 ≤ ((bases G).filter fun t => a ∈ t ∧ b ∉ t).card := fun a b n => by
    have h1 : ((bases G).filter fun t => a ∈ t ∧ b ∈ t).card ≤ 1 := Finset.card_le_one.2 fun s hs t ht => by
      obtain ⟨s1, s2, s3⟩ := Finset.mem_filter.1 hs
      obtain ⟨t1, t2, t3⟩ := Finset.mem_filter.1 ht
      exact TwoThreefold.base_eq hq s1 t1 n s2 s3 t2 t3
    have h2 := Finset.card_filter_add_card_filter_not (s := (bases G).filter fun t => a ∈ t) (fun t => b ∈ t)
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    unfold times; omega
  refine (Nat.mul_le_mul (one a b hab.ne) (one b a hab.ne')).trans ?_
  rw [← Finset.card_product]
  refine Finset.card_le_card fun q hq' => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq'
  obtain ⟨h1, h3, h5⟩ := Finset.mem_filter.1 h1
  obtain ⟨h2, h4, h6⟩ := Finset.mem_filter.1 h2
  refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h1, h2, fun e => h5 (e ▸ h4)⟩, h3, h4, Finset.disjoint_left.2 fun z z1 z2 => ?_⟩
  have za : a ≠ z := by rintro rfl; exact h6 z2
  have zb : b ≠ z := by rintro rfl; exact h5 z1
  have t := TwoThreefold.triangle hab (adj_in h1 h3 z1 za) (adj_in h2 h4 z2 zb)
  exact h5 (TwoThreefold.base_eq hq t h1 za (by simp) (by simp) h3 z1 ▸ by simp)

/-- **The count of pairs of bases.** -/
theorem count (hq : NoSquare G) (hF : ∀ a b, F.Adj a b → G.Adj a b) (h9 : (bases G).card = 9) :
    ∑ a, times (bases G) a * (times (bases G) a - 1) + ∑ p : Y × Y with Contacts (bases G) P F p.1 p.2, (supply G p).card ≤ 72 := by
  have e72 : (bases G).offDiag.card = 72 := by rw [Finset.offDiag_card, h9]
  have h1 : ∀ a, times (bases G) a * (times (bases G) a - 1) = ((bases G).offDiag.filter fun q => a ∈ q.1 ∧ a ∈ q.2).card := fun a => by
    have : (bases G).offDiag.filter (fun q => a ∈ q.1 ∧ a ∈ q.2) = ((bases G).filter fun t => a ∈ t).offDiag := by
      ext q; simp only [Finset.mem_filter, Finset.mem_offDiag]; tauto
    rw [this, Finset.offDiag_card, Nat.mul_sub_one]; rfl
  simp only [h1]
  unfold supply
  have s1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (Finset.univ : Finset Y)) (t := (bases G).offDiag) (fun a q => a ∈ q.1 ∧ a ∈ q.2)
  have s2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Finset.univ.filter fun p : Y × Y => Contacts (bases G) P F p.1 p.2)
    (t := (bases G).offDiag) (fun p q => p.1 ∈ q.1 ∧ p.2 ∈ q.2 ∧ Disjoint q.1 q.2)
  unfold Finset.bipartiteAbove Finset.bipartiteBelow at s1 s2
  rw [s1, s2, ← Finset.sum_add_distrib, ← e72, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun q hq' => ?_
  obtain ⟨hA, hB, n⟩ := Finset.mem_offDiag.1 hq'
  by_cases d : Disjoint q.1 q.2
  · have z : (Finset.univ.filter fun a => a ∈ q.1 ∧ a ∈ q.2) = ∅ := Finset.filter_eq_empty_iff.2 fun a _ h => Finset.disjoint_left.1 d h.1 h.2
    rw [z, Finset.card_empty, zero_add]
    refine Finset.card_le_one.2 fun p hp p' hp' => ?_
    have ad : ∀ {p : Y × Y}, Contacts (bases G) P F p.1 p.2 → G.Adj p.1 p.2 := fun h => h.2.2.elim (hF _ _) fun h => mates_adj h.1
    obtain ⟨p1, p2, p3, -⟩ := Finset.mem_filter.1 hp
    obtain ⟨p1', p2', p3', -⟩ := Finset.mem_filter.1 hp'
    obtain ⟨e1, e2⟩ := one_contact hq hA hB d p2 p3 p2' p3' (ad (Finset.mem_filter.1 p1).2) (ad (Finset.mem_filter.1 p1').2)
    exact Prod.ext e1 e2
  · have z : ((Finset.univ.filter fun p : Y × Y => Contacts (bases G) P F p.1 p.2).filter fun p => p.1 ∈ q.1 ∧ p.2 ∈ q.2 ∧ Disjoint q.1 q.2) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun a _ h => d h.2.2
    rw [z, Finset.card_empty, add_zero]
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 ha
    obtain ⟨-, b1, b2⟩ := Finset.mem_filter.1 hb
    by_contra m
    exact n (TwoThreefold.base_eq hq hA hB m a1 b1 a2 b2)

/-- **The budget**: the number of contacts, each in both orders, is at most `budget2`. -/
theorem contacts_le_budget (hq : NoSquare G) (hF : ∀ a b, F.Adj a b → a ∉ P ∧ b ∉ P ∧ G.Adj a b ∧ ¬Mates (bases G) a b) (h9 : (bases G).card = 9) :
    ((Finset.univ.filter fun p : Y × Y => Contacts (bases G) P F p.1 p.2).card : ℤ) ≤ budget2 (bases G) P F := by
  have h := count (P := P) hq (fun a b h => (hF a b h).2.2.1) h9
  have split : (Finset.univ.filter fun p : Y × Y => Contacts (bases G) P F p.1 p.2) =
      (Finset.univ.filter fun p : Y × Y => p.1 ∉ P ∧ p.2 ∉ P ∧ Mates (bases G) p.1 p.2 ∧ 2 ≤ times (bases G) p.1 ∧ 2 ≤ times (bases G) p.2) ∪
        Finset.univ.filter fun p : Y × Y => F.Adj p.1 p.2 := by
    ext p
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    unfold Contacts
    constructor
    · rintro ⟨h1, h2, h3 | h3⟩
      exacts [Or.inr h3, Or.inl ⟨h1, h2, h3⟩]
    · rintro (⟨h1, h2, h3⟩ | h3)
      exacts [⟨h1, h2, Or.inr h3⟩, ⟨(hF _ _ h3).1, (hF _ _ h3).2.1, Or.inl h3⟩]
  have dis : Disjoint (Finset.univ.filter fun p : Y × Y => p.1 ∉ P ∧ p.2 ∉ P ∧ Mates (bases G) p.1 p.2 ∧ 2 ≤ times (bases G) p.1 ∧ 2 ≤ times (bases G) p.2)
      (Finset.univ.filter fun p : Y × Y => F.Adj p.1 p.2) := Finset.disjoint_left.2 fun p h1 h2 =>
    (hF _ _ (Finset.mem_filter.1 h2).2).2.2.2 (Finset.mem_filter.1 h1).2.2.2.1
  rw [split, Finset.sum_union dis] at h
  rw [split, Finset.card_union_of_disjoint dis]
  have h' : (∑ a, ((times (bases G) a * (times (bases G) a - 1) : ℕ) : ℤ)) +
      ((∑ p : Y × Y with p.1 ∉ P ∧ p.2 ∉ P ∧ Mates (bases G) p.1 p.2 ∧ 2 ≤ times (bases G) p.1 ∧ 2 ≤ times (bases G) p.2, ((supply G p).card : ℤ)) +
        ∑ p : Y × Y with F.Adj p.1 p.2, ((supply G p).card : ℤ)) ≤ 72 := by exact_mod_cast h
  have e0 : ∀ a, ((times (bases G) a * (times (bases G) a - 1) : ℕ) : ℤ) = (times (bases G) a : ℤ) * (times (bases G) a - 1) := fun a => by
    rcases Nat.eq_zero_or_pos (times (bases G) a) with e | e
    · rw [e]; simp
    · push_cast [Nat.cast_sub e]; ring
  simp only [e0] at h'
  have e1 : ∑ p : Y × Y with p.1 ∉ P ∧ p.2 ∉ P ∧ Mates (bases G) p.1 p.2 ∧ 2 ≤ times (bases G) p.1 ∧ 2 ≤ times (bases G) p.2,
      (((times (bases G) p.1 : ℤ) - 1) * (times (bases G) p.2 - 1)) ≤
      ∑ p : Y × Y with p.1 ∉ P ∧ p.2 ∉ P ∧ Mates (bases G) p.1 p.2 ∧ 2 ≤ times (bases G) p.1 ∧ 2 ≤ times (bases G) p.2, ((supply G p).card : ℤ) :=
    Finset.sum_le_sum fun p hp => by
      obtain ⟨-, -, -, m, r1, r2⟩ := Finset.mem_filter.1 hp
      have := supply_mates hq m
      have k : (((times (bases G) p.1 - 1) * (times (bases G) p.2 - 1) : ℕ) : ℤ) ≤ (supply G p).card := by exact_mod_cast this
      push_cast [Nat.cast_sub (show 1 ≤ times (bases G) p.1 by omega), Nat.cast_sub (show 1 ≤ times (bases G) p.2 by omega)] at k
      exact k
  have e2 : ∑ p : Y × Y with F.Adj p.1 p.2, ((times (bases G) p.1 : ℤ) * times (bases G) p.2) ≤ ∑ p : Y × Y with F.Adj p.1 p.2, ((supply G p).card : ℤ) :=
    Finset.sum_le_sum fun p hp => by
      have k := hF _ _ (Finset.mem_filter.1 hp).2
      exact_mod_cast supply_extra k.2.2.1 k.2.2.2
  unfold budget2
  simp only [Finset.sum_sub_distrib (s := Finset.univ.filter _), Finset.sum_const, nsmul_eq_mul, mul_one]
  push_cast
  linarith

end NineCover
