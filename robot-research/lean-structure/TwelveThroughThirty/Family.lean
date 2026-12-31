import TwelveThroughThirty.Restore

/-!
# Families of disjoint bases and their missing contacts

* `inner_missed`: in a family `R` of disjoint bases without an external triangle: ordered pairs without a contact, from a bound on the contacts;
* `nine`: two bases `X`, `Y` are omitted, the other nine are disjoint: at least six contacts are missing among them (057i), so
  `6 + missed X + missed Y (without X) ≤ U`;
* `eight`: at least four are missing among eight (057k).
-/

open scoped InnerProductSpace
open Classical TriangleRules

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TwelveThroughThirty

open EndPrices
open TwoMoreLines (Covered11 ContactBound)

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem Miss.symm {s t : Finset V} (h : Miss 𝔾 s t) : Miss 𝔾 t s := ⟨h.1.symm, fun a ha b hb o => h.2 b hb a ha o.symm⟩

theorem not_miss_self {t : Finset V} (ht : t ∈ bases 𝔾) : ¬Miss 𝔾 t t := fun h => by
  have := Finset.disjoint_self_iff_empty t |>.1 h.1
  have h3 := (mem_bases.1 ht).card_eq
  rw [this] at h3; simp at h3

theorem mem_missed {s t : Finset V} : s ∈ missed 𝔾 t ↔ s ∈ bases 𝔾 ∧ Miss 𝔾 t s := by simp [missed]

/-- **The missing contacts in a family**: `R` consists of disjoint bases, and every other base has a ray that is in no member of `R`. -/
structure Family (x : V → E) (R : Finset (Finset V)) : Prop where
  sub : R ⊆ bases (orthGraph x)
  disj : ∀ s ∈ R, ∀ t ∈ R, s ≠ t → Disjoint s t
  own : ∀ r ∈ bases (orthGraph x), r ∉ R → ∃ v ∈ r, ∀ s ∈ R, v ∉ s

theorem Family.noTriangle {R : Finset (Finset V)} (F : Family x R) : ∀ s ∈ R, ∀ t ∈ R, ∀ r ∈ R, s ≠ t → s ≠ r → t ≠ r →
    ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ r, ¬((𝔾).Adj a b ∧ (𝔾).Adj a c ∧ (𝔾).Adj b c) := by
  rintro s hs t ht r hr hst hsr htr a ha b hb c hc ⟨ab, ac, bc⟩
  have hB := base_of ab ac bc
  by_cases hR : ({a, b, c} : Finset V) ∈ R
  · have e1 : ({a, b, c} : Finset V) = s := by
      by_contra hn; exact Finset.disjoint_left.1 (F.disj _ hR _ hs hn) (by simp) ha
    have e2 : ({a, b, c} : Finset V) = t := by
      by_contra hn; exact Finset.disjoint_left.1 (F.disj _ hR _ ht hn) (by simp) hb
    exact hst (e1.symm.trans e2)
  · obtain ⟨v, hv, h⟩ := F.own _ hB hR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [h s hs ha, h t ht hb, h r hr hc]

/-- The ordered pairs of the family: with and without a contact. -/
theorem Family.pairs {R : Finset (Finset V)} (F : Family x R) :
    ({p ∈ R ×ˢ R | p.1 ≠ p.2 ∧ ∃ a ∈ p.1, ∃ b ∈ p.2, (𝔾).Adj a b} : Finset (Finset V × Finset V)).card
      + ∑ t ∈ R, ({s ∈ R | Miss 𝔾 t s} : Finset (Finset V)).card = R.card * R.card - R.card := by
  have h1 : ∑ t ∈ R, ({s ∈ R | Miss 𝔾 t s} : Finset (Finset V)).card = ({p ∈ R ×ˢ R | Miss 𝔾 p.1 p.2} : Finset (Finset V × Finset V)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_product]
  rw [h1, ← Finset.card_union_of_disjoint, ← Finset.offDiag_card]
  · congr 1; ext ⟨s, t⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨h1, h2⟩, h3, -⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨h1, h2, h3⟩
      · exact ⟨h1, h2, fun e => not_miss_self (F.sub h1) (e ▸ h3)⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases h : ∃ a ∈ s, ∃ b ∈ t, (𝔾).Adj a b
      · exact Or.inl ⟨⟨h1, h2⟩, h3, h⟩
      · exact Or.inr ⟨⟨h1, h2⟩, F.disj s h1 t h2 h3, fun a ha b hb o => h ⟨a, ha, b, hb, o⟩⟩
  · rw [Finset.disjoint_left]
    rintro ⟨s, t⟩ h1 h2
    obtain ⟨-, -, a, ha, b, hb, o⟩ := Finset.mem_filter.1 h1
    exact (Finset.mem_filter.1 h2).2.2 a ha b hb o

theorem Family.nine_missed (H : ContactBound 9 30) (h : IsKS x) {R : Finset (Finset V)} (F : Family x R) (c : R.card = 9) :
    12 ≤ ∑ t ∈ R, ({s ∈ R | Miss 𝔾 t s} : Finset (Finset V)).card := by
  have h1 := TwoMoreLines.family_contacts h F.sub F.disj F.noTriangle (N := 30) (by rw [c]; exact H)
  have h2 := F.pairs
  rw [c] at h2
  omega

theorem Family.eight_missed (H : LastPattern.EightBound) (h : IsKS x) (h12 : (bases 𝔾).card ≤ 12) {R : Finset (Finset V)} (F : Family x R)
    (c : R.card = 8) : 8 ≤ ∑ t ∈ R, ({s ∈ R | Miss 𝔾 t s} : Finset (Finset V)).card := by
  have h1 := LastPattern.eight_contacts H h h12 c F.sub F.disj F.noTriangle
  have h2 := F.pairs
  rw [c] at h2
  omega

/-- The missing contacts of a base inside a set of bases. -/
theorem card_miss (R : Finset (Finset V)) (t : Finset V) : ({s ∈ R | Miss 𝔾 t s} : Finset (Finset V)).card = ∑ s ∈ R, if Miss 𝔾 t s then 1 else 0 :=
  Finset.card_filter _ _

/-- The bases without a contact to `Y`, except `X`. -/
theorem missed_split {X Y : Finset V} (hX : X ∈ bases 𝔾) (hXY : X ≠ Y) (hY : Y ∈ bases 𝔾) :
    ∑ t ∈ bases 𝔾, (missed 𝔾 t).card = ∑ t ∈ ((bases 𝔾).erase X).erase Y, ({s ∈ ((bases 𝔾).erase X).erase Y | Miss 𝔾 t s} : Finset (Finset V)).card
      + 2 * (missed 𝔾 X).card + 2 * ((missed 𝔾 Y).erase X).card := by
  set R := ((bases 𝔾).erase X).erase Y with hR
  have xR : X ∉ R := by simp [hR]
  have yR : Y ∉ insert X R := by simp [hR, hXY.symm]
  have e : bases 𝔾 = insert Y (insert X R) := by
    ext t; simp only [hR, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro h; by_cases h1 : t = Y
      · exact Or.inl h1
      · by_cases h2 : t = X
        exacts [Or.inr (Or.inl h2), Or.inr (Or.inr ⟨h1, h2, h⟩)]
    · rintro (rfl | rfl | h)
      exacts [hY, hX, h.2.2]
  have m : ∀ t, (missed 𝔾 t).card = (if Miss 𝔾 t Y then 1 else 0) + ((if Miss 𝔾 t X then 1 else 0) + ∑ s ∈ R, if Miss 𝔾 t s then 1 else 0) := fun t => by
    unfold missed; rw [Finset.card_filter]; conv_lhs => rw [e]
    rw [Finset.sum_insert yR, Finset.sum_insert xR]
  have m' : ((missed 𝔾 Y).erase X).card = ∑ s ∈ R, if Miss 𝔾 Y s then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1; ext s
    simp only [hR, Finset.mem_erase, mem_missed, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨fun e => not_miss_self hY (e ▸ h3), h1, h2⟩, h3⟩
    · rintro ⟨⟨-, h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  have sy : ∀ s t, (if Miss 𝔾 s t then 1 else 0) = if Miss 𝔾 t s then 1 else 0 := fun s t => by
    by_cases h : Miss 𝔾 s t
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
  have c1 : ∑ t ∈ bases 𝔾, (missed 𝔾 t).card = (missed 𝔾 Y).card + ((missed 𝔾 X).card + ∑ t ∈ R, (missed 𝔾 t).card) := by
    conv_lhs => rw [e]
    rw [Finset.sum_insert yR, Finset.sum_insert xR]
  have c2 : ∑ t ∈ R, (missed 𝔾 t).card = ∑ t ∈ R, (if Miss 𝔾 Y t then 1 else 0) + (∑ t ∈ R, (if Miss 𝔾 X t then 1 else 0) +
      ∑ t ∈ R, ({s ∈ R | Miss 𝔾 t s} : Finset (Finset V)).card) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by rw [m, sy t Y, sy t X, card_miss]
  rw [c1, c2, m', m Y, m X, ite_eq_right (not_miss_self hX), ite_eq_right (not_miss_self hY), sy X Y]
  ring

/-- **Two omitted bases** (057i): `6 + missed X + missed Y ≤ U`, doubled; a pair `X, Y` without a contact counts once. -/
theorem nine (H : ContactBound 9 30) (S : Covered11 x) {X Y : Finset V} (hX : X ∈ bases 𝔾) (hY : Y ∈ bases 𝔾) (hXY : X ≠ Y)
    (F : Family x (((bases 𝔾).erase X).erase Y)) :
    12 + 2 * (missed 𝔾 X).card + 2 * ((missed 𝔾 Y).erase X).card ≤ ∑ t ∈ bases 𝔾, (missed 𝔾 t).card := by
  have h1 := F.nine_missed H S.ks (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hXY.symm, hY⟩), Finset.card_erase_of_mem hX, S.eleven])
  rw [missed_split hX hXY hY]
  omega

/-- When the other bases form a family: `X`, `Y` contain all centres but at most... every centre lies in `X` or `Y`, and `X`, `Y` have private rays. -/
theorem family_of (S : Covered11 x) {X Y : Finset V} (hX : X ∈ bases 𝔾) (hY : Y ∈ bases 𝔾) (hc : ∀ v, IsShared 𝔾 v → v ∈ X ∨ v ∈ Y)
    (vX : ∃ v ∈ X, ¬IsShared 𝔾 v) (vY : ∃ v ∈ Y, ¬IsShared 𝔾 v) : Family x (((bases 𝔾).erase X).erase Y) := by
  refine ⟨fun t ht => (Finset.mem_erase.1 (Finset.mem_erase.1 ht).2).2, fun s hs t ht hst => ?_, fun r hr hrR => ?_⟩
  · refine Finset.disjoint_left.2 fun u us ut => ?_
    obtain ⟨s1, s2, s3⟩ := by simpa only [Finset.mem_erase] using hs
    obtain ⟨t1, t2, t3⟩ := by simpa only [Finset.mem_erase] using ht
    have h2 : (SharedWinner.basesAt (bases 𝔾) u).card ≤ 2 := by have := S.flat u; unfold numBases at this; omega
    have hu : IsShared 𝔾 u := Finset.one_lt_card.2 ⟨s, SharedWinner.mem_basesAt.2 ⟨s3, us⟩, t, SharedWinner.mem_basesAt.2 ⟨t3, ut⟩, hst⟩
    have key : ∀ Z ∈ bases 𝔾, u ∈ Z → s ≠ Z → t ≠ Z → False := fun Z hZ uZ sZ tZ => by
      have : ({s, t, Z} : Finset (Finset V)) ⊆ SharedWinner.basesAt (bases 𝔾) u := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        exacts [SharedWinner.mem_basesAt.2 ⟨s3, us⟩, SharedWinner.mem_basesAt.2 ⟨t3, ut⟩, SharedWinner.mem_basesAt.2 ⟨hZ, uZ⟩]
      have := Finset.card_le_card this
      rw [Finset.card_eq_three.2 ⟨s, t, Z, hst, sZ, tZ, rfl⟩] at this
      omega
    rcases hc u hu with h | h
    exacts [key X hX h s2 t2, key Y hY h s1 t1]
  · have : r = X ∨ r = Y := by
      by_contra h; push Not at h
      exact hrR (Finset.mem_erase.2 ⟨h.2, Finset.mem_erase.2 ⟨h.1, hr⟩⟩)
    rcases this with rfl | rfl
    · obtain ⟨v, hv, h⟩ := vX
      refine ⟨v, hv, fun s hs hvs => ?_⟩
      obtain ⟨s1, s2, s3⟩ := by simpa only [Finset.mem_erase] using hs
      exact s2 (private_base S h s3 hX hvs hv)
    · obtain ⟨v, hv, h⟩ := vY
      refine ⟨v, hv, fun s hs hvs => ?_⟩
      obtain ⟨s1, s2, s3⟩ := by simpa only [Finset.mem_erase] using hs
      exact s1 (private_base S h s3 hY hvs hv)

end TwelveThroughThirty
