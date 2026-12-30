import FiveLoose.Partner

/-!
# The reduction to two rays over at most five bases

`noTight_of`: the statements `Pick 3 (1/4)`, `Pick 4 (1/3)` and `Pick 5 (1/2)` exclude the case of equality of math-model 041b.
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree OneException
open scoped InnerProductSpace

namespace OneException.Indep
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {h : V} (S : Indep x T h)
include S
open FiveLoose (nbZ Pick)

/-- A base through `h` with just one neighbour has a private ray. -/
theorem private_ray {B : Finset V} (hB : B ∈ marked T h) (h1 : (nbY T h B).card = 1) : ∃ p ∈ sideP T h, p ∈ B := by
  obtain ⟨hBT, hhB⟩ := mem_marked.1 hB
  have hBZ := marked_mem_Z hB
  obtain ⟨D, hD⟩ := Finset.card_eq_one.1 h1
  obtain ⟨hDY, e⟩ := Finset.mem_filter.1 (by rw [← nbY, hD]; simp : D ∈ (sideY T h).filter fun A => (ordGraph h).Adj B A)
  obtain ⟨nBD, u, hu, uB, uD⟩ := e
  obtain ⟨p, hpB, hph, hpu, -⟩ := third (S.three hBT) hhB uB hu.symm
  have hDT := (mem_free.1 (Y_sub hDY)).1
  refine ⟨p, mem_P.2 ⟨hph, ⟨B, hBZ, hpB⟩, fun A hA hpA => ?_⟩, hpB⟩
  have : A ∈ nbY T h B := Finset.mem_filter.2 ⟨hA, fun e => (mem_Z.1 hBZ).2 (e ▸ Y_sub hA), p, hph, hpB, hpA⟩
  rw [hD, Finset.mem_singleton] at this
  subst this
  exact hpu (S.share hBT hDT nBD hpB uB hpA uD)

/-- Three loose bases, `h` in at least four bases. -/
theorem no_three (hn : (Partial.raysOf T).card ≤ 30) (hk : Pick 3 (1 / 4)) (h0 : (alone T h).card = 0) (ht : 4 ≤ (marked T h).card)
    (hl : (loose T h).card = 3) : False := by
  obtain ⟨-, -, h8, h5, -, -, -⟩ := S.numbers hn
  have h1 := loose_card (T := T) (h := h)
  have h2 := Finset.card_eq_zero.1 h0
  obtain ⟨B, hB, h3⟩ : ∃ B ∈ marked T h, (nbY T h B).card = 1 := by
    by_contra! hcon
    have := S.nbrs_card (F := ∅) (k := 2) fun B hB => by
      have := S.one_nbr (B := B) (by rw [h2]; exact hB)
      have := hcon B (Finset.mem_sdiff.1 hB).1
      omega
    rw [Finset.sdiff_empty] at this
    omega
  obtain ⟨p, hp, hpB⟩ := S.private_ray hB h3
  refine S.no_partner hn (by norm_num) hk hl.le (g := 4) (by norm_num) hB hp hpB fun s _ _ _ => ?_
  have : ((sideP T h).filter fun q => q ≠ p ∧ q ∉ Partial.raysOf (nbZ T h B s)) ⊆ (sideP T h).erase p := fun q hq => by
    obtain ⟨h3, h4, -⟩ := Finset.mem_filter.1 hq; exact Finset.mem_erase.2 ⟨h4, h3⟩
  have := Finset.card_le_card this
  rw [Finset.card_erase_of_mem hp] at this
  omega

/-- Four loose bases, `h` in four bases. -/
theorem no_four (hn : (Partial.raysOf T).card ≤ 30) (hk : Pick 4 (1 / 3)) (h0 : (alone T h).card = 0) (ht : (marked T h).card = 4)
    (hl : (loose T h).card = 4) : False := by
  obtain ⟨-, -, h8, h5, hZ, hX, -⟩ := S.numbers hn
  have h1 := loose_card (T := T) (h := h)
  have h2 := Finset.card_eq_zero.1 h0
  have hy : (sideY T h).card = 4 := by omega
  have yT : ∀ {A}, A ∈ sideY T h → A ∈ T := fun hA => (mem_free.1 (Y_sub hA)).1
  have ge : ∀ B ∈ marked T h, 1 ≤ (nbY T h B).card := fun B hB => S.one_nbr (by rw [h2, Finset.sdiff_empty]; exact hB)
  -- every base of `Y` has exactly one neighbour through `h`, and conversely
  have hU : ((marked T h).biUnion (nbY T h)).card = ∑ B ∈ marked T h, (nbY T h B).card := Finset.card_biUnion fun B hB C hC n => by
    refine Finset.disjoint_left.2 fun A hA hA' => n ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hA
    exact S.one_marked (yT h1) (mem_unmarked.1 (free_unmarked (Y_sub h1))).2 hB hC h2 (Finset.mem_filter.1 hA').2
  have hUs : (marked T h).biUnion (nbY T h) ⊆ sideY T h := Finset.biUnion_subset.2 fun B _ => Finset.filter_subset _ _
  have hUc := Finset.card_le_card hUs
  have ge' := Finset.sum_le_sum ge
  rw [Finset.sum_const, smul_eq_mul, mul_one, ht] at ge'
  have one : ∀ B ∈ marked T h, (nbY T h B).card = 1 := fun B hB => by
    refine ((Finset.sum_eq_sum_iff_of_le ge).1 ?_ B hB).symm
    rw [Finset.sum_const, smul_eq_mul, mul_one, ht]; omega
  have hUe : (marked T h).biUnion (nbY T h) = sideY T h := Finset.eq_of_subset_of_card_le hUs (by omega)
  have mate : ∀ A ∈ sideY T h, ∃ B ∈ marked T h, nbY T h B = {A} := fun A hA => by
    rw [← hUe] at hA
    obtain ⟨B, hB, h3⟩ := Finset.mem_biUnion.1 hA
    obtain ⟨C, hC⟩ := Finset.card_eq_one.1 (one B hB)
    rw [hC, Finset.mem_singleton] at h3
    exact ⟨B, hB, h3 ▸ hC⟩
  obtain ⟨X₁, X₂, hne, hXX⟩ := Finset.card_eq_two.1 (by omega : ((sideZ T h).filter fun A => h ∉ A).card = 2)
  have hX₁ : X₁ ∈ sideZ T h ∧ h ∉ X₁ := Finset.mem_filter.1 (by rw [hXX]; simp : X₁ ∈ (sideZ T h).filter fun A => h ∉ A)
  have hX₂ : X₂ ∈ sideZ T h ∧ h ∉ X₂ := Finset.mem_filter.1 (by rw [hXX]; simp : X₂ ∈ (sideZ T h).filter fun A => h ∉ A)
  have hZX : ∀ B ∈ sideZ T h, B ∈ marked T h ∨ B = X₁ ∨ B = X₂ := fun B hB => by
    by_cases e : h ∈ B
    · exact Or.inl (mem_marked.2 ⟨(mem_Z.1 hB).1, e⟩)
    · right
      have : B ∈ (sideZ T h).filter fun A => h ∉ A := Finset.mem_filter.2 ⟨hB, e⟩
      rw [hXX] at this; simpa using this
  -- a base of `Z` that misses `h` and has three neighbours has no private ray
  have full : ∀ X ∈ sideZ T h, ((sideY T h).filter fun A => ¬(ordGraph h).Adj A X).card ≤ 1 → ∀ p ∈ sideP T h, p ∉ X := fun X hX h3 p hp hpX => by
    have h4 : 3 ≤ ((sideY T h).filter fun A => (ordGraph h).Adj A X).card := by
      have := Finset.card_filter_add_card_filter_not (s := sideY T h) (fun A => (ordGraph h).Adj A X)
      omega
    have ex : ∀ A, ∃ v, A ∈ ((sideY T h).filter fun A => (ordGraph h).Adj A X) → v ∈ A ∧ v ∈ X := fun A => by
      by_cases e : A ∈ ((sideY T h).filter fun A => (ordGraph h).Adj A X)
      · obtain ⟨-, v, -, h6, h7⟩ := (Finset.mem_filter.1 e).2
        exact ⟨v, fun _ => ⟨h6, h7⟩⟩
      · exact ⟨h, fun e' => absurd e' e⟩
    choose f hf using ex
    have h6 : (((sideY T h).filter fun A => (ordGraph h).Adj A X).image f).card = ((sideY T h).filter fun A => (ordGraph h).Adj A X).card :=
      Finset.card_image_of_injOn fun A hA B hB e => by
        by_contra n
        have e : f A = f B := e
        exact S.free_disj (Y_sub (Finset.mem_filter.1 hA).1) (Y_sub (Finset.mem_filter.1 hB).1) n (hf A hA).1 (e ▸ (hf B hB).1)
    have h7 : insert p (((sideY T h).filter fun A => (ordGraph h).Adj A X).image f) ⊆ X := Finset.insert_subset hpX fun v hv => by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hv; exact (hf A hA).2
    have h8 := Finset.card_le_card h7
    rw [Finset.card_insert_of_notMem fun e => by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 e
      exact (mem_P.1 hp).2.2 A (Finset.mem_filter.1 hA).1 (hf A hA).1, S.three (mem_Z.1 hX).1] at h8
    omega
  obtain ⟨X, hX, hU2⟩ : ∃ X, (X = X₁ ∨ X = X₂) ∧ 2 ≤ ((sideY T h).filter fun A => ¬(ordGraph h).Adj A X).card := by
    by_contra! hcon
    have f1 := full X₁ hX₁.1 (by have := hcon X₁ (Or.inl rfl); omega)
    have f2 := full X₂ hX₂.1 (by have := hcon X₂ (Or.inr rfl); omega)
    have ex : ∀ p, ∃ B, p ∈ sideP T h → B ∈ marked T h ∧ p ∈ B := fun p => by
      by_cases hp : p ∈ sideP T h
      · obtain ⟨-, ⟨B, hB, hpB⟩, -⟩ := mem_P.1 hp
        rcases hZX B hB with h3 | rfl | rfl
        · exact ⟨B, fun _ => ⟨h3, hpB⟩⟩
        · exact absurd hpB (f1 p hp)
        · exact absurd hpB (f2 p hp)
      · exact ⟨∅, fun e => absurd e hp⟩
    choose f hf using ex
    have := Finset.card_le_card_of_injOn (s := sideP T h) (t := marked T h) f (fun p hp => (hf p hp).1) fun p hp q hq e => by
      have hp := Finset.mem_coe.1 hp
      have hq := Finset.mem_coe.1 hq
      by_contra n
      obtain ⟨hB, hpB⟩ := hf p hp
      have hqB := (hf q hq).2
      rw [← e] at hqB
      obtain ⟨D, hD⟩ := Finset.card_eq_one.1 (one _ hB)
      obtain ⟨hDY, -, u, hu, uB, uD⟩ := Finset.mem_filter.1 (by rw [← nbY, hD]; simp : D ∈ (sideY T h).filter fun A => (ordGraph h).Adj (f p) A)
      obtain ⟨w, -, -, -, hall⟩ := third (S.three (mem_marked.1 hB).1) hpB hqB n
      have := (mem_P.1 hp).1
      have := (mem_P.1 hq).1
      have a1 : u ≠ p := fun e => (mem_P.1 hp).2.2 D hDY (e ▸ uD)
      have a2 : u ≠ q := fun e => (mem_P.1 hq).2.2 D hDY (e ▸ uD)
      have b1 := hall u uB
      have b2 := hall h (mem_marked.1 hB).2
      rcases b1 with e | e | e
      · exact a1 e
      · exact a2 e
      rcases b2 with e' | e' | e'
      · exact this (by first | exact e'.symm | exact absurd e'.symm (mem_P.1 hp).1)
      · exact (mem_P.1 hq).1 e'.symm
      · exact hu (e.trans e'.symm)
    omega
  obtain ⟨A₁, hA₁, A₂, hA₂, nA⟩ := Finset.one_lt_card.1 hU2
  obtain ⟨hA₁, a1⟩ := Finset.mem_filter.1 hA₁
  obtain ⟨hA₂, a2⟩ := Finset.mem_filter.1 hA₂
  obtain ⟨X', hX'⟩ : ∃ X', ∀ B ∈ sideZ T h, B ∈ marked T h ∨ B = X ∨ B = X' := by
    rcases hX with rfl | rfl
    · exact ⟨X₂, hZX⟩
    · exact ⟨X₁, fun B hB => (hZX B hB).imp_right Or.symm⟩
  obtain ⟨B₁, hB₁, e1⟩ := mate A₁ hA₁
  obtain ⟨B₂, hB₂, e2⟩ := mate A₂ hA₂
  obtain ⟨p, hp, hpB⟩ := S.private_ray hB₁ (one _ hB₁)
  obtain ⟨q, hq, hqB⟩ := S.private_ray hB₂ (one _ hB₂)
  have nB : B₂ ≠ B₁ := fun e => by
    rw [e, e1] at e2; exact nA (Finset.singleton_injective e2)
  have hsub : ({A₁, A₂} : Finset (Finset V)) ⊆ sideY T h := by
    intro A hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA; rcases hA with rfl | rfl <;> assumption
  have hnb : nbZ T h B₁ {A₁, A₂} ⊆ {B₂, X'} := fun B hB => by
    obtain ⟨⟨h3, h4⟩, A, hA, e⟩ := mem_nbZ.1 hB
    have hAY := hsub hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA ⊢
    rcases hX' B h4 with h6 | rfl | h6
    · left
      have : A ∈ nbY T h B := Finset.mem_filter.2 ⟨hAY, e.symm⟩
      rcases hA with rfl | rfl
      · refine absurd (S.one_marked (yT hAY) (mem_unmarked.1 (free_unmarked (Y_sub hAY))).2 h6 hB₁ e.symm ?_) h3
        exact (Finset.mem_filter.1 (by rw [← nbY, e1]; simp : A ∈ (sideY T h).filter fun A => (ordGraph h).Adj B₁ A)).2
      · refine S.one_marked (yT hAY) (mem_unmarked.1 (free_unmarked (Y_sub hAY))).2 h6 hB₂ e.symm ?_
        exact (Finset.mem_filter.1 (by rw [← nbY, e2]; simp : A ∈ (sideY T h).filter fun A => (ordGraph h).Adj B₂ A)).2
    · rcases hA with rfl | rfl
      · exact absurd e a1
      · exact absurd e a2
    · exact Or.inr h6
  have h3 := S.hall (marked_mem_Z hB₁) hsub
  have h4 := (Finset.card_le_card hnb).trans Finset.card_le_two
  rw [Finset.card_pair nA] at h3
  have hnb' := Finset.eq_of_subset_of_card_le hnb (Finset.card_le_two.trans h3)
  have htight : (nbZ T h B₁ {A₁, A₂}).card = ({A₁, A₂} : Finset (Finset V)).card := by rw [Finset.card_pair nA]; omega
  refine S.no_partner hn (by norm_num) hk hl.le (g := 3) (by norm_num) hB₁ hp hpB fun s _ _ hs => ?_
  have hqs : q ∈ Partial.raysOf (nbZ T h B₁ s) := by
    have h6 : B₂ ∈ nbZ T h B₁ {A₁, A₂} := by rw [hnb']; simp
    obtain ⟨h7, A, hA, e⟩ := mem_nbZ.1 h6
    exact mem_rays.2 ⟨B₂, mem_nbZ.2 ⟨h7, A, hs _ hsub htight hA, e⟩, hqB⟩
  have hpq : q ≠ p := fun e => nB (S.P_private hq (mem_marked.1 hB₂).1 (mem_marked.1 hB₁).1 hqB (e ▸ hpB))
  have : ((sideP T h).filter fun r => r ≠ p ∧ r ∉ Partial.raysOf (nbZ T h B₁ s)) ⊆ ((sideP T h).erase p).erase q := fun r hr => by
    obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.1 hr
    exact Finset.mem_erase.2 ⟨fun e => h5 (e ▸ hqs), Finset.mem_erase.2 ⟨h4, h3⟩⟩
  have := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq, hq⟩), Finset.card_erase_of_mem hp] at this
  omega

end OneException.Indep

namespace FiveLoose

/-- **The reduction**: three statements about two rays and at most five disjoint bases give the theorem. -/
theorem noTight_of (h3 : Pick 3 (1 / 4)) (h4 : Pick 4 (1 / 3)) (h5 : Pick 5 (1 / 2)) : NoTight := fun x T h S i i' => by
  by_contra hlt
  have hn : (Partial.raysOf T).card ≤ 30 := by omega
  have I : Indep x T h := ⟨S, i, i'⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := equalitySizes x T h ⟨S, i, i', hn⟩
  by_cases ht : (marked T h).card = 3
  · exact I.no_two hn h5 (by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 a4 with e | e; exacts [by have := a5 e; omega, by have := (a6 e).1; omega]) ht
  have h0 : (alone T h).card = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 a4 with e | e
    exacts [e, absurd (a6 e).2 ht]
  have := a5 h0
  by_cases hl : (loose T h).card = 3
  · exact I.no_three hn h3 h0 (by omega) hl
  · exact I.no_four hn h4 h0 (by omega) (by omega)

theorem oddCycle_of (h : NoTight) : OddCycle30 := fun x T a S hn => by
  by_contra! hno
  have i1 : ExposedIndependent (ordGraph a) T := by by_contra e; exact hno.1 (S.odd_cycle_of subset_rfl e)
  have i2 : ExposedIndependent (ordGraph a) (unmarked T a) := by by_contra e; exact hno.2 (S.odd_cycle_of unmarked_sub e)
  have := h x T a S i1 i2
  omega

theorem twoExtraOrCycle_of (h : NoTight) : TwoExtraOrCycle30 := fun x T hx hT hu hn => by
  by_cases e : ∃ v w, v ≠ w ∧ IsExtra x T v ∧ IsExtra x T w
  · exact Or.inl e
  obtain ⟨T₀, h2, a, S⟩ := exists_setup hx hT hu e
  exact Or.inr ⟨T₀, h2, a, S, oddCycle_of h x T₀ a S ((Finset.card_le_card (rays_mono h2)).trans hn)⟩

theorem twoExtra_of (h : NoTight) : TwoExtra30 := fun x T hx hT hu hn ⟨_, hf⟩ => by
  rcases twoExtraOrCycle_of h x T hx hT hu hn with e | ⟨T₀, h1, a, -, e | e⟩
  · exact e
  · exact absurd e (no_odd hf h1)
  · exact absurd e (no_odd hf (unmarked_sub.trans h1))

end FiveLoose
