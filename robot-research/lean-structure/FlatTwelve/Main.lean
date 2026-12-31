import FlatTwelve.Frame
import NineTransfer.Main
import ThreeWings.Main
import ThreeWings.Numbers

/-!
# Twelve bases on 29 rays: every ray is in at most two of them (math-model 056af and 056ag): the theorems

* `load_star`, `active_star`, `order_star`: the counts at the start of both texts; `form_of` (in `Frame.lean`): the hand part of the choice of the frame;
* `no_extra_neighbour`: **056af**;  `flat`: **056ag**;  `flat'`: the same with the searches behind 056v and 057zh written out.

Hypotheses that are not proved in Lean: the two searches `ThreeSidesSearch` and `TwoSidesSearch`, and the earlier results in the structure `Earlier`.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate
open TwoHighStars (AtMostOne Interiors sharedMates)
open ActiveProblem (NoExtraThreeTwo)
open ThreeWings (Star)
open HeightSupports (away)
open ActiveProblem (mem_away)

namespace FlatTwelve

variable {V : Type} [Fintype V] {x : V → E} {o : V} {H m : ℕ}

local notation "𝔾" => orthGraph x

/-! ### 1. The counts -/

/-- **056af, section 1**: `b = k(X) = H + (number of extra neighbours of X)`. -/
theorem load_star (S : Star x o H) : load 𝔾 o = H + extraDeg 𝔾 o := by
  rw [← S.count]
  unfold load sharedMates extraDeg
  rw [← Finset.card_union_of_disjoint, Finset.card_eq_sum_ones]
  · symm
    refine Finset.sum_subset_zero_on_sdiff (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
    · rcases Finset.mem_union.1 hy with h | h
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2.1⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2.1⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hy
      have a := (Finset.mem_filter.1 h1).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and] at h2
      have t : Together 𝔾 o y := by_contra fun n => h2.2 ⟨a, n⟩
      have := h2.1 a t
      unfold cost; rw [ite_eq_left t]; omega
    · rcases Finset.mem_union.1 hy with h | h
      · obtain ⟨-, a, t, k⟩ := Finset.mem_filter.1 h
        have := S.others y a.ne'
        unfold cost; rw [ite_eq_left t]; omega
      · obtain ⟨-, a, t⟩ := Finset.mem_filter.1 h
        have h1 := S.others y a.ne'
        have h2 := S.twelve.one_le y
        have h3 : mul 𝔾 y ≠ 2 := fun k => t (S.mates y a k)
        unfold cost; rw [ite_eq_right t]; omega
  · exact Finset.disjoint_left.2 fun y h1 h2 => (Finset.mem_filter.1 h2).2.2 (Finset.mem_filter.1 h1).2.2.1

/-- Rays in two bases, when one ray is in three and the others in at most two: `34 - N`. -/
theorem ordinary_count (h : Twelve x) (h3 : mul 𝔾 o = 3) (low : ∀ v, v ≠ o → mul 𝔾 v ≤ 2) :
    (Finset.univ.filter fun v => mul 𝔾 v = 2).card + Fintype.card V = 34 := by
  have a := ThreeWings.sum_mul 𝔾
  rw [h.twelve, ← Finset.add_sum_erase _ _ (Finset.mem_univ o), h3] at a
  have b : ∑ v ∈ Finset.univ.erase o, mul 𝔾 v = (Finset.univ.erase o).card + ((Finset.univ.erase o).filter fun v => mul 𝔾 v = 2).card := by
    rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := low v (Finset.ne_of_mem_erase hv)
    have := h.one_le v
    split_ifs <;> omega
  have c : (Finset.univ.erase o).filter (fun v => mul 𝔾 v = 2) = Finset.univ.filter fun v => mul 𝔾 v = 2 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun h => h.2, fun h => ⟨by rintro rfl; omega, h⟩⟩
  have d := Finset.card_erase_add_one (Finset.mem_univ o)
  rw [Finset.card_univ] at d
  rw [c] at b; omega

/-- **056af, section 1**: the number of other rays in two bases is `34 - N - H`, and they are active: `twofold 𝔾 o` are the rays in two bases that are not at a right
angle to `X`. -/
theorem active_star (S : Star x o H) : (NineTransfer.twofold 𝔾 o).card + H + Fintype.card V = 34 := by
  rw [← ordinary_count S.twelve S.three S.others, ← S.count]
  congr 1
  unfold NineTransfer.twofold sharedMates
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨-, h⟩ | ⟨a, -, k⟩)
      · exact h
      · exact le_antisymm (S.others v a.ne') k
    · intro h
      by_cases a : (𝔾).Adj o v
      · exact Or.inr ⟨a, S.mates v a h, h.ge⟩
      · exact Or.inl ⟨⟨by rintro rfl; have := S.three; omega, a⟩, h⟩
  · exact Finset.disjoint_left.2 fun y h1 h2 => (Finset.mem_filter.1 h1).2.1.2 (Finset.mem_filter.1 h2).2.1

/-- At most one ordinary mate in each of three bases: `H ≤ 3`. -/
theorem wings_le (S : Star x o H) : H ≤ 3 := by
  rw [← S.count, ← S.three]
  have key : ∀ y ∈ Finset.univ.filter fun w => (𝔾).Adj o w ∧ Together 𝔾 o w ∧ 2 ≤ mul 𝔾 w, ∃ t ∈ (bases 𝔾).filter fun t => o ∈ t, y ∈ t := fun y hy => by
    obtain ⟨-, -, ⟨t, tb, ot, yt⟩, -⟩ := Finset.mem_filter.1 hy
    exact ⟨t, Finset.mem_filter.2 ⟨tb, ot⟩, yt⟩
  have : Nonempty V := ⟨o⟩
  choose! f hf hf' using key
  refine Finset.card_le_card_of_injOn f hf fun y hy z hz e => ?_
  have two : ∀ {y}, y ∈ (Finset.univ.filter fun w => (𝔾).Adj o w ∧ Together 𝔾 o w ∧ 2 ≤ mul 𝔾 w) → mul 𝔾 y = 2 := fun {y} hy => by
    obtain ⟨-, a, -, k⟩ := Finset.mem_filter.1 hy
    exact le_antisymm (S.others y a.ne') k
  obtain ⟨tb, ot⟩ := Finset.mem_filter.1 (hf y hy)
  exact S.single _ tb ot y (hf' y hy) z (e ▸ hf' z hz) (two hy) (two hz)

/-- **`b ≤ 3`**, from 057zh. -/
theorem load_le (L : SixUntouched.LoadBound) (S : Star x o H) : load 𝔾 o ≤ 3 := by
  have := L x S.ks S.twelve.order o
  rw [S.three, S.twelve.twelve] at this; omega

/-- `b` as a number of bases: at most three of the nine bases without `X` contain a ray at a right angle to `X`. -/
theorem contexts_le (L : SixUntouched.LoadBound) (S : Star x o H) : (NineTransfer.contexts 𝔾 o).card ≤ 3 := by
  have a := SixUntouched.free_card_eq ⟨S.ks.ne_zero, S.ks.not_parallel⟩ o
  have N := NineTransfer.Nine.of S.ks (r := 3) S.twelve.twelve S.three fun v h => S.others v h.1
  have b := NineTransfer.nine_away N
  have l := load_le L S
  rw [S.three, S.twelve.twelve] at a
  have c : free 𝔾 o ⊆ away 𝔾 o \ NineTransfer.contexts 𝔾 o := fun t ht => by
    obtain ⟨h1, h2⟩ := mem_free.1 ht
    refine Finset.mem_sdiff.2 ⟨mem_away.2 ⟨h1, fun ho => ?_⟩, fun h => ?_⟩
    · obtain ⟨y, hy, n, -⟩ := third h1 o o
      exact h2 y hy ((mem_bases.1 h1).1 _ ho _ hy n.symm)
    · obtain ⟨-, y, hy, oy⟩ := Finset.mem_filter.1 h; exact h2 y hy oy
  have d := Finset.card_le_card c
  have sub : NineTransfer.contexts 𝔾 o ⊆ away 𝔾 o := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset sub] at d
  have := Finset.card_le_card sub
  omega

/-! ### 2. The situation -/

/-- With 056v and 056z: a ray in three bases, no base at it with two ordinary mates. -/
theorem star_of (A : AtMostOne) (Z : NoExtraThreeTwo) (h : Twelve x) (h29 : 29 ≤ Fintype.card V) (h3 : mul 𝔾 o = 3)
    (hs : ∀ t ∈ bases 𝔾, o ∈ t → ∀ y ∈ t, ∀ z ∈ t, mul 𝔾 y = 2 → mul 𝔾 z = 2 → y = z) : Star x o (sharedMates 𝔾 o) :=
  ⟨h, h29, h3, fun v n => by
      have a := h.le_three v
      by_contra k
      exact n (Finset.card_le_one.1 (A x h h29) v (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩) o (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)),
    fun y oy y2 => by_contra fun n => Z x h h29 o y ⟨oy, n⟩ h3 y2, hs, rfl⟩

/-- **No system with `H ≥ 1` ordinary mates and `k(X) = b`**, if the search for these numbers leaves nothing. -/
theorem no_star (I : Interiors m) (B : LastPattern.EightBound) (L : SixUntouched.LoadBound) {N b : ℕ} (F : NoForm N H b m) (h1 : 1 ≤ H)
    (hN : Fintype.card V = N) (hb : load 𝔾 o = b) : ¬Star x o H := fun S => by
  subst hN; subst hb
  obtain ⟨place, p, l, k⟩ := form_of S h1 I B L
  exact F _ _ _ _ k

/-! ### 3. The theorems -/

/-- **The theorem of 056af.** -/
theorem no_extra_neighbour (A : AtMostOne) (Z : NoExtraThreeTwo) (L : SixUntouched.LoadBound) (I : Interiors 15) (B : LastPattern.EightBound)
    (Q : ThreeSidesSearch) : NoExtraNeighbour := by
  intro V _ x h h29 o h3 h2 hs w hw
  have S := star_of A Z h h29.ge h3 hs
  rw [h2] at S
  have a := load_star S
  have b := load_le L S
  have c : 0 < extraDeg (orthGraph x) o := Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩⟩
  exact no_star I B L Q (by norm_num) h29 (by omega) S

/-- **056ag, the main step: no ray is in three bases.** -/
theorem no_threefold (A : Earlier) (Q₃ : ThreeSidesSearch) (Q₂ : TwoSidesSearch) (h : Twelve x) (h29 : Fintype.card V = 29) (o : V) : mul 𝔾 o ≠ 3 := by
  intro h3
  have S := star_of A.one_high A.no32 h h29.ge h3 fun t ht ot y yt z zt my mz => by_contra fun n => A.no322 x h h29.ge t ht o ot y yt z zt n h3 my mz
  have N := NineTransfer.Nine.of S.ks (r := 3) S.twelve.twelve S.three fun v h => S.others v h.1
  have a := active_star S
  have q := (NineTransfer.at_most_three N A.nine A.external (contexts_le A.six S)).1
  have H3 := wings_le S
  have b := load_le A.six S
  have c := load_star S
  generalize sharedMates 𝔾 o = H at *
  obtain rfl | rfl : H = 3 ∨ H = 2 := by omega
  · exact ThreeWings.no_star A.interiors A.eight A.wings (by norm_num) S
  · have e : extraDeg 𝔾 o = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun w _ =>
      no_extra_neighbour A.one_high A.no32 A.six A.interiors A.eight Q₃ x h h29 o h3 S.count S.single w)
    exact no_star A.interiors A.eight A.six Q₂ (by norm_num) h29 (by omega) S

/-- **The theorem of 056ag.** -/
theorem flat (A : Earlier) (Q₃ : ThreeSidesSearch) (Q₂ : TwoSidesSearch) : Flat := by
  intro V _ x h h29
  have two : ∀ v, mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2 := fun v => by
    have := h.one_le v
    have := h.le_three v
    have := no_threefold A Q₃ Q₂ h h29 v
    omega
  refine ⟨two, ?_⟩
  have a := ThreeWings.sum_mul (orthGraph x)
  have b : ∑ v, mul (orthGraph x) v = Fintype.card V + (Finset.univ.filter fun v => mul (orthGraph x) v = 2).card := by
    rw [Finset.card_filter, ← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rcases two v with h | h <;> simp [h]
  rw [h.twelve, b, h29] at a
  omega

/-- **The same with the inputs of 056v and 057zh written out**: then every hypothesis is a computer search or a table of an earlier text, or 056o, 056z, 056bm, 057k. -/
theorem flat' (S₆ : SixUntouched.SixSearch) (E₆ : SixUntouched.Earlier) (S₇ : SevenApart30.SevenSearch) (S₃ : TwoThreefold.HighSearch)
    (T : ThreeStars.CentreTable) (D : TwoHighStars.DoubleSearch) (O : NoThreeTwoTwo) (Z : NoExtraThreeTwo) (N : NineTransfer.Searches)
    (X : NineTransfer.ExternalNine) (W : ThreeWings.WingSearch) (B : LastPattern.EightBound) (Q₃ : ThreeSidesSearch) (Q₂ : TwoSidesSearch) : Flat :=
  flat ⟨TwoHighStars.atMostOne E₆.interiors S₇ S₃ T D, O, Z, SixUntouched.loadBound S₆ E₆, N, X, W, E₆.interiors, B⟩ Q₃ Q₂

end FlatTwelve
