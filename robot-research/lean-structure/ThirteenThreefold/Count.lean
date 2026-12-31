import ThirteenThreefold.Statement
import ThreeCuts.Main

/-!
# Section 1 of 057zi: three cuts, and the numbers `H`, `E`

`Four x a`: thirteen bases, `a` (the text's `X`) in four of them, with the results of 056as and 057zh.  `Four.horizontals`: `2 ≤ H + E ≤ 3`; `Four.shared`: `H ≥ 31 - N`;
`Four.nbr_le`, `Four.le_three`: every other ray is in at most three bases.
General: `horizontals_general`, any number of bases with `T = r(X) + 9`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away mem_away
open TwoThreefold CommonMate HeightSupports
open ActiveProblem (mem_away)
open NineTransfer (contexts inactiveRays activeRays mem_contexts away_card one_inactive ExternalNine)
open ThreeCuts

namespace ThirteenThreefold

variable {V : Type} [Fintype V] {x : V → E} {a b h u v w : V}

local notation "𝔾" => orthGraph x

/-- The two counts of shared mates agree. -/
lemma shared_eq (a : V) : TwoHighStars.sharedMates 𝔾 a = (NineCover.sharedMates x a).card := by
  unfold TwoHighStars.sharedMates NineCover.sharedMates Mate
  congr 1; ext w; simp only [Finset.mem_filter, and_assoc]

/-- The shared mates and the extra neighbours of `X` are exactly the rays at a right angle to `X` in the cuts. -/
theorem shared_extra_eq (hK : IsKS x) (hc : ∀ v, 1 ≤ mul 𝔾 v) : TwoHighStars.sharedMates 𝔾 a + extraDeg 𝔾 a = (inactiveRays 𝔾 a).card := by
  refine le_antisymm (by rw [shared_eq]; exact shared_extra_le hK hc) ?_
  unfold TwoHighStars.sharedMates extraDeg
  refine le_trans (Finset.card_le_card fun y hy => ?_) (Finset.card_union_le _ _)
  obtain ⟨o, t, ht, yt⟩ := mem_inactive.1 hy
  obtain ⟨ht, at', -⟩ := mem_cuts.1 ht
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_cases k : Together 𝔾 a y
  · left
    obtain ⟨s, hs, s1, s2⟩ := id k
    exact ⟨Finset.mem_univ _, o, k, Finset.one_lt_card.2 ⟨s, Finset.mem_filter.2 ⟨hs, s2⟩, t, Finset.mem_filter.2 ⟨ht, yt⟩, fun e => at' (e ▸ s1)⟩⟩
  · right; exact ⟨Finset.mem_univ _, o, k⟩

/-- **Section 1 for any number of bases**: `X` in all bases but nine, every ray in a base, `c` cuts: `2 ≤ H + E ≤ c` and `23 + 2 r(X) ≤ N + H`. -/
theorem horizontals_general (H : ExternalNine) (hK : IsKS x) (hc : ∀ v, 1 ≤ mul 𝔾 v) (h9 : (bases 𝔾).card = mul 𝔾 a + 9) :
    2 ≤ TwoHighStars.sharedMates 𝔾 a + extraDeg 𝔾 a ∧ TwoHighStars.sharedMates 𝔾 a + extraDeg 𝔾 a ≤ (cuts 𝔾 a).card ∧
      23 + 2 * mul 𝔾 a ≤ Fintype.card V + TwoHighStars.sharedMates 𝔾 a := by
  have k := (NineCover.multiplicity H hK (v := a) (by rw [NineCover.cut_bases]; exact h9)).1
  rw [shared_extra_eq hK hc, shared_eq]
  exact ⟨two_horizontal hK h9, inactive_le hK, k⟩

/-- **The situation of section 1**: thirteen bases, `a` in four of them, exactly three cuts, and `t ≥ 6` at every direction. -/
structure Four (x : V → E) (a : V) : Prop where
  sys : Thirteen x
  four : mul (orthGraph x) a = 4
  cuts3 : (cuts (orthGraph x) a).card = 3
  six : ∀ p : E, p ≠ 0 → 6 ≤ (QuadrantSwitches.untouched x (QuadrantSwitches.allBases x) p).card

theorem Four.mk' (T : AtLeastThree) (H : EveryPlane) (S : Thirteen x) (h4 : mul 𝔾 a = 4) : Four x a :=
  ⟨S, h4, (exactly_three T H S h4).1, H x S.ks S.order⟩

namespace Four
variable (S : Four x a)
include S

lemma ks : IsKS x := S.sys.ks
lemma nine : (bases 𝔾).card = mul 𝔾 a + 9 := by rw [S.sys.thirteen, S.four]
theorem load_a : load 𝔾 a = 3 := by rw [load_cuts S.ks]; exact S.cuts3

/-- **`2 ≤ H + E ≤ 3`** -/
theorem horizontals (H : ExternalNine) : 2 ≤ TwoHighStars.sharedMates 𝔾 a + extraDeg 𝔾 a ∧ TwoHighStars.sharedMates 𝔾 a + extraDeg 𝔾 a ≤ 3 := by
  have := horizontals_general H S.ks S.sys.one_le S.nine; have := S.cuts3; omega

/-- **`H ≥ 31 - N`** -/
theorem shared (H : ExternalNine) : 31 ≤ Fintype.card V + TwoHighStars.sharedMates 𝔾 a := by
  have := horizontals_general H S.ks S.sys.one_le S.nine; have := S.four; omega

/-- **`N ≥ 28`** -/
theorem order_ge (H : ExternalNine) : 28 ≤ Fintype.card V := by
  have := S.horizontals H; have := S.shared H; omega

/-- **`r(v) + k(v) ≤ 7`** -/
theorem load_one (v : V) : load 𝔾 v + mul 𝔾 v ≤ 7 := by
  have k := S.six (x v) (S.ks.ne_zero v)
  rw [← free_eq (bow S.ks)] at k
  have := untouched_count (bow S.ks) v
  have := S.sys.thirteen; omega

/-- A neighbour of `X` is in at most two of the three cuts, so in at most three bases: this needs no result of 057zg. -/
theorem nbr_le (o : (𝔾).Adj a h) : mul 𝔾 h ≤ 3 := by
  have k : ((cuts 𝔾 a).filter fun t => h ∈ t).card ≤ 2 := by
    by_contra hlt
    have e : (cuts 𝔾 a).filter (fun t => h ∈ t) = cuts 𝔾 a := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [S.cuts3]; omega)
    have : (inactiveRays 𝔾 a).card ≤ 1 := Finset.card_le_one.2 fun u hu v hv => by
      have key : ∀ {w}, w ∈ inactiveRays 𝔾 a → w = h := fun {w} hw => by
        obtain ⟨o', t, ht, k⟩ := mem_inactive.1 hw
        rw [← e] at ht
        obtain ⟨ht, k'⟩ := Finset.mem_filter.1 ht
        exact one_horizontal S.ks ht k k' o' o
      rw [key hu, key hv]
    have := two_horizontal S.ks S.nine
    omega
  have split := Finset.card_filter_add_card_filter_not (s := (bases 𝔾).filter fun t => h ∈ t) fun t => a ∈ t
  have c1 : (((bases 𝔾).filter fun t => h ∈ t).filter fun t => a ∈ t).card ≤ 1 := Finset.card_le_one.2 fun s hs t ht => by
    simp only [Finset.mem_filter] at hs ht
    exact base_eq (noSquare S.ks) hs.1.1 ht.1.1 o.ne hs.2 hs.1.2 ht.2 ht.1.2
  have c2 : (((bases 𝔾).filter fun t => h ∈ t).filter fun t => a ∉ t).card ≤ 2 := by
    refine le_trans (Finset.card_le_card fun t ht => ?_) k
    simp only [Finset.mem_filter] at ht
    exact Finset.mem_filter.2 ⟨mem_cuts.2 ⟨ht.1.1, ht.2, h, ht.1.2, o⟩, ht.1.2⟩
  have : mul 𝔾 h = ((bases 𝔾).filter fun t => h ∈ t).card := rfl
  omega

/-- **"Every other ray occurs at most three times."** -/
theorem le_three (H : SixLow) (n : v ≠ a) : mul 𝔾 v ≤ 3 := by
  by_cases o : (𝔾).Adj a v
  · exact S.nbr_le o
  · have := pair_bound H S.ks S.sys.order ⟨n, o⟩
    have := S.four; have := S.sys.thirteen; omega

end Four
end ThirteenThreefold
