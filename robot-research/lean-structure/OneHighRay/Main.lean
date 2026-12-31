import OneHighRay.Special
import OneHighRay.Statement
import NineRequired.Main
import ThreeExtraEnds.Lists

/-!
# Math-model 041i: main theorems

`one_high_ray : OneHigh`, `three_at_high : ThreeAtHigh`, `three_meet : ThreeMeet`.  No hypotheses.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open TriangleRules Exchange Cutting
open SharedDegree
open scoped InnerProductSpace

namespace OneHighRay
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {h : V}

theorem adj_iff {a b : V} : (orthGraph x).Adj a b ↔ a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0 := Iff.rfl

theorem mem_extraNbrs {w : V} : w ∈ extraNbrs x T h ↔ (∃ A ∈ T, w ∈ A) ∧ w ≠ h ∧ ⟪x h, x w⟫_ℝ = 0 ∧ ∀ A ∈ T, h ∈ A → w ∉ A := by
  rw [extraNbrs, Finset.mem_filter, OneException.mem_rays]

theorem mem_sharedMates {w : V} : w ∈ sharedMates T h ↔ (∃ A ∈ T, w ∈ A) ∧ w ≠ h ∧ (∃ A ∈ T, h ∈ A ∧ w ∈ A) ∧ ∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ w ∈ A ∧ w ∈ B := by
  rw [sharedMates, Finset.mem_filter, OneException.mem_rays]; rfl

theorem two_bases (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) {u v : V} (n : u ≠ v) (h1 : u ∈ A) (h2 : v ∈ A)
    (h3 : u ∈ B) (h4 : v ∈ B) : A = B := by
  by_contra hne
  exact hne (Cutting.base_eq hx (hT B hB) (hT A hA) n h3 h4 h1 h2)

/-- Under `OnlyAt` every ray except `h` lies in at most two bases. -/
theorem at_most_two (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (ho : OnlyAt x T h) {v : V} (hv : v ≠ h) {A B C : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hC : C ∈ T)
    (h1 : v ∈ A) (h2 : v ∈ B) (h3 : v ∈ C) : A = B ∨ A = C ∨ B = C := by
  by_contra! n
  obtain ⟨w, -, -, -, -, -, e, -, -⟩ := ThreeExtraEnds.three_of_triple hx hT hA hB hC h1 h2 h3 n.1 n.2.1 n.2.2
  exact hv (ho v w e)

/-- The extra neighbours and the shared mates of `h` are the rays orthogonal to `h` in the bases that miss `h`. -/
theorem zset_eq (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) : zset (orthGraph x) T h = extraNbrs x T h ∪ sharedMates T h := by
  ext w
  rw [mem_zset, Finset.mem_union, extraNbrs, sharedMates, Finset.mem_filter, Finset.mem_filter, OneException.mem_rays, adj_iff]
  constructor
  · rintro ⟨⟨A, hA, hw⟩, n, e⟩
    obtain ⟨a1, a2⟩ := mem_low.1 hA
    by_cases g : ∃ B ∈ T, h ∈ B ∧ w ∈ B
    · obtain ⟨B, hB, b1, b2⟩ := g
      exact Or.inr ⟨⟨A, a1, hw⟩, n.symm, ⟨B, hB, b1, b2⟩, A, a1, B, hB, fun e => a2 (e ▸ b1), hw, b2⟩
    · push Not at g
      exact Or.inl ⟨⟨A, a1, hw⟩, n.symm, e, g⟩
  · rintro (⟨⟨A, hA, hw⟩, n, e, g⟩ | ⟨-, n, ⟨B, hB, b1, b2⟩, A, hA, A', hA', nA, h1, h2⟩)
    · exact ⟨⟨A, mem_low.2 ⟨hA, fun hh => g A hA hh hw⟩, hw⟩, n.symm, e⟩
    · refine ⟨?_, (hT B hB).1 b1 b2 n.symm⟩
      by_cases g : h ∈ A
      · exact ⟨A', mem_low.2 ⟨hA', fun g' => nA (two_bases hx hT hA hA' n h1 g h2 g')⟩, h2⟩
      · exact ⟨A, mem_low.2 ⟨hA, g⟩, h1⟩

theorem card_zset (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) : (zset (orthGraph x) T h).card = (extraNbrs x T h).card + (sharedMates T h).card := by
  rw [zset_eq hx hT, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.2 fun w h1 h2 => ?_
  obtain ⟨-, -, -, g⟩ := Finset.mem_filter.1 h1
  obtain ⟨-, -, ⟨A, hA, a1, a2⟩, -⟩ := Finset.mem_filter.1 h2
  exact g A hA a1 a2

theorem high (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (h31 : (Partial.raysOf T).card ≤ 31) (h3 : 3 ≤ (OneException.marked T h).card) (ho : OnlyAt x T h)
    (h2 : (extraNbrs x T h).card + (sharedMates T h).card ≤ 2) : High (orthGraph x) T h := by
  have hL : ∀ t ∈ low T h, IsBase x t := fun t ht => hT t (mem_low.1 ht).1
  have only : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → ∀ v, v ≠ h → v ∈ A → v ∈ B → ∀ C ∈ T, ∀ w ∈ C, (orthGraph x).Adj v w → w ∈ A ∨ w ∈ B := by
    intro A hA B hB n v hv h1 h2 C hC w hw e
    by_contra! g
    exact hv (ho v w ⟨A, hA, B, hB, n, h1, h2, ⟨C, hC, hw⟩, e.2, g.1, g.2⟩)
  have hset : Setting (orthGraph x) (low T h) := setting hx hL fun ⟨A, hA, B, hB, n, v, h1, h2, C, hC, w, hw, hwv, e, g1, g2⟩ => by
    have : v = h := ho v w ⟨A, (mem_low.1 hA).1, B, (mem_low.1 hB).1, n, h1, h2, ⟨C, (mem_low.1 hC).1, hw⟩, e, g1, g2⟩
    exact (mem_low.1 hA).2 (this ▸ h1)
  exact
    { square := square hx
      three := fun t ht => (hT t ht).2
      clique := fun t ht a ha b hb n => (hT t ht).1 ha hb n
      only := only
      set := hset
      fix := fun F hF v hv h8 => by
        obtain ⟨c, c1, c2, c3⟩ := NineRequired.exists_choice hx (F := F) (v := v) (fun t ht => ⟨hT t (hF ht), hv t ht⟩) h8
        exact ⟨c, fun a ha b hb e => c1 a ha b hb e.1 e.2, c2, c3⟩
      nine := fun D hD h9 hc => SharedPair.five_boundary hx (fun t ht => hL t (hD ht)) (hset.mono hD) h9 hc
      rays := by
        have e : T.biUnion id = Partial.raysOf T := by ext; rw [mem_biU, OneException.mem_rays]
        rw [e]; exact h31
      r3 := by
        have e : star T h = OneException.marked T h := by ext; rw [mem_star, OneException.mem_marked]
        rw [e]; exact h3
      Z2 := (card_zset hx hT).trans_le h2 }

/-- **Math-model 041i.** -/
theorem one_high_ray : OneHigh := fun x T h hx hT h31 h3 ho h2 => by
  obtain ⟨c, c1, c2⟩ := (high hx hT h31 h3 ho h2).colouring
  have hc : NoRightAngle x c := fun a ha b hb n e => c1 a ha b hb ⟨n, e⟩
  exact ⟨c, hc, fun t ht => (exactly_one hc (hT t ht)).1 (c2 t ht)⟩

/-- **The form for uncolourable lists.** -/
theorem three_at_high : ThreeAtHigh := fun x T h hx hT h31 hu h3 ho => by
  by_contra hlt
  obtain ⟨c, c1, c2⟩ := one_high_ray x T h hx hT h31 h3 ho (by omega)
  obtain ⟨t, ht, h'⟩ := hu c c1
  obtain ⟨a, ⟨a1, a2⟩, -⟩ := c2 t ht
  exact h' a a1 a2

/-- **Three bases that miss `h` have a ray orthogonal to `h`.** -/
theorem three_meet : ThreeMeet := fun {V} x T h hx hT h31 hu h3 ho => by
  have h' := three_at_high x T h hx hT h31 hu h3 ho
  rw [← card_zset hx hT] at h'
  refine h'.trans ?_
  have ex : ∀ w ∈ zset (orthGraph x) T h, ∃ A ∈ low T h, w ∈ A := fun w hw => (mem_zset.1 hw).1
  choose! f f1 f2 using ex
  refine Finset.card_le_card_of_injOn f (fun w hw => ?_) fun w hw w' hw' e => ?_
  · obtain ⟨a, b⟩ := mem_low.1 (f1 w hw)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨a, b, w, f2 w hw, (mem_zset.1 hw).2.2⟩)
  · have hB := mem_low.1 (f1 w hw)
    have b2 : w' ∈ f w := by have := f2 w' hw'; rwa [← e] at this
    exact hit_le (square hx) (hT _ hB.1).2 (fun a ha b hb n => (hT _ hB.1).1 ha hb n) hB.2 (f2 w hw) b2 (mem_zset.1 hw).2 (mem_zset.1 hw').2

end OneHighRay
