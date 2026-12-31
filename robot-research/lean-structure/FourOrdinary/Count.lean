import FourOrdinary.Statement
import FourPairContexts.Main

/-!
# Section 1: the numbers

* `mates_six`: a ray in three bases has six mates.  `active_count`: `(ordinary rays among the nine bases) + n + H = 34`.
* `Case.setting`: both cases satisfy `ActiveProblem.Setting`.  `Case.two_le`: `2 ≤ k(X)`.  `Case.load_eq`: `k(X) = H + (extra neighbours)`.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports ActiveProblem
open TwoHighStars (AtMostOne sharedMates)

namespace FourOrdinary

variable {V : Type} [Fintype V] {x : V → E} {o : V}

local notation "𝔾" => orthGraph x

/-- **A ray has twice as many mates as bases**; a ray in three bases has six. -/
theorem mates_twice (h : IsKS x) (o : V) : (Finset.univ.filter fun u => Mate 𝔾 o u).card = 2 * mul 𝔾 o := by
  have e : (Finset.univ.filter fun u => Mate 𝔾 o u) = ((bases 𝔾).filter fun t => o ∈ t).biUnion fun t => t.erase o := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨a, t, t1, t2, t3⟩; exact ⟨t, ⟨t1, t2⟩, a.ne', t3⟩
    · rintro ⟨t, ⟨t1, t2⟩, n, t3⟩; exact ⟨(mem_bases.1 t1).1 _ t2 _ t3 n.symm, t, t1, t2, t3⟩
  rw [e, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun t ht => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    · rfl
    · obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      rw [Finset.card_erase_of_mem t2, (mem_bases.1 t1).2]
  · intro s hs t ht n
    refine Finset.disjoint_left.2 fun u h1 h2 => n ?_
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    obtain ⟨m, h1⟩ := Finset.mem_erase.1 h1
    exact base_eq (noSquare h) s1 t1 m h1 s2 (Finset.mem_of_mem_erase h2) t2

/-- **"34 − n − H active ordinary rays"**, for every `n` and `H`: twelve bases, `X` in three, the others in one or two, extra neighbours of `X` in one. -/
theorem active_count (h12 : (bases 𝔾).card = 12) (h3 : mul 𝔾 o = 3) (lo : ∀ v, v ≠ o → mul 𝔾 v = 1 ∨ mul 𝔾 v = 2)
    (ex : ∀ v, Extra 𝔾 o v → mul 𝔾 v = 1) : (ordinary x o).card + Fintype.card V + ordinaryMates x o = 34 := by
  have a := ordinary_count h3 lo
  have e : (Finset.univ.filter fun v => mul 𝔾 v = 2) = ordinary x o ∪ Finset.univ.filter fun u => Mate 𝔾 o u ∧ mul 𝔾 u = 2 := by
    ext v
    rw [Finset.mem_union, mem_ordinary]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases n : v = o
    · subst n; rw [mulAway_pole, h3]; simp
    by_cases q : (𝔾).Adj o v
    · have l := @mulAway_le V _ 𝔾 o v
      constructor
      · intro h2
        by_cases t : Together 𝔾 o v
        · exact Or.inr ⟨⟨q, t⟩, h2⟩
        · have := ex v ⟨q, t⟩; omega
      · rintro (h2 | h2)
        · rcases lo v n with h | h <;> omega
        · exact h2.2
    · rw [mulAway_active n q]
      exact ⟨Or.inl, fun h => h.elim id fun h => h.2⟩
  have d : Disjoint (ordinary x o) (Finset.univ.filter fun u => Mate 𝔾 o u ∧ mul 𝔾 u = 2) := by
    refine Finset.disjoint_left.2 fun v h1 h2 => ?_
    rw [mem_ordinary] at h1
    obtain ⟨-, m, -⟩ := Finset.mem_filter.1 h2
    have l := mulAway_mate m.2
    rcases lo v m.1.ne' with h | h <;> omega
  rw [e, Finset.card_union_of_disjoint d] at a
  unfold ordinaryMates
  omega

namespace Case
variable (C : Case x o)
include C

/-- `H = 0`, all neighbours private; or `H = 1`, exactly one ordinary neighbour, a mate. -/
theorem split : (Fintype.card V = 30 ∧ ∀ y, (𝔾).Adj o y → mul 𝔾 y = 1) ∨
    (Fintype.card V = 29 ∧ ∃ y, Mate 𝔾 o y ∧ mul 𝔾 y = 2 ∧ ∀ u, (𝔾).Adj o u → u ≠ y → mul 𝔾 u = 1) := by
  have a := C.order
  have b := C.sum
  have key : ∀ u, (𝔾).Adj o u → mul 𝔾 u = 1 ∨ u ∈ Finset.univ.filter fun u => Mate 𝔾 o u ∧ mul 𝔾 u = 2 := fun u ou => by
    refine (C.low u ou.ne').imp_right fun u2 => ?_
    by_cases t : Together 𝔾 o u
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨ou, t⟩, u2⟩
    · have := C.extra u ⟨ou, t⟩; omega
  rcases (by omega : ordinaryMates x o = 0 ∨ ordinaryMates x o = 1) with h | h
  · refine Or.inl ⟨by omega, fun y oy => (key y oy).resolve_right ?_⟩
    rw [Finset.card_eq_zero.1 h]; simp
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h
    obtain ⟨-, m, y2⟩ := Finset.mem_filter.1 (by rw [hy]; simp : y ∈ Finset.univ.filter fun u => Mate 𝔾 o u ∧ mul 𝔾 u = 2)
    refine Or.inr ⟨by omega, y, m, y2, fun u ou n => (key u ou).resolve_right ?_⟩
    rw [hy]; simpa using n

theorem setting : Setting x o := by
  rcases C.split with ⟨-, p⟩ | ⟨-, y, m, -, p⟩
  · exact .of_private C.twelve.ks C.twelve.twelve C.three C.low p
  · exact .of_one_mate C.twelve.ks C.twelve.twelve C.three C.low m p

/-- **Four active ordinary rays**, at both orders. -/
theorem four : (ordinary x o).card = 4 := by
  have := active_count C.twelve.twelve C.three C.low C.extra
  have := C.sum
  omega

/-- `k(X) = H + (number of extra neighbours)`. -/
theorem load_eq : load 𝔾 o = ordinaryMates x o + extraDeg 𝔾 o := by
  have b := C.sum
  rcases C.split with ⟨a, p⟩ | ⟨a, y, m, y2, p⟩
  · rw [load_private p]; omega
  · rw [FourPairContexts.load_eq_extra C.twelve.ks m y2 p]; omega

/-- **`2 ≤ b`** (056v, section 1: `m + z ≥ 2` at a ray in three bases). -/
theorem two_le : 2 ≤ load 𝔾 o := by
  have S : ThreeStars.System x := ⟨C.twelve, fun v w hv hw a => by
    have key : ∀ v, mul 𝔾 v = 3 → v = o := fun v hv => by
      by_contra n
      have := C.low v n; omega
    exact a.ne ((key v hv).trans (key w hw).symm)⟩
  have h := S.two_le (c := o) C.three
  have e : EndPrices.mm 𝔾 o = extraDeg 𝔾 o := by
    unfold EndPrices.mm EndPrices.partners extraDeg
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact EndPrices.partner_iff
  rw [e] at h
  rw [C.load_eq, Nat.add_comm]
  refine h.trans (Nat.add_le_add_left (Finset.card_le_card fun w hw => ?_) _)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
  obtain ⟨h3, s, hs, vs, ws⟩ := TurnsHarmonic.mate_base h1
  have h2 : mul 𝔾 w ≠ 1 := h2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨(mem_bases.1 hs).1 o vs w ws h3.symm, s, hs, vs, ws⟩, (C.low w h3).resolve_left h2⟩

/-- **`b ≤ 3` for `H = 0`** (056y, section 5), no hypothesis. -/
theorem le_three_private (h30 : Fintype.card V = 30) : load 𝔾 o ≤ 3 := by
  rcases C.split with ⟨-, p⟩ | ⟨a, -⟩
  · have := load_two_or_three C.twelve C.three C.low p; omega
  · omega

end Case
end FourOrdinary
