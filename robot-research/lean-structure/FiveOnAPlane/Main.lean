import FiveOnAPlane.FieldFive
import FiveOnAPlane.Seven
import FiveOnAPlane.FieldSeven
import FiveOnAPlane.ExampleSix

/-! # Five, six, seven and more marked rays in one plane (math-model 053b, 053c, 053d)

`five_marked`, `six_up`, `five_exactly` are in `Five.lean`, `seven_marked`, `eight_up` in `Seven.lean`.  `Searches` (the three
computer searches at 15, 16 and 17 active rays) is the only hypothesis anywhere. -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive ThreeOnAPlane CosineField

namespace FiveOnAPlane

/-! ### Six (053d) -/

/-- **Six marked rays: exactly 23 rays.** -/
theorem six_exactly (h : Searches) (N : ℕ) : MarkedNeeds 6 N ↔ N ≤ 23 := by
  constructor
  · intro hN
    simpa using hN (Fin 23) (raysSix 0) (ex6 0 23) _ (raysSix_rays 0) (normal6_ne 0) (raysSix_plane 0).ge (raysSix_irredundant 0)
      marks6_card
  · intro hN Y _ y n S hy hn hS hi h2
    have := (six_up h hy hn hS hi h2.ge).1
    omega

/-- **At least eight types at the minimum**, all with every pair full. -/
theorem six_types : (∀ k : Fin 8, IsRays (raysSix k) ∧ plane (raysSix k) (ex6 k 23) = marks6 ∧ Irredundant (raysSix k) marks6 ∧
    PairsFull (raysSix k) marks6) ∧ ∀ k k' : Fin 8, SameType (raysSix k) marks6 (raysSix k') marks6 → k = k' :=
  ⟨fun k => ⟨raysSix_rays k, raysSix_plane k, raysSix_irredundant k, raysSix_pairsFull k⟩, raysSix_types⟩

/-! ### Seven and more (053c) -/

/-- **Seven marked rays: exactly 24 rays.** -/
theorem seven_exactly (h : Searches) (N : ℕ) : MarkedNeeds 7 N ↔ N ≤ 24 := by
  constructor
  · intro hN
    simpa using hN (Fin 24) (raysSeven true) (ex7 true 24) _ (raysSeven_rays true) (ex7_ne true (by norm_num))
      (raysSeven_plane true).ge (raysSeven_irredundant true) marks7_card
  · intro hN Y _ y n S hy hn hS hi h2
    exact hN.trans (seven_marked h hy hn hS hi h2).1

/-- **Eight or more marked rays: at least `k + 18` rays.** -/
theorem eight_needs (h : Searches) {k : ℕ} (hk : 8 ≤ k) : MarkedNeeds k (k + 18) := by
  intro Y _ y n S hy hn hS hi h2
  have := eight_up h hy hn hS hi (by omega)
  omega

/-- **Every system with seven marked rays and 24 rays has a field of degree ten.** -/
theorem seven_field {Y : Type} [Fintype Y] {y : Y → E} {n : E} (h : Searches) (hy : IsRays y) (hn : n ≠ 0) {S : Set Y}
    (hS : S ⊆ plane y n) (hi : Irredundant y S) (h7 : S.ncard = 7) (hN : Fintype.card Y = 24) :
    Module.finrank ℚ (cosField y) = 10 := by
  obtain ⟨-, e, l, hc, -⟩ := (seven_marked h hy hn hS hi h7).2 hN
  exact field7_degree hc

/-- The active bases of 053c, section 1. -/
def bases7 : List (ℕ × ℕ × ℕ) := [(0, 2, 4), (1, 6, 8), (3, 10, 14), (5, 14, 15), (7, 15, 16)]
/-- The single right angles of 053c, section 1. -/
def pairs7 : List (ℕ × ℕ) := [(1, 12), (8, 11), (9, 16), (10, 13)]

/-- **The graph is the one of the text**: the right angles are those of the seven bases `2i, 2i+1, 17+i`, the five active bases
and the four single pairs. -/
theorem raysSeven_pairs (e : Bool) (i j : Fin 24) (hij : i < j) : Orth (raysSeven e) i j ↔
    (∃ m < 7, (i : ℕ) = 2 * m ∧ (j : ℕ) = 2 * m + 1 ∨ (i : ℕ) = 2 * m ∧ (j : ℕ) = 17 + m ∨ (i : ℕ) = 2 * m + 1 ∧ (j : ℕ) = 17 + m) ∨
    (∃ b ∈ bases7, ((i : ℕ), (j : ℕ)) = (b.1, b.2.1) ∨ ((i : ℕ), (j : ℕ)) = (b.1, b.2.2) ∨ ((i : ℕ), (j : ℕ)) = (b.2.1, b.2.2)) ∨
    ((i : ℕ), (j : ℕ)) ∈ pairs7 := by
  rw [show Orth (raysSeven e) i j ↔ bit rows7 i j = true from isTable24 e i i.2 j j.2]
  revert i j; decide +kernel

/-- **The type and the graph do not fix the angles of the marked rays**: both placements have the same strings and the same right
angles, but the marked rays 17 and 23 make different angles. -/
theorem same_type_other_angle : strings (raysSeven true) marks7 = strings (raysSeven false) marks7 ∧
    (∀ i j, Orth (raysSeven true) i j ↔ Orth (raysSeven false) i j) ∧
    cosSq (raysSeven true 17) (raysSeven true 23) ≠ cosSq (raysSeven false 17) (raysSeven false 23) := by
  refine ⟨?_, fun i j => (isTable24 true i i.2 j j.2).trans (isTable24 false i i.2 j j.2).symm, fun h => cos7_ne ?_⟩
  · rw [← mark7_eq]
    exact (strings_eq (raysSeven_rays true) (isTable24 true) list7 mark7).trans
      (strings_eq (raysSeven_rays false) (isTable24 false) list7 mark7).symm
  · have sX : Real.sqrt X7 ^ 2 = X7 := Real.sq_sqrt X7_pos.le
    have Yp : 0 < Y7 := by linarith [Y7_bounds.1]
    have sY : Real.sqrt Y7 ^ 2 = Y7 := Real.sq_sqrt Yp.le
    have Xp := X7_pos
    have c1 : ∀ e, cosSq (raysSeven e 17) (raysSeven e 23) = 1 / (1 + X7 * (1 + Y7) * w7 e ^ 2) := fun e => by
      change cosSq (ex7 e 17) (ex7 e 23) = _
      rw [cosSq_eq]; simp only [ex7, vec7, inner_tv, sX, sY]
      have : 0 < 1 + X7 * (1 + Y7) * w7 e ^ 2 := by positivity
      rw [div_eq_div_iff (by ring_nf; positivity) this.ne']; ring
    have c2 : ∀ e, cosSq (ex7 e 0) (ex7 e 12) = 1 / (1 + X7 * Y7 * w7 e ^ 2) := fun e => by
      rw [cosSq_eq]; simp only [ex7, vec7, inner_tv, sX, sY]
      have : 0 < 1 + X7 * Y7 * w7 e ^ 2 := by positivity
      rw [div_eq_div_iff (by ring_nf; positivity) this.ne']; ring
    rw [c1, c1, div_eq_div_iff (by positivity) (by positivity)] at h
    have hw : w7 true ^ 2 = w7 false ^ 2 := by
      apply mul_left_cancel₀ (show X7 * (1 + Y7) ≠ 0 by positivity); linarith
    rw [c2, c2, hw]

end FiveOnAPlane
