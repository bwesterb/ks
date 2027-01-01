import Mathlib

/-! # Counting at the holes that cannot move (107f, section 1): pure combinatorics

`K` is the graph of right angles, `lab` the labels of a frame, `er v w`: the neighbour `w` erases `v`. -/

open Finset
open scoped Classical

namespace MovingHole

variable {V : Type} [Fintype V] {K : SimpleGraph V}

/-- The labels of a frame and the erasures: of two neighbours with the same label at least one erases the other. -/
structure Frame (K : SimpleGraph V) (lab : V → Fin 3) (er : V → V → Prop) : Prop where
  one : ∀ v w, K.Adj v w → lab v = lab w → er v w ∨ er w v

/-- The number of conflicts that erase `v`. -/
noncomputable def Ce (er : V → V → Prop) (v : V) : ℕ := #{w | er v w}

/-- `c` is a proper labelling off the set `Ho` of holes. -/
def Proper (K : SimpleGraph V) (Ho : Finset V) (c : V → Fin 3) : Prop := ∀ v w, v ∉ Ho → w ∉ Ho → K.Adj v w → c v ≠ c w

/-- **A legal move** at the hole `x`: `y` is the only labelled neighbour of `x` with its label. -/
structure Move (K : SimpleGraph V) (Ho : Finset V) (c : V → Fin 3) (x y : V) : Prop where
  hole : x ∈ Ho
  labelled : y ∉ Ho
  adj : K.Adj x y
  only : ∀ z, z ∉ Ho → K.Adj x z → c z = c y → z = y

/-- After the move `y` is the hole, and the labelling is proper. -/
theorem Move.after {Ho : Finset V} {c : V → Fin 3} (h : Proper K Ho c) {x y : V} (m : Move K Ho c x y) :
    Proper K (insert y (Ho.erase x)) (Function.update c x (c y)) ∧ #(insert y (Ho.erase x)) = #Ho := by
  have xy := m.adj.ne
  constructor
  · intro v w hv hw a
    rw [mem_insert, mem_erase, not_or, not_and] at hv hw
    by_cases vx : v = x
    · subst vx
      have wv := a.ne.symm
      rw [Function.update_self, Function.update_of_ne wv]
      exact fun e => hw.1 (m.only w (hw.2 wv) a e.symm)
    · by_cases wx : w = x
      · subst wx
        rw [Function.update_self, Function.update_of_ne vx]
        exact fun e => hv.1 (m.only v (hv.2 vx) a.symm e)
      · rw [Function.update_of_ne vx, Function.update_of_ne wx]; exact h v w (hv.2 vx) (hw.2 wx) a
  · rw [card_insert_of_notMem (fun k => m.labelled (mem_of_mem_erase k)), card_erase_of_mem m.hole]
    have := card_pos.2 ⟨x, m.hole⟩; omega

/-- **A repaired labelling**: only erased rays are holes, the rays never erased keep their label, and the label of a ray that is put back occurs among its neighbours at most once
before the repair. -/
structure Repaired (K : SimpleGraph V) (lab : V → Fin 3) (er : V → V → Prop) (Ho : Finset V) (c : V → Fin 3) : Prop where
  proper : Proper K Ho c
  erased : ∀ v ∈ Ho, 0 < Ce er v
  keep : ∀ v, Ce er v = 0 → c v = lab v
  back : ∀ v, v ∉ Ho → 0 < Ce er v → #{w | K.Adj v w ∧ lab w = c v} ≤ 1

/-- Erasing alone is a repaired labelling. -/
theorem Frame.plain {lab : V → Fin 3} {er : V → V → Prop} (f : Frame K lab er) : Repaired K lab er {v | 0 < Ce er v} lab where
  proper v w hv hw a e := by
    have z : ∀ {v w}, er v w → v ∈ ({v | 0 < Ce er v} : Finset V) := fun {v w} h => mem_filter.2 ⟨mem_univ _, card_pos.2 ⟨w, mem_filter.2 ⟨mem_univ _, h⟩⟩⟩
    exact (f.one v w a e).elim (fun h => hv (z h)) fun h => hw (z h)
  erased v hv := (mem_filter.1 hv).2
  keep _ _ := rfl
  back v hv h := absurd (mem_filter.2 ⟨mem_univ v, h⟩ : v ∈ ({v | 0 < Ce er v} : Finset V)) hv

theorem sum_split {M : Type*} [AddCommMonoid M] (D : Finset V) (a b : V → M) : ∑ v ∈ univ.filter (fun v => v ∉ D), b v + ∑ v ∈ D, a v = ∑ v, if v ∈ D then a v else b v := by
  rw [sum_ite (s := univ) (p := fun v => v ∈ D), add_comm]; congr 1; exact sum_congr (by ext; simp) fun _ _ => rfl

/-- Every hole counts once more in the two other sums. -/
theorem holes_le {lab : V → Fin 3} {er : V → V → Prop} {Ho : Finset V} {c : V → Fin 3} (r : Repaired K lab er Ho c) (D : Finset V) :
    #Ho ≤ ∑ v ∈ univ.filter (fun v => v ∉ D), (if 0 < Ce er v then 1 else 0) + ∑ v ∈ D, Ce er v := by
  have split : ∑ v ∈ univ.filter (fun v => v ∉ D), (if 0 < Ce er v then 1 else 0) + ∑ v ∈ D, Ce er v = ∑ v, if v ∈ D then Ce er v else if 0 < Ce er v then 1 else 0 := by
    exact sum_split D _ _
  rw [split]
  calc #Ho = ∑ v ∈ Ho, 1 := by simp
    _ ≤ ∑ v ∈ Ho, if v ∈ D then Ce er v else if 0 < Ce er v then 1 else 0 := sum_le_sum fun v hv => by have := r.erased v hv; split_ifs <;> omega
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-- **The claim (1)** of 107f: if no labelling has fewer than two holes and the repaired labelling has no move, then the holes, the erased rays outside `D` and the erasing conflicts in
`D` number at least six.  `D` contains at least the holes with six or more neighbours. -/
theorem claim {lab : V → Fin 3} {er : V → V → Prop} (f : Frame K lab er) {Ho : Finset V} {c : V → Fin 3} (r : Repaired K lab er Ho c)
    (two : ∀ (A : Finset V) (d : V → Fin 3), Proper K A d → 2 ≤ #A) {D : Finset V} (hD : ∀ v ∈ Ho, 6 ≤ K.degree v → v ∈ D)
    (no : ¬∃ x y, Move K Ho c x y) :
    6 ≤ #Ho + ∑ v ∈ univ.filter (fun v => v ∉ D), (if 0 < Ce er v then 1 else 0) + ∑ v ∈ D, Ce er v := by
  set g : V → ℕ := fun v => if v ∈ D then Ce er v else if 0 < Ce er v then 1 else 0 with hg
  have split : ∑ v ∈ univ.filter (fun v => v ∉ D), (if 0 < Ce er v then 1 else 0) + ∑ v ∈ D, Ce er v = ∑ v, g v := by
    exact sum_split D _ _
  rw [add_assoc, split]
  have g1 : ∀ v, 0 < Ce er v → 1 ≤ g v := fun v h => by simp only [hg]; split_ifs <;> omega
  have big : #Ho ≤ ∑ v, g v := by
    calc #Ho = ∑ v ∈ Ho, 1 := by simp
      _ ≤ ∑ v ∈ Ho, g v := sum_le_sum fun v hv => g1 v (r.erased v hv)
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have h2 := two Ho c r.proper
  rcases Nat.lt_or_ge 2 (#Ho) with h3 | h3
  · omega
  have e2 : #Ho = 2 := by omega
  -- every label appears twice at every hole
  let N : V → Fin 3 → Finset V := fun x i => {y | y ∉ Ho ∧ K.Adj x y ∧ c y = i}
  have mN : ∀ x i y, y ∈ N x i ↔ y ∉ Ho ∧ K.Adj x y ∧ c y = i := fun x i y => by simp [N]
  have twice : ∀ x ∈ Ho, ∀ i, 2 ≤ #(N x i) := by
    intro x hx i
    rcases Nat.lt_or_ge 0 (#(N x i)) with k | k
    · by_contra n
      obtain ⟨y, hy⟩ := card_eq_one.1 (show #(N x i) = 1 by omega)
      have yN : y ∈ N x i := by rw [hy]; exact mem_singleton_self y
      obtain ⟨a1, a2, a3⟩ := (mN x i y).1 yN
      refine no ⟨x, y, hx, a1, a2, fun z z1 z2 z3 => ?_⟩
      have : z ∈ N x i := (mN x i z).2 ⟨z1, z2, z3.trans a3⟩
      rw [hy, mem_singleton] at this; exact this
    · exfalso
      have em : N x i = ∅ := card_eq_zero.1 (by omega)
      have nn : ∀ y, y ∉ Ho → K.Adj x y → c y ≠ i := fun y h1 h2 h3 => notMem_empty y (em ▸ (mN x i y).2 ⟨h1, h2, h3⟩)
      have := two (Ho.erase x) (Function.update c x i) (by
        intro v w hv hw a
        rw [mem_erase, not_and] at hv hw
        by_cases vx : v = x
        · subst vx; have wv := a.ne.symm
          rw [Function.update_self, Function.update_of_ne wv]; exact (nn w (hw wv) a).symm
        · by_cases wx : w = x
          · subst wx; rw [Function.update_self, Function.update_of_ne vx]; exact nn v (hv vx) a.symm
          · rw [Function.update_of_ne vx, Function.update_of_ne wx]; exact r.proper v w (hv vx) (hw wx) a)
      rw [card_erase_of_mem hx] at this; omega
  have inD : ∀ x ∈ Ho, x ∈ D := by
    intro x hx
    refine hD x hx ?_
    have d : (univ : Finset (Fin 3)).card • 2 ≤ #((univ : Finset (Fin 3)).biUnion fun i => N x i) := by
      rw [card_biUnion fun i _ j _ n => disjoint_left.2 fun y h h' => n (((mN x i y).1 h).2.2.symm.trans ((mN x j y).1 h').2.2)]
      exact card_nsmul_le_sum _ _ _ fun i _ => twice x hx i
    have s : ((univ : Finset (Fin 3)).biUnion fun i => N x i) ⊆ K.neighborFinset x := fun y hy => by
      obtain ⟨i, -, h⟩ := mem_biUnion.1 hy
      rw [SimpleGraph.mem_neighborFinset]; exact ((mN x i y).1 h).2.1
    have := d.trans (card_le_card s)
    rw [SimpleGraph.card_neighborFinset_eq_degree, card_univ, Fintype.card_fin] at this; exact this
  -- the demands
  let P : V → Finset V := fun x => {y ∈ N x (lab x) | 0 < Ce er y}
  have dem : ∀ x ∈ Ho, 2 ≤ Ce er x + #(P x) := by
    intro x hx
    have a := twice x hx (lab x)
    have s := card_filter_add_card_filter_not (s := N x (lab x)) (fun y => 0 < Ce er y)
    have le : #{y ∈ N x (lab x) | ¬0 < Ce er y} ≤ Ce er x := by
      refine card_le_card fun y hy => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      obtain ⟨-, b2, b3⟩ := (mN x _ y).1 h1
      have z : Ce er y = 0 := by omega
      rw [r.keep y z] at b3
      refine mem_filter.2 ⟨mem_univ _, (f.one x y b2 b3.symm).resolve_right fun k => ?_⟩
      have : 0 < Ce er y := card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, k⟩⟩
      omega
    change _ ≤ _ + #{y ∈ N x (lab x) | 0 < Ce er y}; omega
  obtain ⟨x, y, xy, hH⟩ := card_eq_two.1 e2
  have hx : x ∈ Ho := by rw [hH]; simp
  have hy : y ∈ Ho := by rw [hH]; simp
  have pd : Disjoint (P x) (P y) := disjoint_left.2 fun z h h' => by
    obtain ⟨k1, k2⟩ := mem_filter.1 h
    obtain ⟨a1, a2, a3⟩ := (mN x _ z).1 k1
    obtain ⟨-, b2, b3⟩ := (mN y _ z).1 (mem_filter.1 h').1
    exact xy (card_le_one.1 (r.back z a1 k2) x (mem_filter.2 ⟨mem_univ _, a2.symm, a3.symm⟩) y (mem_filter.2 ⟨mem_univ _, b2.symm, b3.symm⟩))
  have out : Disjoint Ho (P x ∪ P y) := disjoint_right.2 fun z hz => by
    rcases mem_union.1 hz with h | h
    · exact ((mN _ _ z).1 (mem_filter.1 h).1).1
    · exact ((mN _ _ z).1 (mem_filter.1 h).1).1
  have tot : Ce er x + Ce er y + (#(P x) + #(P y)) ≤ ∑ v, g v := by
    calc _ = ∑ v ∈ Ho, g v + ∑ v ∈ P x ∪ P y, 1 := by
          rw [hH, sum_pair xy, sum_const, card_union_of_disjoint pd]
          simp only [hg, if_pos (inD x hx), if_pos (inD y hy), smul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ Ho, g v + ∑ v ∈ P x ∪ P y, g v := by
          refine Nat.add_le_add_left (sum_le_sum fun v hv => g1 v ?_) _
          rcases mem_union.1 hv with h | h <;> exact (mem_filter.1 h).2
      _ = ∑ v ∈ Ho ∪ (P x ∪ P y), g v := (sum_union out).symm
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have := dem x hx; have := dem y hy
  omega

end MovingHole
