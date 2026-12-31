import TwoFailures.Statement
import OrdinaryMatching.Frame
import OrdinaryInteriors.Main

/-!
# 085e, section 2: what follows from the rules, for any graph

READ THIS.  `Rules.home`: every base with a normal of the plane `i` is a side at `i`; `Rules.apart`: no two normals are joined; `Rules.eleven`: `∑ sᵢ` sides and `11 - ∑ sᵢ` interior triples; `Rules.sevens`: seven
ordinary rays, `f` of them normals, so `7 - f` pairs of interior occurrences are to be identified; `Rules.untouched_card`: `11 - sᵢ`; `Rules.normal_bound`: at most `7 - sᵢ` ordinary interiors on the one or two
sides of a normal; `Rules.sides_apart`: two sides of one plane share no interior; `Rules.three_normals`; `Rules.side_word`, `Rules.triple_word`: the octants.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold hiding sides triples
open CommonMate
open TwoHighStars (sharedMates needB Geo sides triples untouched Groups)
open OrdinaryMatching (mem_adj one_plane)

namespace TwoFailures

open Place

variable {V : Type} [Fintype V] {G : SimpleGraph V} {place : V → Place} {p : Fin 3 → V} {l : Fin 3 → V → ℝ} {s : Fin 3 → ℕ}

/-- When the axes are rays, `Geo` is `Placed`. -/
theorem placed (P : Geo G place l) (h : ∀ i, place (p i) = axis i) : Placed G place p l where
  square := P.square
  axis_iff i v := ⟨fun hv => P.axis_one i v (p i) hv (h i), fun hv => hv ▸ h i⟩
  axis_adj i v := by
    rw [P.axis_adj i (p i) (h i) v]
    exact or_congr ⟨fun ⟨j, a, b⟩ => ⟨j, a, P.axis_one j v (p j) b (h j)⟩, fun ⟨j, a, b⟩ => ⟨j, a, b ▸ h j⟩⟩ Iff.rfl
  plane_adj := P.plane_adj
  normal_adj := P.normal_adj
  inner_adj := P.inner_adj
  sum_zero := P.sum_zero
  edge := P.edge
  order := P.order
  same := P.same
  opposite := P.opposite

theorem sides_eq (h : ∀ i, place (p i) = axis i) (P : Geo G place l) (i : Fin 3) : TwoThreefold.sides G place p i = sides G place i := by
  ext t
  simp only [TwoThreefold.sides, sides, Finset.mem_filter]
  refine and_congr_right fun _ => and_congr ⟨fun k v hv j e => k j (P.axis_one j v (p j) e (h j) ▸ hv), fun k j hj => k _ hj j (h j)⟩ Iff.rfl

section
variable (R : Rules G place p l s)
include R

theorem Rules.placed : Placed G place p l := TwoFailures.placed R.geo R.axes

/-- The base of an axis is the frame. -/
theorem Rules.frame {t : Finset V} (ht : t ∈ bases G) {i : Fin 3} (hi : p i ∈ t) : t = Finset.univ.image p := by
  have h : ((bases G).filter fun t => p i ∈ t).card = 1 := R.loose i
  exact Finset.card_le_one.1 h.le _ (Finset.mem_filter.2 ⟨ht, hi⟩) _ (Finset.mem_filter.2 ⟨R.placed.frame_base, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

/-- **Every base with a normal of the plane `i` is a side at the axis `i`.** -/
theorem Rules.home {t : Finset V} (ht : t ∈ bases G) {v : V} (hv : v ∈ t) {i : Fin 3} {r : Bool} (pv : place v = plane i r) : t ∈ sides G place i := by
  rw [← sides_eq R.axes R.geo]
  refine Finset.mem_filter.2 ⟨ht, fun j hj => ?_, v, hv, r, pv⟩
  rw [R.frame ht hj] at hv
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
  rw [R.axes] at pv; cases pv

theorem Rules.exists_base (v : V) : ∃ t ∈ bases G, v ∈ t := by
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < ((bases G).filter fun t => v ∈ t).card from (R.flat v).1)
  exact ⟨t, (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩

/-- **No two normals are at a right angle**: in one plane they would be in a base with the axis, which is private. -/
theorem Rules.apart {v w : V} {i j : Fin 3} {r r' : Bool} (pv : place v = plane i r) (pw : place w = plane j r') : ¬G.Adj v w := fun a => by
  obtain ⟨rfl, -⟩ := R.geo.plane_adj v w i j r r' a pv pw
  have h := R.frame (triangle (R.placed.of_plane pv) (R.placed.of_plane pw) a) (i := i) (by simp)
  have hv : v ∈ Finset.univ.image p := h ▸ (by simp)
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
  rw [R.axes] at pv; cases pv

theorem Rules.unpaired {v : V} {i : Fin 3} {r : Bool} (pv : place v = plane i r) : Unpaired G place i v := ⟨⟨r, pv⟩, fun _ _ a pw => R.apart pv pw a⟩

/-- **Eleven other bases**: sides and interior triples. -/
theorem Rules.eleven : (triples G place).card + ∑ i, s i = 11 := by
  have h1 := R.placed.rest_card
  have h2 := R.placed.rest_split
  simp only [R.loose, R.twelve, sides_eq R.axes R.geo, R.sides_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2
  have h3 : (TwoThreefold.triples G place).card = (triples G place).card := rfl
  omega

theorem Rules.untouched_card (i : Fin 3) : (untouched G place i).card + s i = 11 := by
  have h1 : (bases G).card = _ := (Finset.card_filter_add_card_filter_not (s := bases G) fun t => ∀ j, p j ∉ t).symm
  have h2 := R.placed.rest_card
  simp only [R.loose, R.twelve, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 : (rest G p).card = (untouched G place i).card + (sides G place i).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t
      rw [Finset.mem_union, ← sides_eq R.axes R.geo]
      simp only [rest, untouched, TwoThreefold.sides, Finset.mem_filter]
      have k : (∀ j, p j ∉ t) ↔ ∀ v ∈ t, ∀ j, place v ≠ axis j :=
        ⟨fun k v hv j e => k j (R.geo.axis_one j v (p j) e (R.axes j) ▸ hv), fun k j hj => k _ hj j (R.axes j)⟩
      rw [k]
      constructor
      · rintro ⟨a, b⟩
        by_cases c : ∃ v ∈ t, ∃ r, place v = plane i r
        · exact Or.inr ⟨a, b, c⟩
        · push Not at c; exact Or.inl ⟨a, fun v hv => ⟨b v hv, c v hv⟩⟩
      · rintro (⟨a, b⟩ | ⟨a, b, -⟩)
        exacts [⟨a, fun v hv => (b v hv).1⟩, ⟨a, b⟩]
    · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
      obtain ⟨-, -, v, hv, r, e⟩ := Finset.mem_filter.1 h2
      exact ((Finset.mem_filter.1 h1).2 v hv).2 r e
  rw [R.sides_card] at h3; omega

/-- **Seven ordinary rays**: `f` normals used twice and `7 - f` interiors used twice. -/
theorem Rules.sevens : (Finset.univ.filter fun v => mul G v = 2).card = 7 ∧
    (Finset.univ.filter fun v => mul G v = 2 ∧ ∃ q, place v = inner q).card + (twice G place).card = 7 := by
  have a := ThreeWings.sum_mul G
  have b : ∑ v, mul G v = Fintype.card V + (Finset.univ.filter fun v => mul G v = 2).card := by
    rw [Finset.card_filter, ← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have := R.flat v
    split_ifs <;> omega
  rw [R.twelve] at a; rw [R.order] at b
  have c : (Finset.univ.filter fun v => mul G v = 2).card = 7 := by omega
  refine ⟨c, ?_⟩
  rw [← c, ← Finset.card_union_of_disjoint]
  · congr 1; ext v
    simp only [twice, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases e : place v with j | ⟨j, r⟩ | q
      · have : v = p j := R.geo.axis_one j v (p j) e (R.axes j)
        rw [this, R.loose] at h; omega
      · exact Or.inr ⟨h, j, r, rfl⟩
      · exact Or.inl ⟨h, q, rfl⟩
  · refine Finset.disjoint_left.2 fun v h1 h2 => ?_
    obtain ⟨-, -, q, e⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, -, i, r, e'⟩ := Finset.mem_filter.1 h2
    rw [e] at e'; cases e'

/-- A normal in two bases has two sides, and a private one has one: the sides through it are the bases through it. -/
theorem Rules.sides_through {v : V} {i : Fin 3} {r : Bool} (pv : place v = plane i r) : ((sides G place i).filter fun t => v ∈ t).card = mul G v := by
  unfold mul SixResidual.times
  congr 1; ext t
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨(Finset.mem_filter.1 h.1).1, h.2⟩, fun h => ⟨R.home h.1 h.2 pv, h.2⟩⟩

/-- **Two sides of the same plane share no interior.** -/
theorem Rules.sides_apart {v : V} {i : Fin 3} {q : Fin 4} (pv : place v = inner q) {t t' : Finset V} (ht : t ∈ sides G place i) (ht' : t' ∈ sides G place i) (h : v ∈ t) (h' : v ∈ t') : t = t' := by
  rw [← sides_eq R.axes R.geo] at ht ht'
  exact R.placed.one_side pv ht ht' h h'

/-- **The word of a side**: its interiors are in the two octants with the sign of its normal. -/
theorem Rules.side_word {t : Finset V} {i : Fin 3} (ht : t ∈ bases G) {n : V} {r : Bool} (hn : n ∈ t) (pn : place n = plane i r) (q : Fin 4) : (∃ v ∈ t, place v = inner q) ↔ SixResidual.pos q i = r := by
  have := R.home ht hn pn
  rw [← sides_eq R.axes R.geo] at this
  exact R.placed.side_words this hn pn q

/-- **The word of an interior triple**: three different octants. -/
theorem Rules.triple_word {t : Finset V} (ht : t ∈ triples G place) : ∃ m : Fin 4, ∀ q, (∃ v ∈ t, place v = inner q) ↔ q ≠ m :=
  R.placed.triple_words (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2

/-- **At least three different normals at each axis**, not all of one sign. -/
theorem Rules.three_normals (i : Fin 3) : 2 ≤ (Finset.univ.filter fun v => place v = plane i true).card ∧ 1 ≤ (Finset.univ.filter fun v => place v = plane i false).card ∧
    3 ≤ (Finset.univ.filter fun v => ∃ r, place v = plane i r).card := by
  obtain ⟨a, b, c, ab, pa, pb, pc⟩ := R.signs i
  have ac : a ≠ c := by rintro rfl; rw [pa] at pc; cases pc
  have bc : b ≠ c := by rintro rfl; rw [pb] at pc; cases pc
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.card_pair ab]; exact Finset.card_le_card (by simp [Finset.insert_subset_iff, pa, pb])
  · exact Finset.card_pos.2 ⟨c, by simp [pc]⟩
  · rw [← Finset.card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩]; exact Finset.card_le_card (by simp [Finset.insert_subset_iff, pa, pb, pc])

/-- **The bound `7 - sᵢ`**: the ordinary interiors on the one or two sides of a normal of the plane `i`. -/
theorem Rules.normal_bound {n : V} {i : Fin 3} {r : Bool} (pn : place n = plane i r) : (onSides G place n).card + s i ≤ 7 := by
  have g := (R.groups i).unpaired n (R.unpaired pn)
  have u := R.untouched_card i
  refine Nat.add_le_of_le_sub (by have := R.row; rcases this with h | h | h | h <;> rw [h] <;> fin_cases i <;> simp) (le_trans ?_ (show ((untouched G place i).filter fun t => ∃ v ∈ t, G.Adj n v).card ≤ 7 - s i by omega))
  -- the other base of such an interior is untouched
  have ch : ∀ v, ∃ t, mul G v = 2 ∧ (∃ q, place v = inner q) ∧ Together G n v → t ∈ untouched G place i ∧ v ∈ t ∧ G.Adj n v := fun v => by
    by_cases h : mul G v = 2 ∧ (∃ q, place v = inner q) ∧ Together G n v
    swap
    · exact ⟨∅, fun k => absurd k h⟩
    obtain ⟨m2, ⟨q, pv⟩, t, ht, nt, vt⟩ := h
    have nv : n ≠ v := by rintro rfl; rw [pn] at pv; cases pv
    obtain ⟨t', ht', tt⟩ : ∃ t' ∈ (bases G).filter (fun t => v ∈ t), t' ≠ t := by
      refine Finset.exists_mem_ne ?_ t
      have : ((bases G).filter fun t => v ∈ t).card = 2 := m2
      omega
    obtain ⟨tb', vt'⟩ := Finset.mem_filter.1 ht'
    refine ⟨t', fun _ => ⟨Finset.mem_filter.2 ⟨tb', fun w hw => ⟨fun j pw => ?_, fun r' pw => ?_⟩⟩, vt', mem_adj ht nt vt nv⟩⟩
    · obtain rfl := R.geo.axis_one j w (p j) pw (R.axes j)
      exact R.placed.no_axis tb' vt' pv j hw
    · exact tt (R.sides_apart pv (R.home tb' hw pw) (R.home ht nt pn) vt' vt)
  choose f hf using ch
  refine Finset.card_le_card_of_injOn f (fun v hv => ?_) fun v hv w hw e => ?_
  · obtain ⟨a, b, c⟩ := hf v (Finset.mem_filter.1 hv).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨a, v, b, c⟩)
  · by_contra vw
    obtain ⟨a, b, c⟩ := hf v (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
    obtain ⟨-, b', c'⟩ := hf w (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
    have e : f v = f w := e
    rw [← e] at b'
    obtain ⟨tb, h⟩ := Finset.mem_filter.1 a
    exact (h n (close R.geo.sq tb b b' vw c c')).2 r pn

end

end TwoFailures
