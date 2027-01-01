import FivePath.Statement
import ThreeWings.Numbers
import OrdinaryInteriors.Main

/-!
# The repair test and the signs of the axes (087, sections 1 and 2)

READ THIS.  For any graph with a frame of three rays: `repair`: without a colouring every octant is omitted, for every plane, by an interior triple or a side in this plane.  `word_side`: the word of a side.
`reframe`: changing the signs of the axes takes a given octant to 0.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate
open SixResidual hiding mult
open SevenApart30
open TwelveInterior hiding pos

namespace FivePath

open Place

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {place : V → Place} {p : Fin 3 → V} {l : Fin 3 → V → ℝ}

/-- A plane ray lies on the closed octant `q`: its sign is not that of its interior neighbours. -/
def Closed (place : V → Place) (q : Fin 4) (v : V) : Prop := place v = inner q ∨ ∃ j s, place v = plane j s ∧ s ≠ pos q j

/-- The rays in a closed octant, on no axis, are pairwise at no right angle. -/
theorem closed_free (P : Placed G place p l) {q : Fin 4} {v w : V} (hv : Closed place q v) (hw : Closed place q w) : ¬G.Adj v w := fun a => by
  rcases hv with hv | ⟨j, s, hv, n⟩ <;> rcases hw with hw | ⟨k, r, hw, m⟩
  · exact P.inner_adj v w q q a hv hw rfl
  · exact m (P.normal_adj w v k r q a.symm hw hv).symm
  · exact n (P.normal_adj v w j s q a hv hw).symm
  · obtain ⟨rfl, h⟩ := P.plane_adj v w j k s r a hv hw
    cases s <;> cases r <;> cases h' : pos q j <;> simp_all

/-- The two rays of a side other than its normal: they are interior, in the two octants of the sign of the normal. -/
theorem side_inner (P : Placed G place p l) {t : Finset V} (ht : t ∈ bases G) (off : ∀ j, p j ∉ t) {h v : V} {i : Fin 3} {s : Bool} (hh : h ∈ t) (ph : place h = plane i s) (hv : v ∈ t) (vh : v ≠ h) :
    ∃ q, place v = inner q ∧ pos q i = s := by
  have adj := (mem_bases.1 ht).1
  have a := adj h hh v hv vh.symm
  rcases pv : place v with j | ⟨j, r⟩ | q
  · exact absurd ((P.axis_iff j v).1 pv ▸ hv) (off j)
  · -- then the axis would be in the base
    obtain ⟨rfl, -⟩ := P.plane_adj h v i j s r a ph pv
    have h1 := (P.axis_adj i h).2 (Or.inr ⟨s, ph⟩); have h2 := (P.axis_adj i v).2 (Or.inr ⟨r, pv⟩)
    obtain ⟨w, hw, wh, wv⟩ := TwoThreefold.third ht h v
    have b1 := adj h hh w hw wh.symm; have b2 := adj v hv w hw wv.symm
    by_cases e : p i = w
    · exact absurd (e ▸ hw) (off i)
    · exact absurd b1.symm (fun b => P.square (p i) h w v e vh.symm h1 b1 b2.symm h2.symm)
  · exact ⟨q, rfl, P.normal_adj h v i s q a ph pv⟩

theorem two_octants : ∀ (i : Fin 3) (q a b : Fin 4), a ≠ b → pos a i = pos q i → pos b i = pos q i → a = q ∨ b = q := by decide

/-- **The repair test** (section 2): if there is no colouring, then for every octant `q` and plane `i` some base without an axis is an interior triple or a side in the plane `i` and has no ray in the octant `q`. -/
theorem repair (P : Placed G place p l) (hU : GraphUncolourable G (bases G)) (q : Fin 4) (i : Fin 3) :
    ∃ t ∈ bases G, (∀ j, p j ∉ t) ∧ (∀ v ∈ t, ∀ j s, place v = plane j s → j = i) ∧ ∀ v ∈ t, place v ≠ inner q := by
  -- the closed octant without the neighbours of the axis `i`, with this axis
  obtain ⟨t, ht, m⟩ := hU {v | v = p i ∨ Closed place q v ∧ ¬G.Adj (p i) v} (by
    rintro v (rfl | ⟨hv, nv⟩) w (rfl | ⟨hw, nw⟩) a
    · exact a.ne rfl
    · exact nw a
    · exact nv a.symm
    · exact closed_free P hv hw a)
  have adj := (mem_bases.1 ht).1
  have m0 : p i ∉ t := fun h => m _ h (Or.inl rfl)
  have m1 : ∀ v ∈ t, Closed place q v → G.Adj (p i) v := fun v hv c => by by_contra n; exact m v hv (Or.inr ⟨c, n⟩)
  have inn : ∀ v ∈ t, place v ≠ inner q := fun v hv e => by
    rcases (P.axis_adj i v).1 (m1 v hv (Or.inl e)) with ⟨j, -, rfl⟩ | ⟨s, hs⟩
    · rw [(P.axis_iff j _).2 rfl] at e; cases e
    · rw [hs] at e; cases e
  have pln : ∀ v ∈ t, ∀ j s, place v = plane j s → s ≠ pos q j → j = i := fun v hv j s e n => by
    rcases (P.axis_adj i v).1 (m1 v hv (Or.inr ⟨j, s, e, n⟩)) with ⟨k, -, rfl⟩ | ⟨r, hr⟩
    · rw [(P.axis_iff k _).2 rfl] at e; cases e
    · rw [hr] at e; injection e with e; exact e.symm
  have off : ∀ j, p j ∉ t := fun j hj => by
    have ji : j ≠ i := by rintro rfl; exact m0 hj
    -- the two others are neighbours of `p j`
    obtain ⟨a, b, ab, e⟩ : ∃ a b, a ≠ b ∧ t.erase (p j) = {a, b} := Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem hj, (mem_bases.1 ht).2])
    obtain ⟨aj, ha⟩ := Finset.mem_erase.1 (e ▸ (by simp : a ∈ ({a, b} : Finset V)))
    obtain ⟨bj, hb⟩ := Finset.mem_erase.1 (e ▸ (by simp : b ∈ ({a, b} : Finset V)))
    have ja := adj _ hj a ha aj.symm; have jb := adj _ hj b hb bj.symm; have oab := adj a ha b hb ab
    -- an axis in the base besides `p j` brings in the third one
    have key : ∀ a b, a ∈ t → b ∈ t → a ≠ b → G.Adj (p j) a → G.Adj (p j) b → G.Adj a b → ∃ s, place a = plane j s := fun a b ha hb ab ja jb oab => by
      rcases (P.axis_adj j a).1 ja with ⟨k, kj, rfl⟩ | h
      swap
      · exact h
      have ki : k ≠ i := by rintro rfl; exact m0 ha
      have ij := (P.axis_adj j (p i)).2 (Or.inl ⟨i, ji.symm, rfl⟩); have ik := (P.axis_adj k (p i)).2 (Or.inl ⟨i, ki.symm, rfl⟩)
      have bi : b ≠ p i := by rintro rfl; exact m0 hb
      exact absurd jb.symm (P.square (p j) (p i) (p k) b (fun h => ja.ne h) bi.symm ij ik.symm oab)
    obtain ⟨s, hs⟩ := key a b ha hb ab ja jb oab
    obtain ⟨r, hr⟩ := key b a hb ha ab.symm jb ja oab.symm
    have sr := (P.plane_adj a b j j s r oab hs hr).2
    by_cases h : s = pos q j
    · exact ji (pln b hb j r hr (by rw [← h]; exact sr.symm))
    · exact ji (pln a ha j s hs h)
  refine ⟨t, ht, off, fun v hv j s e => ?_, inn⟩
  by_contra ji
  have hs : s = pos q j := by by_contra n; exact ji (pln v hv j s e n)
  obtain ⟨a, b, ab, e'⟩ : ∃ a b, a ≠ b ∧ t.erase v = {a, b} := Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem hv, (mem_bases.1 ht).2])
  obtain ⟨av, ha⟩ := Finset.mem_erase.1 (e' ▸ (by simp : a ∈ ({a, b} : Finset V)))
  obtain ⟨bv, hb⟩ := Finset.mem_erase.1 (e' ▸ (by simp : b ∈ ({a, b} : Finset V)))
  obtain ⟨qa, pa, sa⟩ := side_inner P ht off hv e ha av
  obtain ⟨qb, pb, sb⟩ := side_inner P ht off hv e hb bv
  have ne := P.inner_adj a b qa qb (adj a ha b hb ab) pa pb
  rcases two_octants j q qa qb ne (sa.trans hs) (sb.trans hs) with rfl | rfl
  exacts [inn a ha pa, inn b hb pb]

theorem mem_sides {i : Fin 3} {t : Finset V} : t ∈ sides G place p i ↔ t ∈ bases G ∧ (∀ j, p j ∉ t) ∧ ∃ v ∈ t, ∃ s, place v = plane i s := by unfold sides; rw [Finset.mem_filter]

/-- **The number of sides**: `sᵢ` of the bases without an axis are touched, `rest - sᵢ` are not. -/
theorem free_card (P : Placed G place p l) (i : Fin 3) : (sides G place p i).card + (free G (p i)).card = (rest G p).card := ThreeWings.sides_add_free P i

end

/-! ### The signs of the axes -/

/-- **The change of signs**: the axes `± e i` are on the same lines, and the rays in the octant `r` get equal signs. -/
theorem reframe {V : Type} {x : V → E} (h0 : ∀ v, x v ≠ 0) {e : Fin 3 → E} (he : Orthonormal ℝ e) {p : Fin 3 → V} (hp : ∀ i, OnLine x (e i) (p i)) (r : Fin 4) :
    ∃ e' : Fin 3 → E, Orthonormal ℝ e' ∧ (∀ i, OnLine x (e' i) (p i)) ∧ ∀ v, placeOf x e v = inner r → placeOf x e' v = inner 0 := by
  have s1 : ∀ i, SixResidual.sg r i = 1 ∨ SixResidual.sg r i = -1 := fun i => by unfold SixResidual.sg; split_ifs <;> simp
  let e' : Fin 3 → E := fun i => SixResidual.sg r i • e i
  have he' : Orthonormal ℝ e' := by
    refine ⟨fun i => ?_, fun i j ij => ?_⟩
    · change ‖SixResidual.sg r i • e i‖ = 1
      rw [norm_smul, he.1 i]; rcases s1 i with h | h <;> rw [h] <;> simp
    · change ⟪SixResidual.sg r i • e i, SixResidual.sg r j • e j⟫_ℝ = 0
      rw [inner_smul_left, inner_smul_right, he.2 ij]; simp
  refine ⟨e', he', fun i => ?_, fun v hv => ?_⟩
  · obtain ⟨c, hc⟩ := hp i
    refine ⟨c * SixResidual.sg r i, ?_⟩
    change x (p i) = (c * SixResidual.sg r i) • SixResidual.sg r i • e i
    rw [smul_smul, hc]; rcases s1 i with h | h <;> rw [h] <;> simp
  · obtain ⟨s, hs⟩ := (place_inner (coords_ne he (h0 v))).1 hv
    refine (place_inner (coords_ne he' (h0 v))).2 ⟨s, fun i => ?_⟩
    have : at_ x e' v i = SixResidual.sg r i * at_ x e v i := by change ⟪SixResidual.sg r i • e i, x v⟫_ℝ = _; rw [inner_smul_left]; rfl
    have hi := hs i
    change 0 < s * (SixResidual.sg 0 i * at_ x e' v i); rw [this]
    rw [show SixResidual.sg 0 i = 1 by unfold SixResidual.sg; rw [if_neg (Fin.succ_ne_zero i).symm], one_mul]; exact hi

end FivePath
