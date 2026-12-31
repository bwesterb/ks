import FiveOnAPlane.Types
import FiveOnAPlane.SixChecks

/-! # Eight systems on 23 rays with six marked rays, of different types (math-model 053d) -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive ThreeOnAPlane

namespace FiveOnAPlane

/-- **The eight systems**: 0 to 16 the active rays, 17 to 22 the marked rays, 23 the normal; vectors of length 1. -/
noncomputable def ex6 (k : Fin 8) : ℕ → E := (box_table (by norm_num) (box6 k)).choose

/-- The 23 rays; 17, ..., 22 are marked. -/
noncomputable def raysSix (k : Fin 8) (i : Fin 23) : E := ex6 k i

/-- **Exactly the right angles of the table.** -/
theorem isTable6' (k : Fin 8) : IsTable (rows6 k) 24 (ex6 k) := (box_table (by norm_num) (box6 k)).choose_spec.1

/-- **Length 1, and at most `2·10⁻⁹` from the listed coordinates.** -/
theorem ex6_near (k : Fin 8) : (∀ i < 24, ⟪ex6 k i, ex6 k i⟫_ℝ = 1) ∧
    ∀ i, ∀ l : Fin 3, |ex6 k i l - (ent (approx6 k) i l : ℝ) / 1000000000000| ≤ 1 / 500000000 :=
  (box_table (by norm_num) (box6 k)).choose_spec.2

theorem isTable6 (k : Fin 8) : IsTable (rows6 k) 23 (ex6 k) := fun i hi j hj => isTable6' k i (by omega) j (by omega)

theorem raysSix_rays (k : Fin 8) : IsRays (raysSix k) := by
  have r := (isTable6' k).rays (sep6a k) (sep6b k)
  exact ⟨fun i => r.ne_zero ⟨i, by omega⟩, fun i j hij s =>
    r.not_parallel ⟨i, by omega⟩ ⟨j, by omega⟩ (fun e => hij (Fin.ext (by simpa using e))) s⟩

theorem normal6_ne (k : Fin 8) : ex6 k 23 ≠ 0 := by
  have := (ex6_near k).1 23 (by norm_num)
  intro h; rw [h, inner_zero_left] at this; norm_num at this

theorem list6 (k : Fin 8) : ListOk (rows6 k) 23 := ⟨list6a k, list6b k, list6c k⟩

theorem mark6_eq : ofBits 23 mark6 = marks6 := by
  ext w; change mark6.testBit w = true ↔ 17 ≤ (w : ℕ); revert w; decide +kernel

/-- **The marked rays are exactly the rays at a right angle to the normal.** -/
theorem raysSix_plane (k : Fin 8) : plane (raysSix k) (ex6 k 23) = marks6 := by
  rw [← mark6_eq]
  exact plane_eq (isTable6' k) (by norm_num) (by norm_num) (plane6 k)

theorem raysSix_irredundant (k : Fin 8) : Irredundant (raysSix k) marks6 := by
  rw [← mark6_eq]
  exact irredundant_of (raysSix_rays k) (isTable6 k) (list6 k) (zero6 k) (single6 k)

/-- **Every two marked rays take all four pairs of values.** -/
theorem raysSix_pairsFull (k : Fin 8) : PairsFull (raysSix k) marks6 := by
  rw [← mark6_eq]
  exact pairs_of (raysSix_rays k) (isTable6 k) (list6 k) (pairs6 k)

theorem ofBits_ncard (n O : ℕ) : (ofBits n O).ncard = ones n O := by
  have e : ofBits n O = ((Finset.univ.filter fun i : Fin n => O.testBit i = true : Finset (Fin n)) : Set (Fin n)) := by
    ext i; simp [ofBits]
  have h : ((List.range n).filter fun i => O.testBit i) =
      ((List.finRange n).filter fun i : Fin n => O.testBit i).map Fin.val := by
    rw [← List.map_coe_finRange_eq_range, List.filter_map]; rfl
  rw [e, Set.ncard_coe_finset, ones, h, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext i; simp

theorem marks6_card : marks6.ncard = 6 := by rw [← mark6_eq, ofBits_ncard]; decide +kernel

/-- **The table of 053d**: strings of each weight, all strings, all colourings. -/
theorem raysSix_count (k : Fin 8) :
    (∀ w < 7, {T ∈ strings (raysSix k) marks6 | T.ncard = w}.ncard = (weights6 k).getD w 0) ∧
    (strings (raysSix k) marks6).ncard = number6 k ∧
    {c | IsColouring (raysSix k) Set.univ c}.ncard = colourings6 k := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  · rw [← mark6_eq]
    refine (strings_ncard (raysSix_rays k) (isTable6 k) (list6 k) mark6 (fun T => T.ncard = w) (fun O => Nat.beq (ones 23 O) w)
      (fun O => by rw [ofBits_ncard, Nat.beq_eq])).trans ?_
    exact weight6 k w (Finset.mem_range.2 hw)
  · rw [← mark6_eq]
    have := strings_ncard (raysSix_rays k) (isTable6 k) (list6 k) mark6 (fun _ => True) (fun _ => true) (by simp)
    simp only [and_true, Set.ofPred_mem_eq] at this
    exact Eq.trans (by congr 1) (this.trans (strings6 k))
  · exact (colourings_ncard (raysSix_rays k) (isTable6 k) (list6 k)).trans (colour6 k)

/-- Systems of the same type have the same number of strings of each weight. -/
theorem SameType.weights {Y Y' : Type} {y : Y → E} {S : Set Y} {y' : Y' → E} {S' : Set Y'} (h : SameType y S y' S') (w : ℕ) :
    {T ∈ strings y S | T.ncard = w}.ncard = {T ∈ strings y' S' | T.ncard = w}.ncard := by
  obtain ⟨f, hf, e⟩ := h
  have sub : ∀ T ∈ strings y S, T ⊆ S := by rintro _ ⟨c, -, rfl⟩; exact Set.inter_subset_right
  have c : ∀ T ∈ strings y S, (f '' T).ncard = T.ncard := fun T hT => (hf.injOn.mono (sub T hT)).ncard_image
  have e2 : {T ∈ strings y' S' | T.ncard = w} = (fun T => f '' T) '' {T ∈ strings y S | T.ncard = w} := by
    ext T
    rw [← e]
    constructor
    · rintro ⟨⟨T, hT, rfl⟩, h⟩; exact ⟨T, ⟨hT, (c T hT).symm.trans h⟩, rfl⟩
    · rintro ⟨T, ⟨hT, h⟩, rfl⟩; exact ⟨⟨T, hT, rfl⟩, (c T hT).trans h⟩
  rw [e2, Set.InjOn.ncard_image]
  intro T hT T' hT' h
  exact (hf.injOn.image_eq_image_iff (sub T hT.1) (sub T' hT'.1)).1 h

/-- **The eight types are different**, whatever the order of the marked rays. -/
theorem raysSix_types (k k' : Fin 8) (h : SameType (raysSix k) marks6 (raysSix k') marks6) : k = k' := by
  have e : ∀ w ∈ Finset.range 7, (weights6 k).getD w 0 = (weights6 k').getD w 0 := fun w hw => by
    have hw := Finset.mem_range.1 hw
    rw [← (raysSix_count k).1 w hw, ← (raysSix_count k').1 w hw, h.weights]
  revert e; clear h; revert k k'; decide +kernel

end FiveOnAPlane
