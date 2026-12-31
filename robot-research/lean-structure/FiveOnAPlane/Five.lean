import FiveOnAPlane.Count
import FiveOnAPlane.FieldFive

/-! # Five marked rays, and more (math-model 053b, the theorem) -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive ThreeOnAPlane CosineField

namespace FiveOnAPlane

variable {Y : Type} {y : Y → E} {n : E}

/-! ### The two known graphs -/

/-- For the pointed fifteen: choices that miss only the pair completed by `k`. -/
def one15 : ℕ → Finset ℕ
  | 8 => {0, 5, 11, 13, 16}
  | 10 => {1, 3, 11, 13, 16}
  | 15 => {1, 3, 9, 12, 14}
  | _ => {1, 3, 9, 12, 13}

theorem table15 : PlaneTable rowsC 53 19 actives {8, 10, 15, 18} one15 := by constructor <;> decide +kernel

theorem table16 : PlaneTable rowsG 25 21 (Finset.range 16) (Finset.Icc 16 20) oneG := by constructor <;> decide +kernel

/-! ### Counting all rays -/

/-- Active rays, rays of the plane, and at most one ray on the normal. -/
theorem split [Fintype Y] (hy : IsRays y) (hn : n ≠ 0) :
    {w | Active y n w}.ncard + (plane y n).ncard + {v | Dir (y v) n}.ncard = Fintype.card Y ∧
      {v | Dir (y v) n}.ncard ≤ 1 := by
  constructor
  · have d1 : Disjoint {w | Active y n w} (plane y n) := Set.disjoint_left.2 fun w h1 h2 => not_active_plane h2 h1
    have d2 : Disjoint ({w | Active y n w} ∪ plane y n) {v | Dir (y v) n} := Set.disjoint_left.2 fun w h1 h2 => by
      rcases h1 with h1 | h1
      exacts [not_active_pole h2 h1, pole_plane hn h2 h1]
    rw [← Set.ncard_union_eq d1 (Set.toFinite _) (Set.toFinite _), ← Set.ncard_union_eq d2 (Set.toFinite _) (Set.toFinite _),
      ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    congr 1
    ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h : Active y n w
    · exact Or.inl (Or.inl h)
    · rcases not_active hy h with h | h
      exacts [Or.inl (Or.inr h), Or.inr h]
  · rw [Set.ncard_le_one (Set.toFinite _)]
    intro a ha b hb
    exact (not_dir hy.not_parallel (Dir.trans ha (Dir.symm hb))).symm

/-- A least blocking set has at least fifteen rays. -/
theorem fifteen_le (h : Searches) (hy : IsRays y) (hn : n ≠ 0) {B : Finset Y} (hA : ∀ w ∈ B, Active y n w)
    (hB : Blocks y n B) (hm : ∀ w ∈ B, ¬Blocks y n ((B : Set Y) \ {w})) : 15 ≤ B.card := by
  classical
  obtain ⟨g, a, -, -⟩ := least_minimal hy hn hA hB hm
  simpa using h.1.1 _ _ _ _ g a

/-- **The rays that inequality (1) counts**: the case of at most sixteen rays in the blocking set. -/
theorem small [Fintype Y] (h : Searches) (hy : IsRays y) (hn : n ≠ 0) {S : Set Y} (hS : S ⊆ plane y n)
    (hi : Irredundant y S) (h5 : 5 ≤ S.ncard) {B : Finset Y} (hA : ∀ w ∈ B, Active y n w) (hB : Blocks y n B)
    (hm : ∀ w ∈ B, ¬Blocks y n ((B : Set Y) \ {w})) (h16 : B.card ≤ 16) :
    (S.ncard = 5 ∧ ∃ l : ℕ → Y, HasCopy y 21 ex13 l ∧ S = l '' ({16, 17, 18, 19, 20} : Finset ℕ)) ∨
      S.ncard + 12 ≤ {w | Active y n w}.ncard + {w | w ∈ plane y n \ S ∧ ∃ v, Dir (y v) n}.ncard := by
  classical
  have h15 := fifteen_le h hy hn hA hB hm
  obtain ⟨g, a, b, m⟩ := least_minimal hy hn hA hB hm
  have hBA : (B : Set Y) ⊆ {w | Active y n w} := fun w hw => hA w hw
  have cA := Set.ncard_sdiff_add_ncard_of_subset hBA (Set.toFinite _)
  rw [Set.ncard_coe_finset] at cA
  rcases (show B.card = 15 ∨ B.card = 16 by omega) with hc | hc
  · obtain ⟨l, hl, hP⟩ := h.1.2 _ _ _ _ g a (by simpa using hc)
    obtain ⟨L, hL, hp⟩ := hP.isExample
    obtain ⟨f, -, hf, hz, hcl⟩ := completions (X := fun i => L (cl i)) table15
      ((show IsTable rowsC 53 cl from fun i hi j hj => cl_zero hi hj).map L)
      (fun i hi => (map_ne_zero_iff L L.injective).2 (cl_ne hi)) hy (by rw [cl_ex (by norm_num)]; exact hp) hB
      (l := fun i => (l i).1) (fun i hi => by
        rw [cl_ex (by revert i; decide)]; exact hL i hi) (fun w hw => by
        obtain ⟨i, hi, e⟩ := hl.surjOn (Set.mem_univ ⟨w, hw⟩); exact ⟨i, hi, congrArg Subtype.val e⟩) fun i _ => (l i).2
    have cD : (f '' (({8, 10, 15, 18} : Finset ℕ) : Set ℕ)).ncard = 4 := by
      rw [Set.InjOn.ncard_image hf, Set.ncard_coe_finset]; rfl
    rcases count hy hn hS hi (by omega) hz hcl with e | e
    · rw [e, cD] at h5; omega
    · right; omega
  · obtain ⟨l, hl, hP⟩ := h.2.1 _ _ _ _ g a (by simpa using hc) b m
    obtain ⟨L, hp, hL⟩ := rigid13 hP fun i _ => (a (l i)).1
    have hT := isTable13.map L
    obtain ⟨f, hD, hf, hz, hcl⟩ := completions (X := fun i => L (ex13 i)) table16 hT
      (fun i hi => (map_ne_zero_iff L L.injective).2 (ex13_ne hi)) hy hp hB
      (l := fun i => (l i).1) (fun i hi => hL i (Finset.mem_range.1 hi)) (fun w hw => by
        obtain ⟨i, hi, e⟩ := hl.surjOn (Set.mem_univ ⟨w, hw⟩); exact ⟨i, hi, congrArg Subtype.val e⟩) fun i _ => (l i).2
    have cD : (f '' ((Finset.Icc 16 20 : Finset ℕ) : Set ℕ)).ncard = 5 := by
      rw [Set.InjOn.ncard_image hf, Set.ncard_coe_finset]; rfl
    rcases count hy hn hS hi (by omega) hz hcl with e | e
    · left
      refine ⟨by rw [e, cD], ?_⟩
      let l' : ℕ → Y := fun i => if i < 16 then (l i).1 else f i
      have hd : ∀ i < 21, Dir (y (l' i)) (L (ex13 i)) := fun i hi => by
        simp only [l']; split_ifs with h
        exacts [hL i h, (hD i (Finset.mem_Icc.2 (by omega))).1]
      refine ⟨l', ⟨fun i hi j hj e => ?_, L, hd⟩, ?_⟩
      · have hi : i < 21 := hi
        have hj : j < 21 := hj
        exact eq_of_dir hT (by omega) (by omega) (fun hij => (by decide +kernel : ∀ i ∈ Finset.range 21,
          ∀ j ∈ Finset.range 21, i ≠ j → ∃ k ∈ Finset.range 25, bit rowsG k i ≠ bit rowsG k j) i (Finset.mem_range.2 hi) j
          (Finset.mem_range.2 hj) hij) (hd i hi) (by rw [e]; exact hd j hj)
      · rw [e]
        have : (Finset.Icc 16 20 : Finset ℕ) = {16, 17, 18, 19, 20} := by decide
        rw [this]
        refine Set.image_congr fun i hi => ?_
        have : ¬i < 16 := by
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega
        simp [l', this]
    · right; omega

/-- **The theorem of 053b, all cases.**  At least five marked rays: the 21 rays of the example with their five marked
rays are present, or there are at least `k + 17` rays; and if there are exactly `k + 17` and `k ≥ 6`, then exactly
seventeen are active, they are a least blocking set, the plane holds only the marked rays, and the normal is no ray. -/
theorem five_or [Fintype Y] (h : Searches) (hy : IsRays y) (hn : n ≠ 0) {S : Set Y} (hS : S ⊆ plane y n)
    (hi : Irredundant y S) (h5 : 5 ≤ S.ncard) :
    (S.ncard = 5 ∧ ∃ l : ℕ → Y, HasCopy y 21 ex13 l ∧ S = l '' ({16, 17, 18, 19, 20} : Finset ℕ)) ∨
      S.ncard + 17 ≤ Fintype.card Y ∧ (6 ≤ S.ncard → Fintype.card Y = S.ncard + 17 →
        ∃ B : Finset Y, B.card = 17 ∧ (B : Set Y) = {w | Active y n w} ∧ Blocks y n B ∧
          (∀ w ∈ B, ¬Blocks y n ((B : Set Y) \ {w})) ∧ plane y n = S ∧ ∀ v, ¬Dir (y v) n) := by
  classical
  obtain ⟨B, hA, hB, hm⟩ := exists_least hy hn fun ⟨c, hc, h0⟩ => hi.blocks ⟨c, hc, fun w hw => h0 w (hS hw)⟩
  obtain ⟨s1, s2⟩ := split hy hn
  have s3 := Set.ncard_sdiff_add_ncard_of_subset hS (Set.toFinite _)
  have hBA : (B : Set Y) ⊆ {w | Active y n w} := fun w hw => hA w hw
  have cA := Set.ncard_le_ncard hBA (Set.toFinite _)
  rw [Set.ncard_coe_finset] at cA
  by_cases h16 : B.card ≤ 16
  · have h15 := fifteen_le h hy hn hA hB hm
    rcases small h hy hn hS hi h5 hA hB hm h16 with e | e
    · exact Or.inl e
    · right
      -- the last term is 0 without the normal, and at most the number of further rays of the plane
      by_cases hv : ∃ v, Dir (y v) n
      · have hv1 : 0 < {v | Dir (y v) n}.ncard := (Set.ncard_pos (Set.toFinite _)).2 hv
        have e2 : {w | w ∈ plane y n \ S ∧ ∃ v, Dir (y v) n} = plane y n \ S := by ext w; simp [hv]
        rw [e2] at e
        constructor
        · omega
        · intro h6 hN; omega
      · have e2 : {w | w ∈ plane y n \ S ∧ ∃ v, Dir (y v) n} = ∅ := by ext w; simp [hv]
        rw [e2, Set.ncard_empty] at e
        constructor
        · omega
        · intro h6 hN; omega
  · right
    refine ⟨by omega, fun h6 hN => ⟨B, by omega, ?_, hB, hm, ?_, ?_⟩⟩
    · exact Set.eq_of_subset_of_ncard_le hBA (by rw [Set.ncard_coe_finset]; omega) (Set.toFinite _)
    · exact (Set.eq_of_subset_of_ncard_le hS (by omega) (Set.toFinite _)).symm
    · intro v hv
      have := (Set.ncard_pos (Set.toFinite _)).2 (show {v | Dir (y v) n}.Nonempty from ⟨v, hv⟩)
      omega

/-- **Five marked rays: at least 21 rays; with 21 rays the example**, up to rotation and relabelling, marking included;
the squared cosines generate `ℚ(√13)`. -/
theorem five_marked [Fintype Y] (h : Searches) (hy : IsRays y) (hn : n ≠ 0) {S : Set Y} (hS : S ⊆ plane y n)
    (hi : Irredundant y S) (h5 : S.ncard = 5) : 21 ≤ Fintype.card Y ∧ (Fintype.card Y = 21 →
      cosField y = Subfield.closure {Real.sqrt 13} ∧ S = plane y n ∧
        ∃ l : ℕ → Y, IsCopy y 21 ex13 l ∧ S = l '' ({16, 17, 18, 19, 20} : Finset ℕ)) := by
  classical
  rcases five_or h hy hn hS hi h5.ge with ⟨-, l, hl, e⟩ | ⟨h1, -⟩
  · have := Finset.card_le_univ ((Finset.range 21).image l)
    rw [Finset.card_image_of_injOn (by simpa using hl.1), Finset.card_range] at this
    refine ⟨this, fun hN => ?_⟩
    have hc := copy_of_card hl hN
    refine ⟨field13 hc, Set.Subset.antisymm hS fun w hw => ?_, l, hc, e⟩
    -- a ray of the plane has a marked label
    obtain ⟨i, hi', rfl⟩ := hc.1.surjOn (Set.mem_univ w)
    have hi' : i < 21 := hi'
    obtain ⟨L, hL⟩ := hc.2
    have hL : ∀ i < 21, Dir (y (l i)) (L (ex13 i)) := hL
    have mk : ∀ i ∈ ({16, 17, 18, 19, 20} : Finset ℕ), l i ∈ plane y n := fun i hi => hS (e ▸ ⟨i, hi, rfl⟩)
    have hp : Dir n (L (ex13 21)) := by
      have np : ∀ r : ℝ, y (l 17) ≠ r • y (l 16) := hy.not_parallel _ _ fun e' => by
        have := hl.1 (show 16 ∈ Set.Iio 21 from by simp) (show 17 ∈ Set.Iio 21 from by simp) e'
        omega
      exact stepv (hL 16 (by norm_num)) (hL 17 (by norm_num)) (hy.ne_zero _) np hn (mk 16 (by decide)) (mk 17 (by decide))
        ((map_ne_zero_iff L L.injective).2 (ex13_ne (by norm_num)))
        (((isTable13.map L) 21 (by norm_num) 16 (by norm_num)).2 (by decide +kernel))
        (((isTable13.map L) 21 (by norm_num) 17 (by norm_num)).2 (by decide +kernel))
    have hw : ⟪n, y (l i)⟫_ℝ = 0 := hw
    rw [hp.inner (hL i hi'), (isTable13.map L) 21 (by norm_num) i (by omega)] at hw
    rw [e]
    exact ⟨i, (by decide +kernel : ∀ i ∈ Finset.range 21, bit rowsG 21 i = true → i ∈ ({16, 17, 18, 19, 20} : Finset ℕ)) i
      (Finset.mem_range.2 hi') hw, rfl⟩
  · exact ⟨by omega, fun hN => by omega⟩

/-- **Six or more marked rays: at least `k + 17` rays**; with exactly `k + 17` there are seventeen active rays, and all
others are the marked ones. -/
theorem six_up [Fintype Y] (h : Searches) (hy : IsRays y) (hn : n ≠ 0) {S : Set Y} (hS : S ⊆ plane y n)
    (hi : Irredundant y S) (h6 : 6 ≤ S.ncard) : S.ncard + 17 ≤ Fintype.card Y ∧ (Fintype.card Y = S.ncard + 17 →
      {w | Active y n w}.ncard = 17 ∧ plane y n = S ∧ ∀ v, ¬Dir (y v) n) := by
  rcases five_or h hy hn hS hi (by omega) with ⟨h1, -⟩ | ⟨h1, h2⟩
  · omega
  · refine ⟨h1, fun hN => ?_⟩
    obtain ⟨B, b1, b2, -, -, b3, b4⟩ := h2 h6 hN
    exact ⟨by rw [← b2, Set.ncard_coe_finset, b1], b3, b4⟩

/-- **Five marked rays: exactly 21 rays.** -/
theorem five_exactly (h : Searches) (N : ℕ) : MarkedNeeds 5 N ↔ N ≤ 21 := by
  constructor
  · intro hN
    simpa using hN (Fin 21) raysFive (ex13 21) _ raysFive_rays (ex13_ne (by norm_num)) raysFive_pairs.2.2.ge
      raysFive_irredundant (by rw [Set.ncard_eq_toFinset_card']; decide)
  · intro hN Y _ y n S hy hn hS hi h2
    exact hN.trans (five_marked h hy hn hS hi h2).1

end FiveOnAPlane
