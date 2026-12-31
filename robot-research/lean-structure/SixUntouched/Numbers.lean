import QuadrantSwitches.Main

/-!
# The occurrences of five untouched bases are numbered by their quadrants (057zf section 2, 057zg section 3)

`numbered_set`: for every set `L` of rays that is closed downwards in the order of the azimuths modulo 90 degrees, the occurrences in `L` fill the quadrants
`0, 1, 2, 3, 0, 1, …` one after the other.  Any list of bases, any pole that cannot be zero, any number of rays, bases with common rays.
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches
open Classical

namespace SixUntouched

/-! ### Counting modulo four -/

/-- The number of `i < n` with `i = j` modulo 4. -/
def cnt (n : ℕ) (j : ZMod 4) : ℕ := ((Finset.range n).filter fun i => ((i : ℕ) : ZMod 4) = j).card

theorem cast_eq (n : ℕ) (j : ZMod 4) : ((n : ℕ) : ZMod 4) = j ↔ n % 4 = j.val := by
  rw [← ZMod.val_natCast]; exact ⟨fun h => h ▸ rfl, fun h => ZMod.val_injective 4 h⟩

theorem cnt_val (n : ℕ) (j : ZMod 4) : cnt n j = n / 4 + if j.val < n % 4 then 1 else 0 := by
  have hj := ZMod.val_lt j
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    have : cnt (n + 1) j = cnt n j + if n % 4 = j.val then 1 else 0 := by
      unfold cnt
      rw [Finset.range_add_one, Finset.filter_insert]
      simp only [cast_eq]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    rw [this, ih]; split_ifs <;> omega

theorem cnt_add (m n : ℕ) (j : ZMod 4) :
    cnt (m + n) j = cnt m j + ((Finset.range n).filter fun i => ((m + i : ℕ) : ZMod 4) = j).card := by
  unfold cnt
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) (Nat.le_add_right m n), Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
  congr 1
  refine (Finset.card_bij (fun i _ => m + i) ?_ ?_ ?_).symm
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hi ⊢; have := hi.1; exact ⟨by omega, hi.2⟩
  · intro i _ i' _ h; omega
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hi ⊢
    have h1 := hi.1
    exact ⟨i - m, ⟨by omega, by rw [show m + (i - m) = i by omega]; exact hi.2⟩, by omega⟩

/-- Four numbers with one step up after `3` and one step down after `d` are the counts of `0, 1, …, S - 1` modulo four. -/
theorem cnt_of_jumps {A : ZMod 4 → ℕ} {d : ZMod 4}
    (h : ∀ j, A (j + 1) + (if j = d then 1 else 0) = A j + if j = 3 then 1 else 0) (j : ZMod 4) : A j = cnt (∑ i, A i) j := by
  rw [cnt_val, sum4]
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  rw [show (0 : ZMod 4) + 1 = 1 from rfl] at h0
  rw [show (1 : ZMod 4) + 1 = 2 from rfl] at h1
  rw [show (2 : ZMod 4) + 1 = 3 from rfl] at h2
  rw [show (3 : ZMod 4) + 1 = 0 from rfl] at h3
  rw [ite_eq_right (show ¬(0 : ZMod 4) = 3 by decide)] at h0
  rw [ite_eq_right (show ¬(1 : ZMod 4) = 3 by decide)] at h1
  rw [ite_eq_right (show ¬(2 : ZMod 4) = 3 by decide)] at h2
  rw [ite_eq_left rfl] at h3
  have v0 : (0 : ZMod 4).val = 0 := rfl
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by clear h h0 h1 h2 h3; revert d; decide
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp only [show ¬(0 : ZMod 4) = 1 by decide, show ¬(0 : ZMod 4) = 2 by decide, show ¬(0 : ZMod 4) = 3 by decide,
      show ¬(1 : ZMod 4) = 0 by decide, show ¬(1 : ZMod 4) = 2 by decide, show ¬(1 : ZMod 4) = 3 by decide,
      show ¬(2 : ZMod 4) = 0 by decide, show ¬(2 : ZMod 4) = 1 by decide, show ¬(2 : ZMod 4) = 3 by decide,
      show ¬(3 : ZMod 4) = 0 by decide, show ¬(3 : ZMod 4) = 1 by decide, show ¬(3 : ZMod 4) = 2 by decide, ite_true, ite_false] at h0 h1 h2 h3 <;>
    rcases hj with rfl | rfl | rfl | rfl <;> simp only [v0, v1, v2, v3] <;> split_ifs <;> omega

/-! ### The sweep -/

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}

theorem mult_active' (hx : IsRays x) (hT : Bases x T) {u : V} (h : ¬Active x p u) : mult x T p u = 0 := by
  by_contra n; exact h (mult_active hx hT n)

/-- With five untouched bases one colour is missed twice, the others once. -/
theorem one_double (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (h5 : (untouched x T p).card = 5) {k : V → ZMod 4}
    (hk : Fits x p k) (hP : Proper x p k) : ∃ d, ∀ j, misses x T p k j = 1 + if j = d then 1 else 0 := by
  have pos : ∀ j, 1 ≤ misses x T p k j := fun j => by
    obtain ⟨t, ht, h⟩ := missed hx hT hp hB hk (hP.free j)
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, h⟩⟩
  have s := sum_misses hx hT hP
  rw [h5, sum4] at s
  have h0 := pos 0; have h1 := pos 1; have h2 := pos 2; have h3 := pos 3
  have all : ∀ {P : ZMod 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ j, P j := by
    intro P p0 p1 p2 p3 j; have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
    rcases this with rfl | rfl | rfl | rfl <;> assumption
  have c : (misses x T p k 0 = 2 ∧ misses x T p k 1 = 1 ∧ misses x T p k 2 = 1 ∧ misses x T p k 3 = 1) ∨
      (misses x T p k 0 = 1 ∧ misses x T p k 1 = 2 ∧ misses x T p k 2 = 1 ∧ misses x T p k 3 = 1) ∨
      (misses x T p k 0 = 1 ∧ misses x T p k 1 = 1 ∧ misses x T p k 2 = 2 ∧ misses x T p k 3 = 1) ∨
      (misses x T p k 0 = 1 ∧ misses x T p k 1 = 1 ∧ misses x T p k 2 = 1 ∧ misses x T p k 3 = 2) := by omega
  rcases c with ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩
  · exact ⟨0, all (by rw [a0]; rfl) (by rw [a1]; rfl) (by rw [a2]; rfl) (by rw [a3]; rfl)⟩
  · exact ⟨1, all (by rw [a0]; rfl) (by rw [a1]; rfl) (by rw [a2]; rfl) (by rw [a3]; rfl)⟩
  · exact ⟨2, all (by rw [a0]; rfl) (by rw [a1]; rfl) (by rw [a2]; rfl) (by rw [a3]; rfl)⟩
  · exact ⟨3, all (by rw [a0]; rfl) (by rw [a1]; rfl) (by rw [a2]; rfl) (by rw [a3]; rfl)⟩

/-- **The axes are normalised**: the quadrant missed twice is the last one, number 3. -/
def Normal (x : V → E) (T : Finset (Finset V)) (p a b : E) : Prop :=
  ∀ j, misses x T p (fun u => quadrant p a b (x u)) j = 1 + if j = 3 then 1 else 0

/-- A set closed downwards in the order of the angles. -/
def Down (x : V → E) (p a b : E) (L : Set V) : Prop := ∀ u w, angle p a b (x u) ≤ angle p a b (x w) → w ∈ L → u ∈ L

omit [Fintype V] in
theorem quadrant_fits (hx : IsRays x) (hp : p ≠ 0) (A : Axes p a b) : Fits x p (fun u => quadrant p a b (x u)) := by
  have := moved_fits hx hp A (L := ∅) (fun h u _ _ _ => by simp)
  refine ⟨fun h u h1 h2 h3 => ?_, fun h u w h1 h2 h3 h4 h5 h6 => ?_⟩
  · have := this.hor h u h1 h2 h3; simpa [moved] using this
  · have := this.act h u w h1 h2 h3 h4 h5 h6; simpa [moved] using this

omit [Fintype V] in
theorem quadrant_proper (hp : p ≠ 0) (A : Axes p a b) : Proper x p (fun u => quadrant p a b (x u)) :=
  fun _ _ hu hw o => (geo_obtuse hp A hu hw o).1

/-- **The numbering.** -/
theorem numbered_set (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (h5 : (untouched x T p).card = 5) (A : Axes p a b)
    (N : Normal x T p a b) {L : Set V} (hL : Down x p a b L) (j : ZMod 4) :
    ∑ u with u ∈ L ∧ quadrant p a b (x u) = j, mult x T p u = cnt (∑ u with u ∈ L, mult x T p u) j := by
  have whole : Whole x p L := fun h u hh hu o => by
    have e := (geo_right hx hp A hh hu o).2
    exact ⟨hL u h e.ge, hL h u e.le⟩
  have k1 := moved_fits hx hp A whole
  have k2 := moved_proper (x := x) hp A (L := L) fun u w _ _ hw h => hL u w h.le hw
  obtain ⟨d, hd⟩ := one_double hx hT hp hB h5 k1 k2
  have jump : ∀ j, (∑ u with u ∈ L ∧ quadrant p a b (x u) = j + 1, mult x T p u) + (if j = d then 1 else 0) =
      (∑ u with u ∈ L ∧ quadrant p a b (x u) = j, mult x T p u) + if j = 3 then 1 else 0 := by
    intro j
    have e1 := misses_add hx hT k2 j
    have e2 := misses_add hx hT (quadrant_proper (x := x) hp A) j
    rw [hd j, h5] at e1
    rw [N j, h5] at e2
    have s1 : ∑ u with moved x p a b L u = j, mult x T p u = (∑ u with u ∈ L ∧ quadrant p a b (x u) = j + 1, mult x T p u) +
        ∑ u with u ∉ L ∧ quadrant p a b (x u) = j, mult x T p u := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => u ∈ L), Finset.filter_filter, Finset.filter_filter]
      congr 1 <;> refine Finset.sum_congr (Finset.filter_congr fun u _ => ?_) fun _ _ => rfl
      · unfold moved
        constructor
        · rintro ⟨h, hu⟩; rw [ite_eq_left hu] at h; exact ⟨hu, sub_eq_iff_eq_add.1 h⟩
        · rintro ⟨hu, h⟩; rw [ite_eq_left hu]; exact ⟨sub_eq_iff_eq_add.2 h, hu⟩
      · unfold moved
        constructor
        · rintro ⟨h, hu⟩; rw [ite_eq_right hu, sub_zero] at h; exact ⟨hu, h⟩
        · rintro ⟨hu, h⟩; rw [ite_eq_right hu, sub_zero]; exact ⟨h, hu⟩
    have s2 : ∑ u with quadrant p a b (x u) = j, mult x T p u = (∑ u with u ∈ L ∧ quadrant p a b (x u) = j, mult x T p u) +
        ∑ u with u ∉ L ∧ quadrant p a b (x u) = j, mult x T p u := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => u ∈ L), Finset.filter_filter, Finset.filter_filter]
      congr 1 <;> refine Finset.sum_congr (Finset.filter_congr fun u _ => and_comm) fun _ _ => rfl
    rw [s1] at e1
    rw [s2] at e2
    omega
  refine (cnt_of_jumps (A := fun j => ∑ u with u ∈ L ∧ quadrant p a b (x u) = j, mult x T p u) jump j).trans ?_
  congr 1
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun u => u ∈ L) (fun u => quadrant p a b (x u))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.filter_filter]

/-- **The numbering of one group.**  In the group with the angle `ρ` the occurrences have the quadrants of their positions. -/
theorem numbered_level (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (h5 : (untouched x T p).card = 5) (A : Axes p a b)
    (N : Normal x T p a b) (ρ : ℝ) (j : ZMod 4) :
    ∑ u with angle p a b (x u) = ρ ∧ quadrant p a b (x u) = j, mult x T p u =
      ((Finset.range (∑ u with angle p a b (x u) = ρ, mult x T p u)).filter fun i =>
        ((∑ u with angle p a b (x u) < ρ, mult x T p u + i : ℕ) : ZMod 4) = j).card := by
  have h1 : ∑ u with angle p a b (x u) < ρ ∧ quadrant p a b (x u) = j, mult x T p u = cnt (∑ u with angle p a b (x u) < ρ, mult x T p u) j := by
    convert numbered_set hx hT hp hB h5 A N (L := {u | angle p a b (x u) < ρ}) (fun u w h hw => lt_of_le_of_lt h hw) j <;> exact Iff.rfl
  have h2 : ∑ u with angle p a b (x u) ≤ ρ ∧ quadrant p a b (x u) = j, mult x T p u = cnt (∑ u with angle p a b (x u) ≤ ρ, mult x T p u) j := by
    convert numbered_set hx hT hp hB h5 A N (L := {u | angle p a b (x u) ≤ ρ}) (fun u w h hw => le_trans h hw) j <;> exact Iff.rfl
  have s : ∀ (P : V → Prop) [DecidablePred P], ∑ u with angle p a b (x u) ≤ ρ ∧ P u, mult x T p u = (∑ u with angle p a b (x u) < ρ ∧ P u, mult x T p u) +
      ∑ u with angle p a b (x u) = ρ ∧ P u, mult x T p u := fun P _ => by
    rw [← Finset.sum_union (Finset.disjoint_filter.2 fun u _ h h' => absurd h'.1 (ne_of_lt h.1))]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, le_iff_lt_or_eq]; tauto
  have s' := s fun _ => True
  simp only [and_true] at s'
  rw [s fun u => quadrant p a b (x u) = j, h1, s', cnt_add] at h2
  omega

/-- The sum of all occurrences is fifteen. -/
theorem fifteen (hT : Bases x T) (h5 : (untouched x T p).card = 5) : ∑ u, mult x T p u = 15 := by
  have := sum_used (x := x) (p := p) hT
  rw [h5] at this
  refine Eq.trans ?_ this
  exact (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by by_contra n; exact hu (mem_used.2 n)).symm

/-! ### Turning the axes -/

theorem Axes.next (A : Axes p a b) : Axes p b (-a) :=
  ⟨A.norm_b, by rw [norm_neg, A.norm_a], by rw [inner_neg_right, real_inner_comm, A.ab, neg_zero], A.pb, by rw [inner_neg_right, A.pa, neg_zero]⟩

theorem next_quadrant (hp : p ≠ 0) (A : Axes p a b) {y : E} (hy : ∀ r : ℝ, y ≠ r • p) :
    quadrant p a b y = quadrant p b (-a) y + 1 ∧ angle p b (-a) y = angle p a b y := by
  have n := A.plane' hp hy
  have q := quarter (X := side p y * ⟪y, b⟫_ℝ) (Y := side p y * ⟪y, -a⟫_ℝ) (by
    rw [inner_neg_right]; rintro ⟨h1, h2⟩; exact n ⟨by linarith, h1⟩)
  unfold quadrant angle
  rw [show -(side p y * ⟪y, -a⟫_ℝ) = side p y * ⟪y, a⟫_ℝ by rw [inner_neg_right]; ring] at q
  exact ⟨q.1, q.2.symm⟩

/-- **The axes can be normalised by quarter turns**; this changes no angle. -/
theorem exists_normal (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (h5 : (untouched x T p).card = 5) (A : Axes p a b) :
    ∃ a' b', Axes p a' b' ∧ Normal x T p a' b' ∧ (∀ y : E, (∀ r : ℝ, y ≠ r • p) → angle p a' b' y = angle p a b y) ∧
      (a' = a ∧ b' = b ∨ a' = b ∧ b' = -a ∨ a' = -a ∧ b' = -b ∨ a' = -b ∧ b' = a) := by
  have step : ∀ {a b : E} {d : ZMod 4}, Axes p a b → (∀ j, misses x T p (fun u => quadrant p a b (x u)) j = 1 + if j = d + 1 then 1 else 0) →
      ∀ j, misses x T p (fun u => quadrant p b (-a) (x u)) j = 1 + if j = d then 1 else 0 := by
    intro a b d A h j
    have := h (j + 1)
    simp only [add_left_inj] at this
    rw [← this]
    unfold misses
    congr 1
    refine Finset.filter_congr fun t ht => forall_congr' fun u => forall_congr' fun hu => not_congr ?_
    show quadrant p b (-a) (x u) = j ↔ quadrant p a b (x u) = j + 1
    rw [(next_quadrant hp A (active_of_untouched hx hT ht hu).2).1, add_left_inj]
  obtain ⟨d, hd⟩ := one_double hx hT hp hB h5 (quadrant_fits hx hp A) (quadrant_proper (x := x) hp A)
  have A1 := Axes.next A
  have A2 := Axes.next A1
  have A3 := Axes.next A2
  have c : d = 3 ∨ d = 3 + 1 ∨ d = 3 + 1 + 1 ∨ d = 3 + 1 + 1 + 1 := by clear hd; revert d; decide
  rcases c with rfl | rfl | rfl | rfl
  · exact ⟨a, b, A, hd, fun _ _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨b, -a, A1, step A hd, fun y hy => (next_quadrant hp A hy).2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨-a, -b, A2, step A1 (step A hd), fun y hy => (next_quadrant hp A1 hy).2.trans (next_quadrant hp A hy).2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · refine ⟨-b, a, by simpa using A3, by simpa [Normal] using step A2 (step A1 (step A hd)), fun y hy => ?_, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    have := (next_quadrant hp A2 hy).2
    rw [neg_neg] at this
    exact this.trans ((next_quadrant hp A1 hy).2.trans (next_quadrant hp A hy).2)

end SixUntouched
