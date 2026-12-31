import OnePair.Fifteen
import OnePair.Fifteen2

/-! # The graph with sixteen active rays, alone or with one active ray more: no exceptional pair (051d, section 2B) -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive EighteenActive ForcedOne

namespace OnePair

/-- A table with several colourings `cs` of the active labels `act` and the horizontal labels `hor`. -/
structure Tab (o : ℕ → ℕ → Bool) (N st : ℕ) (act hor : Finset ℕ) (cs : List (Finset ℕ × Finset ℕ)) : Prop where
  good : ∀ a ∈ cs, Good o N st a.1 hor a.1 a.2
  lt : ∀ i ∈ act, i < N
  sub : ∀ a ∈ cs, a.1 ⊆ act
  side : ∀ i ∈ act, ∃ h ∈ hor, o h i = true
  off : ∀ i ∈ act, ∃ u ∈ Finset.range N, o i u ≠ o st u
  apart : ∀ k ∈ hor, ∀ l ∈ hor, k ≠ l → ∃ u ∈ Finset.range N, o k u ≠ o l u
  /-- A right angle between active labels: one of them, or the third ray, gets a 1, or the third direction is no label. -/
  cover : ∀ a ∈ cs, ∀ i ∈ act, ∀ j ∈ act, o i j = true → i ∈ a.1 ∨ j ∈ a.1 ∨ (∃ k ∈ a.1 ∪ a.2, o k i = true ∧ o k j = true) ∨
    ∀ k ∈ act ∪ hor, o k i = true → o k j = false

/-- The label `j` can get a 1 beside `a`. -/
def av (o : ℕ → ℕ → Bool) (j : ℕ) (a : Finset ℕ × Finset ℕ) : Prop := ∀ i ∈ a.1 ∪ a.2, o j i = false
/-- The horizontal direction at a right angle to the label `k` can get a 1 beside `a`. -/
def pv (o : ℕ → ℕ → Bool) (hor : Finset ℕ) (k : ℕ) (a : Finset ℕ × Finset ℕ) : Prop :=
  k ∉ a.2 ∧ ∀ i ∈ a.1, ∀ h ∈ hor, o h i = true → o h k = false

instance (o j a) : Decidable (av o j a) := inferInstanceAs (Decidable (∀ i ∈ a.1 ∪ a.2, o j i = false))
instance (o hor k a) : Decidable (pv o hor k a) :=
  inferInstanceAs (Decidable (k ∉ a.2 ∧ ∀ i ∈ a.1, ∀ h ∈ hor, o h i = true → o h k = false))

/-- Every two prescriptions are met by one of the colourings. -/
structure Meets (o : ℕ → ℕ → Bool) (hor : Finset ℕ) (cs : List (Finset ℕ × Finset ℕ)) : Prop where
  aa : ∀ j ∈ hor, ∀ k ∈ hor, j ≠ k → o j k = false → ∃ a ∈ cs, av o j a ∧ av o k a
  ap : ∀ j ∈ hor, ∀ k ∈ hor, j ≠ k → ∃ a ∈ cs, av o j a ∧ pv o hor k a
  pp : ∀ j ∈ hor, ∀ k ∈ hor, j ≠ k → o j k = false → ∃ a ∈ cs, pv o hor j a ∧ pv o hor k a
  a : ∀ j ∈ hor, ∃ a ∈ cs, av o j a
  p : ∀ j ∈ hor, ∃ a ∈ cs, pv o hor j a
  ne : cs ≠ []

variable {V : Type} {x : V → E} {p : E} {o : ℕ → ℕ → Bool} {N st : ℕ} {act hor : Finset ℕ}
  {cs : List (Finset ℕ × Finset ℕ)}

/-- **A table that meets every two prescriptions: no exceptional pair.** -/
theorem table_both (T : Tab o N st act hor cs) (M : Meets o hor cs) {X : ℕ → E} (hX : ∀ i < N, X i ≠ 0)
    (ho : ∀ i < N, ∀ j < N, (⟪X i, X j⟫_ℝ = 0 ↔ o i j = true)) (hp : Dir p (X st)) (hp0 : p ≠ 0) (h0 : ∀ v, x v ≠ 0)
    (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    (ha : ∀ v, Active x p v → (∃ i ∈ act, Dir (x v) (X i)) ∨ Lonely x p v) {m m' : E} (hm : TwoDir p m m') : Both x p m m' := by
  obtain ⟨a0, h0'⟩ := List.exists_mem_of_ne_nil _ M.ne
  obtain ⟨lst, -, lh⟩ := (T.good a0 h0').lt
  have hh : ∀ k ∈ hor, ⟪X k, p⟫_ℝ = 0 := fun k hk =>
    ((Dir.refl _).inner hp).2 ((ho k (lh k hk) st lst).2 ((T.good a0 h0').horiz k hk))
  have off : ∀ i ∈ act, ∀ r : ℝ, X i ≠ r • p := by
    intro i hi r e
    obtain ⟨u, hu, hne⟩ := T.off i hi
    have hu := Finset.mem_range.1 hu
    have li := T.lt i hi
    have hr : r ≠ 0 := by rintro rfl; exact hX i li (by rw [e, zero_smul])
    have d : Dir (X i) (X st) := Dir.trans ⟨r, hr, e⟩ hp
    apply hne
    rw [Bool.eq_iff_iff, ← ho i li u hu, ← ho st lst u hu]
    exact d.zero_iff _
  have side : ∀ i ∈ act, ∀ m : E, m ≠ 0 → ⟪m, p⟫_ℝ = 0 → ⟪m, X i⟫_ℝ = 0 → ∃ h ∈ hor, o h i = true ∧ Dir m (X h) := by
    intro i hi m hm mp e
    obtain ⟨h, hh', oh⟩ := T.side i hi
    exact ⟨h, hh', oh, dir_perp' hp0 (off i hi) hm (hX h (lh h hh')) e mp ((ho h (lh h hh') i (T.lt i hi)).2 oh) (hh h hh')⟩
  -- one colouring of the table and two directions that it leaves free
  let Av : E → Finset ℕ × Finset ℕ → Prop := fun m a => ∀ i ∈ a.1 ∪ a.2, ⟪m, X i⟫_ℝ ≠ 0
  have lt' : ∀ a ∈ cs, ∀ i ∈ a.1 ∪ a.2, i < N := fun a ha i hi => (Finset.mem_union.1 hi).elim
    (fun g => T.lt i (T.sub a ha g)) fun g => lh i ((T.good a ha).sub.2 g)
  have fin : ∀ a ∈ cs, Av m a → Av m' a → Both x p m m' := by
    intro a hac h1 h2
    have z := (T.good a hac).zero hX ho hp
    refine zeroV_both (S := X '' a.1) (K := X '' a.2) ⟨z.state, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ h0 hn ?_ hm ?_ ?_ ?_ ?_
    · rintro _ ⟨i, hi, rfl⟩; exact z.active i hi
    · rintro _ ⟨i, hi, rfl⟩; exact z.hor i hi
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hd; exact z.ss i hi j hj (by rintro rfl; exact hd (Dir.refl _))
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩; exact z.sk i hi j hj
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hd; exact z.kk i hi j hj (by rintro rfl; exact hd (Dir.refl _))
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩; exact z.blocked i hi j hj
    · intro u b d hb hd ub ud bd
      obtain ⟨i, hi, di⟩ := (ha b hb).resolve_right fun hl => hl d u hd bd (symm0 ub) (symm0 ud)
      obtain ⟨j, hj, dj⟩ := (ha d hd).resolve_right fun hl => hl b u hb (symm0 bd) (symm0 ud) (symm0 ub)
      have li := T.lt i hi; have lj := T.lt j hj
      rcases T.cover a hac i hi j hj ((ho i li j lj).1 ((di.inner dj).1 bd)) with g | g | ⟨k, hk, k1, k2⟩ | no
      · exact ⟨b, by simp, _, Or.inl ⟨i, g, rfl⟩, di⟩
      · exact ⟨d, by simp, _, Or.inl ⟨j, g, rfl⟩, dj⟩
      · have lk := lt' a hac k hk
        refine ⟨u, by simp, X k, (Finset.mem_union.1 hk).imp (fun g => ⟨k, g, rfl⟩) fun g => ⟨k, g, rfl⟩, ?_⟩
        exact dir_perp (h0 b) (h0 d) bd (h0 u) (hX k lk) ub ud (symm0 ((di.zero_iff _).2 (symm0 ((ho k lk i li).2 k1))))
          (symm0 ((dj.zero_iff _).2 (symm0 ((ho k lk j lj).2 k2))))
      · exfalso
        have ui : ⟪x u, X i⟫_ℝ = 0 := ((Dir.refl _).inner di).1 ub
        have uj : ⟪x u, X j⟫_ℝ = 0 := ((Dir.refl _).inner dj).1 ud
        have con : ∀ k ∈ act ∪ hor, k < N → Dir (x u) (X k) → False := by
          intro k hk lk dk
          have := no k hk ((ho k lk i li).1 ((dk.zero_iff _).1 ui))
          rw [(ho k lk j lj).1 ((dk.zero_iff _).1 uj)] at this; exact absurd this (by decide)
        by_cases up : ⟪x u, p⟫_ℝ = 0
        · obtain ⟨h, hh', -, dh⟩ := side i hi _ (h0 u) up ui
          exact con h (Finset.mem_union_right _ hh') (lh h hh') dh
        · have hu : Active x p u := by
            refine ⟨up, fun r e => ?_⟩
            rw [e, real_inner_smul_left] at ub
            rcases mul_eq_zero.1 ub with hr | hr
            · exact h0 u (by rw [e, hr, zero_smul])
            · exact hb.1 (symm0 hr)
          rcases ha u hu with ⟨k, hk, dk⟩ | hl
          · exact con k (Finset.mem_union_left _ hk) (T.lt k hk) dk
          · exact hl b d hb ub ud bd
    · rintro _ ⟨i, hi, rfl⟩; exact z.ne i hi
    all_goals rintro _ ⟨i, hi, rfl⟩
    exacts [h1 i (Finset.mem_union_left _ hi), h2 i (Finset.mem_union_left _ hi), h1 i (Finset.mem_union_right _ hi),
      h2 i (Finset.mem_union_right _ hi)]
  have hav : ∀ {m j}, j ∈ hor → Dir m (X j) → ∀ {a}, a ∈ cs → av o j a → Av m a := by
    intro m j hj dj a hac h i hi e
    have := (ho j (lh j hj) i (lt' a hac i hi)).1 ((dj.zero_iff _).1 e)
    rw [h i hi] at this; exact absurd this (by decide)
  have perp1 : ∀ {m k l}, m ≠ 0 → ⟪m, p⟫_ℝ = 0 → k ∈ hor → l ∈ hor → ⟪m, X k⟫_ℝ = 0 → ⟪m, X l⟫_ℝ = 0 → l = k := by
    intro m k l hm mp hk hl e1 e2
    by_contra hne
    obtain ⟨u, hu, ne⟩ := T.apart l hl k hk hne
    have hu := Finset.mem_range.1 hu
    have d : Dir (X l) (X k) := dir_perp hm hp0 mp (hX l (lh l hl)) (hX k (lh k hk)) (symm0 e2) (hh l hl) (symm0 e1) (hh k hk)
    apply ne
    rw [Bool.eq_iff_iff, ← ho l (lh l hl) u hu, ← ho k (lh k hk) u hu]; exact d.zero_iff _
  have hpv : ∀ {m k}, m ≠ 0 → ⟪m, p⟫_ℝ = 0 → k ∈ hor → ⟪m, X k⟫_ℝ = 0 → ∀ {a}, a ∈ cs → pv o hor k a → Av m a := by
    intro m k hm mp hk e a hac h i hi ei
    rcases Finset.mem_union.1 hi with g | g
    · obtain ⟨q, hq, oq, dq⟩ := side i (T.sub a hac g) m hm mp ei
      have := (ho q (lh q hq) k (lh k hk)).1 ((dq.zero_iff _).1 e)
      rw [h.2 i g q hq oq] at this; exact absurd this (by decide)
    · exact h.1 (perp1 hm mp hk ((T.good a hac).sub.2 g) e ei ▸ g)
  have hfree : ∀ {m}, m ≠ 0 → ⟪m, p⟫_ℝ = 0 → (∀ j ∈ hor, ¬Dir m (X j)) → (∀ k ∈ hor, ⟪m, X k⟫_ℝ ≠ 0) → ∀ {a}, a ∈ cs →
      Av m a := by
    intro m hm mp f1 f2 a hac i hi ei
    rcases Finset.mem_union.1 hi with g | g
    · obtain ⟨q, hq, -, dq⟩ := side i (T.sub a hac g) m hm mp ei; exact f1 q hq dq
    · exact f2 i ((T.good a hac).sub.2 g) ei
  have kind : ∀ m : E, (∃ j ∈ hor, Dir m (X j)) ∨ (∃ k ∈ hor, ⟪m, X k⟫_ℝ = 0) ∨
      ((∀ j ∈ hor, ¬Dir m (X j)) ∧ ∀ k ∈ hor, ⟪m, X k⟫_ℝ ≠ 0) := by
    intro m
    by_cases h1 : ∃ j ∈ hor, Dir m (X j)
    · exact Or.inl h1
    by_cases h2 : ∃ k ∈ hor, ⟪m, X k⟫_ℝ = 0
    · exact Or.inr (Or.inl h2)
    push Not at h1 h2
    exact Or.inr (Or.inr ⟨h1, h2⟩)
  -- `X j ∥ m`, `X k ⟂ m'`: then `j ≠ k`
  rcases kind m with ⟨j, hj, dj⟩ | ⟨j, hj, ej⟩ | ⟨f1, f2⟩ <;> rcases kind m' with ⟨k, hk, dk⟩ | ⟨k, hk, ek⟩ | ⟨g1, g2⟩
  · obtain ⟨a, hac, a1, a2⟩ := M.aa j hj k hk (by rintro rfl; exact hm.lines (dj.trans dk.symm)) (by
      rw [← Bool.not_eq_true, ← ho j (lh j hj) k (lh k hk), ← dj.inner dk]; exact hm.apart)
    exact fin a hac (hav hj dj hac a1) (hav hk dk hac a2)
  · obtain ⟨a, hac, a1, a2⟩ := M.ap j hj k hk (by rintro rfl; exact hm.apart ((dj.zero_iff _).2 (symm0 ek)))
    exact fin a hac (hav hj dj hac a1) (hpv hm.right_ne hm.right hk ek hac a2)
  · obtain ⟨a, hac, a1⟩ := M.a j hj
    exact fin a hac (hav hj dj hac a1) (hfree hm.right_ne hm.right g1 g2 hac)
  · obtain ⟨a, hac, a1, a2⟩ := M.ap k hk j hj (by rintro rfl; exact hm.apart (symm0 ((dk.zero_iff _).2 (symm0 ej))))
    exact fin a hac (hpv hm.left_ne hm.left hj ej hac a2) (hav hk dk hac a1)
  · obtain ⟨a, hac, a1, a2⟩ := M.pp j hj k hk (by
        rintro rfl
        exact hm.lines (dir_perp (hX j (lh j hj)) hp0 (hh j hj) hm.left_ne hm.right_ne ej hm.left ek hm.right)) (by
      rw [← Bool.not_eq_true, ← ho j (lh j hj) k (lh k hk)]
      intro e
      have d : Dir m (X k) := dir_perp (hX j (lh j hj)) hp0 (hh j hj) hm.left_ne (hX k (lh k hk)) ej hm.left (symm0 e) (hh k hk)
      exact hm.apart ((d.zero_iff _).2 (symm0 ek)))
    exact fin a hac (hpv hm.left_ne hm.left hj ej hac a1) (hpv hm.right_ne hm.right hk ek hac a2)
  · obtain ⟨a, hac, a1⟩ := M.p j hj
    exact fin a hac (hpv hm.left_ne hm.left hj ej hac a1) (hfree hm.right_ne hm.right g1 g2 hac)
  · obtain ⟨a, hac, a1⟩ := M.a k hk
    exact fin a hac (hfree hm.left_ne hm.left f1 f2 hac) (hav hk dk hac a1)
  · obtain ⟨a, hac, a1⟩ := M.p k hk
    exact fin a hac (hfree hm.left_ne hm.left f1 f2 hac) (hpv hm.right_ne hm.right hk ek hac a1)
  · exact fin a0 h0' (hfree hm.left_ne hm.left f1 f2 h0') (hfree hm.right_ne hm.right g1 g2 h0')

/-- Colourings of the graph with sixteen rays and the ray with the label `z` (`num/six.py`). -/
def covX : ℕ → List (Finset ℕ × Finset ℕ)
  | 22 => [({0, 3, 7, 9, 12, 22}, {18}),
    ({3, 4, 10, 13, 15}, {16, 19, 20}),
    ({0, 5, 9, 11, 15}, {17, 19}),
    ({0, 7, 11, 13, 22}, {17, 18, 20}),
    ({4, 6, 8, 12, 14, 22}, {16, 17}),
    ({0, 3, 12, 14, 22}, {18, 19, 20}),
    ({1, 2, 6, 8, 12, 14}, {18}),
    ({2, 6, 8, 12, 14, 22}, {16, 18})]
  | 29 => [({0, 3, 7, 9, 12, 29}, {18}),
    ({0, 5, 11, 14}, {17, 19, 20, 25}),
    ({3, 4, 7, 10, 13}, {16, 20}),
    ({4, 8, 10, 13, 15}, {16, 17, 19}),
    ({2, 6, 8, 12, 14}, {16, 18, 25}),
    ({0, 7, 11, 13}, {17, 18, 20, 25}),
    ({0, 3, 9, 12, 15, 29}, {18, 19})]
  | 30 => [({0, 5, 7, 9, 11}, {17}),
    ({0, 3, 12, 14}, {18, 19, 20, 26}),
    ({2, 6, 11, 13, 15}, {16, 18, 20}),
    ({4, 8, 10, 13, 15}, {16, 17, 19, 26}),
    ({2, 5, 8, 10, 14, 30}, {16, 19}),
    ({0, 3, 7, 9, 12}, {18, 26}),
    ({0, 5, 11, 14}, {17, 19, 20}),
    ({0, 7, 11, 13}, {17, 18, 20})]
  | 31 => [({0, 3, 7, 9, 12}, {18}),
    ({0, 5, 11, 14}, {17, 19, 20, 23}),
    ({3, 4, 7, 10, 13}, {16, 20, 23}),
    ({4, 8, 10, 13, 15, 31}, {16, 17, 19}),
    ({2, 8, 10, 13, 15}, {16, 18, 19, 23}),
    ({0, 7, 11, 13, 31}, {17, 18, 20}),
    ({2, 5, 6, 9, 11, 15, 31}, {16})]
  | 32 => [({0, 3, 7, 9, 12, 32}, {18}),
    ({0, 5, 11, 14}, {17, 19, 20, 27}),
    ({3, 4, 7, 10, 13}, {16, 20}),
    ({4, 8, 10, 13, 15}, {16, 17, 19}),
    ({2, 6, 8, 12, 14}, {16, 18, 27}),
    ({0, 7, 11, 13}, {17, 18, 20}),
    ({0, 3, 9, 12, 15}, {18, 19, 27})]
  | 33 => [({0, 3, 7, 9, 12, 33}, {18}),
    ({0, 5, 11, 14}, {17, 19, 20}),
    ({3, 4, 7, 10, 13}, {16, 20, 28}),
    ({2, 8, 10, 13, 15}, {16, 18, 19, 28}),
    ({4, 6, 8, 12, 14}, {16, 17}),
    ({0, 7, 11, 13}, {17, 18, 20, 28}),
    ({0, 3, 7, 9, 12}, {18, 28})]
  | 34 => [({0, 3, 7, 9, 12}, {18, 24}),
    ({0, 5, 11, 14, 34}, {17, 19, 20}),
    ({3, 4, 7, 10, 13, 34}, {16, 20}),
    ({2, 5, 8, 10, 14}, {16, 19, 24}),
    ({0, 7, 11, 13}, {17, 18, 20, 24}),
    ({2, 8, 10, 13, 15}, {16, 18, 19}),
    ({4, 6, 8, 12, 14}, {16, 17, 24})]
  | _ => [({0, 3, 7, 9, 12}, {18}),
    ({0, 5, 11, 14}, {17, 19, 20}),
    ({3, 4, 7, 10, 13}, {16, 20}),
    ({4, 8, 10, 13, 15}, {16, 17, 19}),
    ({0, 7, 11, 13}, {17, 18, 20}),
    ({2, 6, 8, 12, 14}, {16, 18}),
    ({0, 3, 9, 12, 15}, {18, 19})]

theorem tabX : ∀ z ∈ newX, Tab (bit rowsX) 36 21 (actX z) horX (covX z) := by
  intro z hz
  refine ⟨fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> (revert a; revert z; decide +kernel)
  all_goals (revert z; decide +kernel)
theorem meetsX : ∀ z ∈ newX, Meets (bit rowsX) horX (covX z) := by
  intro z hz
  constructor <;> (revert z; decide +kernel)
theorem tab0 : Tab (bit rowsX) 36 21 (Finset.range 16) horX (covX 0) := by
  refine ⟨fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> (revert a; decide +kernel)
  all_goals decide +kernel
theorem meets0 : Meets (bit rowsX) horX (covX 0) := by constructor <;> decide +kernel

/-- **The graph with sixteen rays and at most one active ray more: no exceptional pair.**  (The position of the new ray:
after `ForcedOne.sixteen_prescribe2`.) -/
theorem sixteen_both (h0 : ∀ v, x v ≠ 0) (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    {l : ℕ → V} (hP : Placement16 (fun i => x (l i)) p)
    (hact : ∀ i ∈ Finset.range 16, ⟪x (l i), p⟫_ℝ ≠ 0) (w : V)
    (hl : ∀ v, Active x p v → v ≠ w → ∃ i ∈ Finset.range 16, v = l i) {m1 m2 : E} (hm : TwoDir p m1 m2) : Both x p m1 m2 := by
  classical
  obtain ⟨e, m, hG, hp, d⟩ := hP.rigid hact
  have hp' : p = gx e 21 := by rw [hp, gx_old e (by norm_num)]
  have d' : ∀ i ∈ Finset.range 16, Dir (x (l i)) (gx e i) := fun i hi => by
    rw [gx_old e (by have := Finset.mem_range.1 hi; omega)]; exact d i hi
  have lt16 : ∀ i ∈ Finset.range 16, i < 36 := fun i hi => by have := Finset.mem_range.1 hi; omega
  have ex : ∀ v, Active x p v → v ≠ w → ∃ i ∈ Finset.range 16, Dir (x v) (gx e i) := by
    intro v hv hvw
    obtain ⟨i, hi, rfl⟩ := hl v hv hvw
    exact ⟨i, hi, d' i hi⟩
  have hz : ∀ i < 36, gx e i ≠ 0 := fun i hi => gx_ne hG hi
  have ho : ∀ i < 36, ∀ j < 36, (⟪gx e i, gx e j⟫_ℝ = 0 ↔ bit rowsX i j = true) :=
    fun i hi j hj => gx_zero hG hi hj
  have hdp : Dir p (gx e 21) := by rw [hp']; exact Dir.refl _
  -- the new ray has a label, or is not active, or lies in no base with an active ray
  have key : Active x p w → (∃ k ∈ Finset.range 16 ∪ newX, Dir (x w) (gx e k)) ∨ Lonely x p w := by
    intro hw
    by_contra hno
    push Not at hno
    obtain ⟨hno, hlon⟩ := hno
    simp only [Lonely, not_forall] at hlon
    obtain ⟨b, c, hb, wb, wc, bc, -⟩ := hlon
    have hbw : b ≠ w := by rintro rfl; exact h0 _ (inner_self_eq_zero.1 wb)
    obtain ⟨i, hi, di⟩ := ex b hb hbw
    have wb' : ⟪x w, gx e i⟫_ℝ = 0 := ((Dir.refl _).inner di).1 wb
    by_cases hc : ⟪x c, p⟫_ℝ = 0
    · obtain ⟨h, hh, k, hk, o1, o2, o3⟩ := partner_fact i hi
      obtain ⟨lh, oh⟩ := horX_fact h hh
      have lk : k < 36 := by
        rcases Finset.mem_union.1 hk with hk | hk
        exacts [lt16 k hk, newX_lt k hk]
      have hph : ⟪gx e h, p⟫_ℝ = 0 := by rw [hp']; exact (ho h lh 21 (by norm_num)).2 oh
      have dc : Dir (x c) (gx e h) := dir_perp' hP.state (fun r e' => hb.2 r e') (h0 c)
        (hz h lh) (symm0 bc) hc ((Dir.refl _).inner di |>.2 ((ho h lh i (lt16 i hi)).2 o1)) hph
      refine hno k hk (dir_perp (a := gx e i) (b := gx e h) (hz i (lt16 i hi)) (hz h lh)
        (symm0 ((ho h lh i (lt16 i hi)).2 o1)) (h0 w) (hz k lk) wb' (((Dir.refl _).inner dc).1 wc)
        ((ho k lk i (lt16 i hi)).2 o2) ((ho k lk h lh).2 o3))
    · have hcact : Active x p c := by
        refine ⟨hc, fun r e' => ?_⟩
        rw [e', real_inner_smul_right] at bc
        rcases mul_eq_zero.1 bc with hr | hr
        · exact h0 c (by rw [e', hr, zero_smul])
        · exact hb.1 hr
      have hcw : c ≠ w := by rintro rfl; exact h0 _ (inner_self_eq_zero.1 wc)
      obtain ⟨j, hj, dj⟩ := ex c hcact hcw
      obtain ⟨k, hk, o1, o2⟩ := third_fact i hi j hj ((ho i (lt16 i hi) j (lt16 j hj)).1
        ((di.inner dj).1 bc))
      have lk : k < 36 := by
        simp only [Finset.mem_union, Finset.mem_singleton] at hk
        rcases hk with (hk | rfl) | hk
        exacts [lt16 k hk, by norm_num, (horX_fact k hk).1]
      have dk : Dir (x w) (gx e k) := dir_perp (hz i (lt16 i hi)) (hz j (lt16 j hj))
        ((di.inner dj).1 bc) (h0 w) (hz k lk) wb' (((Dir.refl _).inner dj).1 wc)
        ((ho k lk i (lt16 i hi)).2 o1) ((ho k lk j (lt16 j hj)).2 o2)
      simp only [Finset.mem_union, Finset.mem_singleton] at hk
      rcases hk with (hk | rfl) | hk
      · exact hno k (Finset.mem_union_left _ hk) dk
      · exact hno 22 (by decide) dk
      · refine hw.1 ((dk.inner hdp).2 ((ho k lk 21 (by norm_num)).2 (horX_fact k hk).2))
  by_cases hz' : ∃ k ∈ newX, Dir (x w) (gx e k)
  · obtain ⟨k, hk, dk⟩ := hz'
    refine table_both (tabX k hk) (meetsX k hk) hz ho hdp hP.state h0 hn (fun v hv => Or.inl ?_) hm
    by_cases hvw : v = w
    · subst hvw; exact ⟨k, Finset.mem_insert_self _ _, dk⟩
    · obtain ⟨i, hi, di⟩ := ex v hv hvw
      exact ⟨i, Finset.mem_insert_of_mem hi, di⟩
  · refine table_both tab0 meets0 hz ho hdp hP.state h0 hn (fun v hv => ?_) hm
    by_cases hvw : v = w
    · subst hvw
      rcases key hv with ⟨k, hk, dk⟩ | h
      · rcases Finset.mem_union.1 hk with hk | hk
        · exact Or.inl ⟨k, hk, dk⟩
        · exact absurd ⟨k, hk, dk⟩ hz'
      · exact Or.inr h
    · exact Or.inl (ex v hv hvw)

end OnePair
