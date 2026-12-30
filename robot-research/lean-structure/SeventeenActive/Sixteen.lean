import SeventeenActive.Rigidity
import SeventeenActive.Fifteen
import FifteenActive.Price

/-! # Sixteen active rays: the colourings of the second graph, and both cases together -/

open scoped InnerProductSpace
open TriangleRules FifteenActive BowTies

namespace SeventeenActive

variable {V : Type} {x : V → E} {p : E}

/-! ### The graph with sixteen rays: state at 0 -/

theorem goodG : Good (bit rowsG) 25 21 (Finset.range 16) {16, 17, 18, 19, 20, 23, 24}
    {0, 3, 9, 12, 15} {18, 19} := by
  constructor <;> decide +kernel

/-- **The second colouring for the graph with sixteen rays**: if the active rays are a placement of
it, there is a colouring (with the state at 0), however many further rays are at a right angle to the
state. -/
theorem sixteen_colouring (h0 : ∀ v, x v ≠ 0) (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    {l : ℕ → V} (hP : Placement16 (fun i => x (l i)) p)
    (hact : ∀ i ∈ Finset.range 16, ⟪x (l i), p⟫_ℝ ≠ 0)
    (hl : ∀ v, Active x p v → ∃ i ∈ Finset.range 16, v = l i) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧
      ∀ t ∈ bases x, ∃ a ∈ t, a ∈ c := by
  obtain ⟨e, m, hG, hp, d⟩ := hP.rigid hact
  have z : Zero (gr e) p (Finset.range 16) {0, 3, 9, 12, 15} {18, 19} :=
    goodG.zero (fun i hi => gr_ne hG hi) (fun i hi j hj => gr_zero hG hi hj)
      (by rw [hp]; exact Dir.refl _)
  refine z.colouring h0 hn fun v hv => Or.inl ?_
  obtain ⟨i, hi, rfl⟩ := hl v hv
  exact ⟨i, hi, d i hi⟩

/-! ### The graph with sixteen rays: state at 1 -/

/-- Choices on the sixteen rays that miss only the pair with the third ray `16 + k`. -/
def oneG : ℕ → Finset ℕ
  | 16 => {2, 5, 6, 9, 11, 15}
  | 17 => {1, 4, 7, 8, 10, 13}
  | 18 => {1, 2, 7, 8, 10, 13}
  | 19 => {1, 2, 5, 8, 10, 14}
  | _ => {1, 3, 4, 7, 10, 13}

theorem oneG_fact : ∀ k ∈ Finset.Icc 16 20, oneG k ⊆ Finset.range 16 ∧
    (∀ i ∈ oneG k, ∀ j ∈ oneG k, i ≠ j → bit rowsG i j = false) ∧
    ∀ i ∈ Finset.range 16, ∀ j ∈ Finset.range 16, bit rowsG i j = true → i ∈ oneG k ∨ j ∈ oneG k ∨
      (∃ m ∈ oneG k, bit rowsG m i = true ∧ bit rowsG m j = true) ∨
      (bit rowsG k i = true ∧ bit rowsG k j = true) := by decide +kernel

theorem side_fact : ∀ k ∈ Finset.Icc 16 20, bit rowsG k 21 = true ∧
    ∀ m ∈ Finset.Icc 16 20, k ≠ m → ∃ u ∈ Finset.range 25, bit rowsG k u ≠ bit rowsG m u := by
  decide +kernel

/-- **Five side rays.**  If `v` is forced to 0 and its active rays are a placement of the graph with
sixteen rays, the third rays of all five pairs are present. -/
theorem five_sides {Y : Type} [Fintype Y] {y : Y → E} {v : Y} (hy : IsRays y) (hf : Forced y v)
    {l : ℕ → Y} (hP : Placement16 (fun i => y (l i)) (y v))
    (hact : ∀ i ∈ Finset.range 16, ⟪y (l i), y v⟫_ℝ ≠ 0)
    (hl : ∀ w, Active y (y v) w → ∃ i ∈ Finset.range 16, w = l i) : 5 ≤ (sides y v).card := by
  classical
  obtain ⟨e, m, hG, hp, d⟩ := hP.rigid hact
  have lt : ∀ k ∈ Finset.Icc 16 20, k < 25 := fun k hk => by
    have := Finset.mem_Icc.1 hk; omega
  have side : ∀ k ∈ Finset.Icc 16 20, ∃ w, Dir (y w) (gr e k) := by
    intro k hk
    by_contra hno
    push Not at hno
    obtain ⟨f1, f2, f3⟩ := oneG_fact k hk
    have lr : ∀ i ∈ Finset.range 16, i < 25 := fun i hi => by
      have := Finset.mem_range.1 hi; omega
    have z : ∀ i < 25, ∀ j < 25, bit rowsG i j = true → ⟪gr e i, gr e j⟫_ℝ = 0 :=
      fun i hi j hj => (gr_zero hG hi hj).2
    obtain ⟨c, c1, c2, c3⟩ := one_colouring (x := y) (p := y v) (X := gr e) (act := Finset.range 16)
      (C := oneG k) (k := k) (hy.ne_zero v) f1
      (fun i hi h => hact i hi (((d i hi).inner (Dir.refl _)).2 h))
      (fun i hi j hj hij h => by
        rw [gr_zero hG (lr i (f1 hi)) (lr j (f1 hj)), f2 i hi j hj hij] at h
        exact absurd h (by decide))
      (fun i hi j hj h => by
        rcases f3 i hi j hj ((gr_zero hG (lr i hi) (lr j hj)).1 h) with h | h | ⟨m, hm, h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · have lm := lr m (f1 hm)
          exact Or.inr (Or.inr (Or.inl ⟨m, hm, z m lm i (lr i hi) h1, z m lm j (lr j hj) h2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨z k (lt k hk) i (lr i hi) h1, z k (lt k hk) j (lr j hj) h2⟩)))
      (gr_ne hG (lt k hk)) hy.ne_zero hy.not_parallel
      (fun w hw => by obtain ⟨i, hi, rfl⟩ := hl w hw; exact ⟨i, hi, d i hi⟩) hno
    exact hf c (isColouring_of hy c2 c3) (c1 v (Dir.refl _))
  have : Nonempty Y := ⟨v⟩
  choose! f hf' using side
  have hinj : Set.InjOn f (Finset.Icc 16 20 : Finset ℕ) := by
    intro a ha b hb hab
    by_contra hne
    obtain ⟨u, hu, h⟩ := (side_fact a ha).2 b hb hne
    apply h
    have hu := Finset.mem_range.1 hu
    rw [Bool.eq_iff_iff, ← gr_zero hG (lt a ha) hu, ← gr_zero hG (lt b hb) hu,
      ← (hf' a ha).zero_iff, hab, (hf' b hb).zero_iff]
  calc 5 = (Finset.Icc 16 20).card := by decide
    _ = ((Finset.Icc 16 20).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card fun w hw => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hw
      have h1 : ⟪y (f k), y v⟫_ℝ = 0 := by
        rw [(hf' k hk).zero_iff, hp]
        exact (gr_zero hG (lt k hk) (by norm_num)).2 (side_fact k hk).1
      simp only [sides, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun e => hy.ne_zero v (inner_self_eq_zero.1 (by rwa [e] at h1)), h1⟩

/-! ### The two cases at sixteen -/

/-- The orthogonal triples among the active rays are contexts of the active proof. -/
theorem bases_active {W : Type} {y : W → E} {C : Set (Finset W)}
    (hC : bases y ⊆ C) :
    bases (fun w : {w // Active y p w} => y w.1) ⊆ activeContexts y p C := by
  classical
  rintro t ⟨h3, ho⟩
  refine ⟨t.map (Function.Embedding.subtype _), hC ⟨by rw [Finset.card_map, h3], ?_⟩, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
    exact ho a' ha' b' hb' fun e => hab (by rw [e])
  · intro w hw r e
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hw
    exact a.2.2 r e
  · intro w; simpa using fun _ => w.2

/-- Sixteen active rays: one can be left out, and the rest is a placement of the example, or all are a
placement of the second graph. -/
theorem two_cases (h : Enumeration) (h16 : OnlyOne16) {W : Type} [Fintype W] {y : W → E}
    {C : Set (Finset W)} (hg : IsGHZ y p C) (ha : ∀ w, Active y p w) (hc : Fintype.card W = 16)
    (hC : bases y ⊆ C) :
    (∃ w, IsGHZ (fun u : {u // u ≠ w} => y u.1) p (without C w) ∧ ∃ l : ℕ → W,
      Placement (fun i => y (l i)) p ∧ ∀ v, v ≠ w → ∃ i ∈ actives, v = l i) ∨
    ∃ l : ℕ → W, Placement16 (fun i => y (l i)) p ∧ ∀ v, ∃ i ∈ Finset.range 16, v = l i := by
  classical
  by_cases hm : ∃ w, IsGHZ (fun u : {u // u ≠ w} => y u.1) p (without C w)
  · obtain ⟨w, hw⟩ := hm
    obtain ⟨l, hl, hP⟩ := h.2 _ _ _ _ hw (fun u => ha u.1) (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hc])
    refine Or.inl ⟨w, hw, fun i => (l i).1, hP, fun v hv => ?_⟩
    obtain ⟨i, hi, e⟩ := hl.surjOn (Set.mem_univ ⟨v, hv⟩)
    exact ⟨i, hi, (congrArg Subtype.val e).symm⟩
  · push Not at hm
    obtain ⟨l, hl, hP⟩ := h16 W y p C hg ha hc hC hm
    refine Or.inr ⟨l, hP, fun v => ?_⟩
    obtain ⟨i, hi, e⟩ := hl.surjOn (Set.mem_univ v)
    exact ⟨i, by simpa using hi, e.symm⟩

end SeventeenActive
