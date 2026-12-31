import OneSide.Basic
import SeventeenActive.Main

/-! # The fifteen active rays: which horizontal 1s extend

The coordinates and the table of right angles (`cl`, `rowsC`) are those of `SeventeenActive`: labels 0 to 19 as in
`FifteenActive` (8, 10, 15, 18 horizontal, 19 the state), 20 the third ray of the right angle 3-17, and 37, 40, 41, 46
the horizontal mates of 8, 10, 15, 18.  No interval test. -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut FifteenActive SeventeenActive

namespace OneSide

/-- The table of right angles. -/
def o (i j : ℕ) : Bool := bit rowsC i j

/-- The four horizontal labels and their mates. -/
def labM : Finset ℕ := {8, 10, 15, 18, 37, 40, 41, 46}

/-- The active labels `I` fill the fifteen when the horizontal labels `T` are the 1s. -/
structure Sol (T I : Finset ℕ) : Prop where
  sub : I ⊆ actives
  indep : ∀ i ∈ I, ∀ j ∈ I, o i j = false
  tri : ∀ i ∈ actives, ∀ j ∈ actives, o i j = true → ∀ k ∈ actives, o j k = true → o i k = true → i ∈ I ∨ j ∈ I ∨ k ∈ I
  pair : ∀ k ∈ hors, k ∉ T → ∀ i ∈ actives, o k i = true → ∀ j ∈ actives, o k j = true → o i j = true → i ∈ I ∨ j ∈ I
  free : ∀ k ∈ T, ∀ i ∈ I, o k i = false

theorem table1 : ∀ i ∈ actives, ∀ j ∈ actives, o i j = true → (∃ k ∈ actives, o k i = true ∧ o k j = true) ∨
    (∃ k ∈ hors, o k i = true ∧ o k j = true) ∨ i = 3 ∧ j = 17 ∨ i = 17 ∧ j = 3 := by decide +kernel
theorem table2 : o 20 3 = true ∧ o 20 17 = true ∧ o 20 19 = false ∧ (∀ i ∈ actives, o 20 i = true → i = 3 ∨ i = 6 ∨ i = 17) ∧
    ∀ m ∈ labM, o 20 m = false := by decide +kernel
theorem table3 : ∀ m ∈ labM, ∀ i ∈ actives, o m i = true → ∃ j ∈ actives, o m j = true ∧ o i j = true := by
  decide +kernel
theorem table4 : ∀ k ∈ hors, o k 19 = true ∧ ∀ j ∈ hors, o k j = false := by decide +kernel

variable {V : Type} {x : V → E} {v : V}

/-- The set `A` of active rays is the fifteen, placed by `L`, and at most one more ray. -/
structure IsFifteen (x : V → E) (v : V) (A : Set V) (L : E ≃ₗᵢ[ℝ] E) (l : ℕ → V) : Prop where
  rays : IsRays x
  sub : A ⊆ active x v
  state : Dir (x v) (L (cl 19))
  mem : ∀ i ∈ actives, l i ∈ A
  dir : ∀ i ∈ actives, Dir (x (l i)) (L (cl i))
  one : ∀ w ∈ A, ∀ w' ∈ A, (∀ i ∈ actives, w ≠ l i) → (∀ i ∈ actives, w' ≠ l i) → w = w'

theorem act_lt {i : ℕ} (h : i ∈ actives) : i < 53 := by have := actives_lt h; omega
theorem labM_lt {i : ℕ} (h : i ∈ labM) : i < 53 := by revert i; decide

theorem orth_iff {L : E ≃ₗᵢ[ℝ] E} {a b : V} {i j : ℕ} (hi : i < 53) (hj : j < 53) (ha : Dir (x a) (L (cl i)))
    (hb : Dir (x b) (L (cl j))) : Orth x a b ↔ o i j = true := by
  rw [Orth, ha.inner hb, L.inner_map_map, cl_zero hi hj]; rfl

/-- A ray at right angles to two rays with labels `i`, `j` at a right angle is on the line of a label `k` that is, too. -/
theorem third_dir (hx : IsRays x) {L : E ≃ₗᵢ[ℝ] E} {a b h : V} {i j k : ℕ} (hi : i < 53) (hj : j < 53) (hk : k < 53)
    (ha : Dir (x a) (L (cl i))) (hb : Dir (x b) (L (cl j))) (ab : Orth x a b) (ki : o k i = true) (kj : o k j = true)
    (h1 : Orth x h a) (h2 : Orth x h b) : Dir (x h) (L (cl k)) := by
  have z : ∀ {a : V} {i}, i < 53 → Dir (x a) (L (cl i)) → o k i = true → ⟪L (cl k), x a⟫_ℝ = 0 := by
    intro a i hi ha e
    rw [(Dir.refl _).inner ha, L.inner_map_map]; exact (cl_zero hk hi).2 e
  exact dir_perp (hx.ne_zero a) (hx.ne_zero b) ab (hx.ne_zero h) ((map_ne_zero_iff L L.injective).2 (cl_ne hk)) h1 h2
    (z hi ha ki) (z hj hb kj)

/-- **Filling the fifteen.**  `S`: horizontal 1s; those with a label in `T` are there; no right angle with `I`. -/
theorem IsFifteen.extends {A : Set V} {L : E ≃ₗᵢ[ℝ] E} {l : ℕ → V} (F : IsFifteen x v A L l) {T I : Finset ℕ}
    (hs : Sol T I) {S : Set V} (hT : ∀ k ∈ T, ∀ h, Orth x v h → Dir (x h) (L (cl k)) → h ∈ S)
    (hS : ∀ h ∈ S, Orth x v h ∧ ∀ i ∈ I, ¬Orth x (l i) h)
    (hw : (∃ w ∈ A, ∀ i ∈ actives, w ≠ l i) → (3 ∈ I ∨ 17 ∈ I ∨ 6 ∉ I) ∧
      ∀ h, Orth x v h → ∃ m ∈ labM, Dir (x h) (L (cl m))) :
    Extends x v A S := by
  classical
  have hx := F.rays
  have ol : ∀ {i j}, i ∈ actives → j ∈ actives → (Orth x (l i) (l j) ↔ o i j = true) := fun hi hj =>
    orth_iff (act_lt hi) (act_lt hj) (F.dir _ hi) (F.dir _ hj)
  have hork : ∀ {k}, k ∈ hors → k < 53 := fun h => by have := hors_lt h; omega
  -- a pair of labels completed by a horizontal ray
  have lp : ∀ {i j h}, i ∈ actives → j ∈ actives → Orth x (l i) (l j) → Orth x v h → Orth x (l i) h →
      Orth x (l j) h → ∃ k ∈ hors, o k i = true ∧ o k j = true ∧ Dir (x h) (L (cl k)) := by
    intro i j h hi hj ij vh ih jh
    have key : ∀ k < 53, o k i = true → o k j = true → Dir (x h) (L (cl k)) := fun k hk k1 k2 =>
      third_dir hx (act_lt hi) (act_lt hj) hk (F.dir _ hi) (F.dir _ hj) ij k1 k2 (orth_symm ih) (orth_symm jh)
    have no20 : ∀ {i j}, o 20 i = true → o 20 j = true → (o 20 i = true → o 20 j = true → Dir (x h) (L (cl 20))) → False := by
      intro i j h1 h2 h3
      have := (orth_iff (by norm_num) (by norm_num) (h3 h1 h2) F.state).1 (orth_symm vh)
      rw [table2.2.2.1] at this; exact absurd this (by decide)
    rcases table1 i hi j hj ((ol hi hj).1 ij) with ⟨k, hk, k1, k2⟩ | ⟨k, hk, k1, k2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : h = l k := third_unique hx ij (orth_symm ih) (orth_symm jh) ((ol hk hi).2 k1) ((ol hk hj).2 k2)
      exact absurd vh (this ▸ (F.sub (F.mem k hk)).2)
    · exact ⟨k, hk, k1, k2, key k (hork hk) k1 k2⟩
    · exact (no20 table2.1 table2.2.1 (key 20 (by norm_num))).elim
    · exact (no20 table2.2.1 table2.1 (key 20 (by norm_num))).elim
  -- the extra ray completes only 3-17
  have ew : ∀ {w i j}, w ∈ A → (∀ i ∈ actives, w ≠ l i) → i ∈ actives → j ∈ actives → Orth x (l i) (l j) →
      Orth x w (l i) → Orth x w (l j) → (i = 3 ∧ j = 17 ∨ i = 17 ∧ j = 3) ∧ Dir (x w) (L (cl 20)) := by
    intro w i j wA wn hi hj ij wi wj
    have key : ∀ k < 53, o k i = true → o k j = true → Dir (x w) (L (cl k)) := fun k hk k1 k2 =>
      third_dir hx (act_lt hi) (act_lt hj) hk (F.dir _ hi) (F.dir _ hj) ij k1 k2 wi wj
    rcases table1 i hi j hj ((ol hi hj).1 ij) with ⟨k, hk, k1, k2⟩ | ⟨k, hk, k1, k2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (third_unique hx ij wi wj ((ol hk hi).2 k1) ((ol hk hj).2 k2)) (wn k hk)
    · refine absurd (orth_symm ?_) (F.sub wA).2
      exact (orth_iff (hork hk) (by norm_num) (key k (hork hk) k1 k2) F.state).2 (table4 k hk).1
    · exact ⟨Or.inl ⟨rfl, rfl⟩, key 20 (by norm_num) table2.1 table2.2.1⟩
    · exact ⟨Or.inr ⟨rfl, rfl⟩, key 20 (by norm_num) table2.2.1 table2.1⟩
  have lab : ∀ a ∈ A, (∃ i ∈ actives, a = l i) ∨ ∀ i ∈ actives, a ≠ l i := fun a _ => by
    by_cases h : ∃ i ∈ actives, a = l i
    · exact Or.inl h
    · push Not at h; exact Or.inr h
  -- the chosen rays: `I`, and the ray 20 if neither 3 nor 17 is chosen
  let J : Set V := {a | (∃ i ∈ I, a = l i) ∨ a ∈ A ∧ (∀ i ∈ actives, a ≠ l i) ∧ Dir (x a) (L (cl 20)) ∧ 3 ∉ I ∧ 17 ∉ I}
  have wI : ∀ {w i}, w ∈ A → (∀ i ∈ actives, w ≠ l i) → Dir (x w) (L (cl 20)) → 3 ∉ I → 17 ∉ I → i ∈ I → ¬Orth x w (l i) := by
    intro w i wA wn hd h3 h17 hi h
    have h6 := ((hw ⟨w, wA, wn⟩).1.resolve_left h3).resolve_left h17
    rcases table2.2.2.2.1 i (hs.sub hi) ((orth_iff (by norm_num) (act_lt (hs.sub hi)) hd (F.dir i (hs.sub hi))).1 h) with
      rfl | rfl | rfl
    exacts [h3 hi, h6 hi, h17 hi]
  have inJ : ∀ {i}, i ∈ I → l i ∈ J := fun hi => Or.inl ⟨_, hi, rfl⟩
  have trw : ∀ {w i j}, w ∈ A → (∀ i ∈ actives, w ≠ l i) → i ∈ actives → j ∈ actives → Orth x (l i) (l j) →
      Orth x w (l i) → Orth x w (l j) → w ∈ J ∨ l i ∈ J ∨ l j ∈ J := by
    intro w i j wA wn hi hj ij wi wj
    obtain ⟨h, hd⟩ := ew wA wn hi hj ij wi wj
    by_cases h3 : 3 ∈ I
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inr (Or.inl (inJ h3)), Or.inr (Or.inr (inJ h3))]
    by_cases h17 : 17 ∈ I
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inr (Or.inr (inJ h17)), Or.inr (Or.inl (inJ h17))]
    exact Or.inl (Or.inr ⟨wA, wn, hd, h3, h17⟩)
  -- the extra ray is in no pair
  have nop : ∀ {w i h}, w ∈ A → (∀ i ∈ actives, w ≠ l i) → i ∈ actives → Orth x v h → Orth x w (l i) → Orth x w h →
      Orth x (l i) h → False := by
    intro w i h wA wn hi vh wi wh ih
    obtain ⟨m, hm, hd⟩ := (hw ⟨w, wA, wn⟩).2 h vh
    obtain ⟨j, hj, mj, ij⟩ := table3 m hm i hi ((orth_iff (labM_lt hm) (act_lt hi) hd (F.dir i hi)).1 (orth_symm ih))
    exact wn j hj (third_unique hx ih wi wh (orth_symm ((ol hi hj).2 ij))
      (orth_symm ((orth_iff (labM_lt hm) (act_lt hj) hd (F.dir j hj)).2 mj)))
  refine ⟨J, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a (⟨i, hi, rfl⟩ | h)
    exacts [F.mem i (hs.sub hi), h.1]
  · rintro a (⟨i, hi, rfl⟩ | ⟨ha, na, da, h3, h17⟩) b (⟨j, hj, rfl⟩ | ⟨hb, nb, db, k3, k17⟩) h
    · have := (ol (hs.sub hi) (hs.sub hj)).1 h
      rw [hs.indep i hi j hj] at this; exact absurd this (by decide)
    · exact wI hb nb db k3 k17 hi (orth_symm h)
    · exact wI ha na da h3 h17 hj h
    · exact orth_irr hx b (F.one a ha b hb na nb ▸ h)
  · rintro a (⟨i, hi, rfl⟩ | ⟨ha, na, da, -, -⟩) h hh
    · exact (hS h hh).2 i hi
    · intro k
      obtain ⟨m, hm, hd⟩ := (hw ⟨a, ha, na⟩).2 h (hS h hh).1
      have := (orth_iff (by norm_num) (labM_lt hm) da hd).1 k
      rw [table2.2.2.2.2 m hm] at this; exact absurd this (by decide)
  · intro a ha b hb c hc ab bc ac
    rcases lab a ha with ⟨i, hi, rfl⟩ | na
    · rcases lab b hb with ⟨j, hj, rfl⟩ | nb
      · rcases lab c hc with ⟨k, hk, rfl⟩ | nc
        · rcases hs.tri i hi j hj ((ol hi hj).1 ab) k hk ((ol hj hk).1 bc) ((ol hi hk).1 ac) with h | h | h
          exacts [Or.inl (inJ h), Or.inr (Or.inl (inJ h)), Or.inr (Or.inr (inJ h))]
        · rcases trw hc nc hi hj ab (orth_symm ac) (orth_symm bc) with h | h | h
          exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]
      · rcases lab c hc with ⟨k, hk, rfl⟩ | nc
        · rcases trw hb nb hi hk ac (orth_symm ab) bc with h | h | h
          exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
        · exact absurd (F.one b hb c hc nb nc ▸ bc) (orth_irr hx c)
    · rcases lab b hb with ⟨j, hj, rfl⟩ | nb
      · rcases lab c hc with ⟨k, hk, rfl⟩ | nc
        · exact trw ha na hj hk bc ab ac
        · exact absurd (F.one a ha c hc na nc ▸ ac) (orth_irr hx c)
      · exact absurd (F.one a ha b hb na nb ▸ ab) (orth_irr hx b)
  · intro a ha b hb h vh ab ah bh hhS
    rcases lab a ha with ⟨i, hi, rfl⟩ | na
    · rcases lab b hb with ⟨j, hj, rfl⟩ | nb
      · obtain ⟨k, hk, k1, k2, hd⟩ := lp hi hj ab vh ah bh
        have hkT : k ∉ T := fun hk' => hhS (hT k hk' h vh hd)
        rcases hs.pair k hk hkT i hi k1 j hj k2 ((ol hi hj).1 ab) with h | h
        exacts [Or.inl (inJ h), Or.inr (inJ h)]
      · exact (nop hb nb hi vh (orth_symm ab) bh ah).elim
    · rcases lab b hb with ⟨j, hj, rfl⟩ | nb
      · exact (nop ha na hj vh ab ah bh).elim
      · exact absurd (F.one a ha b hb na nb ▸ ab) (orth_irr hx b)

/-! ### Solutions, found by `num/pat.py` and checked here -/

macro "sol" : tactic => `(tactic| (constructor <;> decide +kernel))

theorem s8 : Sol {8} {0, 5, 11, 13, 16} := by sol
theorem s8' : Sol {8} {0, 6, 9, 12, 14} := by sol
theorem s8'' : Sol {8} {2, 4, 6, 9, 16} := by sol
theorem s10 : Sol {10} {1, 3, 11, 13, 16} := by sol
theorem s15 : Sol {15} {1, 3, 9, 12, 14} := by sol
theorem s18 : Sol {18} {1, 3, 9, 12, 13} := by sol
theorem s8_10 : Sol {8, 10} {0, 6, 11, 14, 17} := by sol
theorem s8_15 : Sol {8, 15} {0, 5, 11, 14, 17} := by sol
theorem s8_18 : Sol {8, 18} {0, 5, 11, 13, 17} := by sol

/-- One horizontal 1. -/
theorem sol_one : ∀ d ∈ hors, ∃ I, Sol {d} I ∧ (3 ∈ I ∨ 17 ∈ I ∨ 6 ∉ I) := by
  intro d hd
  simp only [hors, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  exacts [⟨_, s8, by decide⟩, ⟨_, s10, by decide⟩, ⟨_, s15, by decide⟩, ⟨_, s18, by decide⟩]

/-- Two horizontal 1s: every label has a partner. -/
theorem sol_two : ∀ d ∈ hors, ∃ e ∈ hors, e ≠ d ∧ ∃ I, Sol {d, e} I ∧ (3 ∈ I ∨ 17 ∈ I ∨ 6 ∉ I) := by
  intro d hd
  simp only [hors, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  exacts [⟨10, by decide, by decide, _, s8_10, by decide⟩,
    ⟨8, by decide, by decide, _, Finset.pair_comm 10 8 ▸ s8_10, by decide⟩,
    ⟨8, by decide, by decide, _, Finset.pair_comm 15 8 ▸ s8_15, by decide⟩,
    ⟨8, by decide, by decide, _, Finset.pair_comm 18 8 ▸ s8_18, by decide⟩]

/-- The label 8 alone, avoiding any one active label. -/
theorem sol_avoid (i : ℕ) : ∃ I, Sol {8} I ∧ i ∉ I := by
  by_cases h1 : i ∈ ({0, 5, 11, 13, 16} : Finset ℕ)
  · by_cases h2 : i ∈ ({0, 6, 9, 12, 14} : Finset ℕ)
    · refine ⟨_, s8'', ?_⟩
      have : ∀ i ∈ ({0, 5, 11, 13, 16} : Finset ℕ), i ∈ ({0, 6, 9, 12, 14} : Finset ℕ) →
          i ∉ ({2, 4, 6, 9, 16} : Finset ℕ) := by decide
      exact this i h1 h2
    · exact ⟨_, s8', h2⟩
  · exact ⟨_, s8, h1⟩

/-- **The third rays of the four pairs are there**, if the fifteen alone force the state to 0. -/
theorem IsFifteen.hor {A : Set V} {L : E ≃ₗᵢ[ℝ] E} {l : ℕ → V} (F : IsFifteen x v A L l)
    (hall : ∀ w ∈ A, ∃ i ∈ actives, w = l i) (hb : ¬Extends x v A ∅) :
    ∀ k ∈ hors, ∃ h, Orth x v h ∧ Dir (x h) (L (cl k)) := by
  intro k hk
  by_contra hn
  push Not at hn
  obtain ⟨I, hI, -⟩ := sol_one k hk
  refine hb (F.extends hI (fun k' hk' h vh hd => ?_) (fun h hh => hh.elim) fun ⟨w, wA, wn⟩ => ?_)
  · rw [Finset.mem_singleton.1 hk'] at hd; exact absurd hd (hn h vh)
  · obtain ⟨i, hi, e⟩ := hall w wA; exact absurd e (wn i hi)

/-! ### From the searches -/

/-- A filling with all horizontal rays 0 gives a colouring of the side with `v = 1`. -/
theorem colouring_of_extends (hx : IsRays x) {A : Set V} (hA : A ⊆ active x v) (h : Extends x v A ∅) :
    ∃ c, IsColouring x (side x v A) c ∧ v ∈ c := by
  obtain ⟨I, hI⟩ := h
  refine ⟨insert v I, ⟨?_, ?_, fun T hT hS => ?_⟩, Or.inl rfl⟩
  · rintro w (rfl | h); exacts [Or.inl rfl, Or.inr (Or.inr (hI.sub h))]
  · rintro a (rfl | ha) b (rfl | hb) hab o
    exacts [hab rfl, (hA (hI.sub hb)).2 o, (hA (hI.sub ha)).2 (orth_symm o), hI.indep a ha b hb o]
  · by_cases hv : ∃ i, T i = v
    · obtain ⟨i, hi⟩ := hv; exact ⟨i, Or.inl hi⟩
    push Not at hv
    refine two_active hx hT hv (P := fun w => w ∈ insert v I) fun a b c ab ac bc ha hb ia ib ic hc => ?_
    have inA : ∀ {a}, a ∈ active x v → (∃ i, T i = a) → a ∈ A := by
      rintro _ ha ⟨i, rfl⟩
      rcases hS i with h | h | h
      exacts [absurd h (hv i), absurd h ha.2, h]
    have : a ∈ I ∨ b ∈ I ∨ c ∈ I := by
      by_cases vc : Orth x v c
      · exact (hI.pair a (inA ha ia) b (inA hb ib) c vc ab ac bc (by simp)).imp_right Or.inl
      · exact hI.tri a (inA ha ia) b (inA hb ib) c (inA ⟨hc, vc⟩ ic) ab bc ac
    rcases this with h | h | h
    · obtain ⟨i, rfl⟩ := ia; exact ⟨i, Or.inr h⟩
    · obtain ⟨i, rfl⟩ := ib; exact ⟨i, Or.inr h⟩
    · obtain ⟨i, rfl⟩ := ic; exact ⟨i, Or.inr h⟩

theorem not_extends_of_allZero (hx : IsRays x) {A : Set V} (hA : A ⊆ active x v)
    (h : AllZero x (side x v A) v) : ¬Extends x v A ∅ := fun he => by
  obtain ⟨c, hc, hv⟩ := colouring_of_extends hx hA he
  exact h c hc hv

/-- The graph with sixteen active rays has five horizontal rays, no two at a right angle. -/
theorem five_apart {Y : Type} [Fintype Y] {y : Y → E} {v : Y} (hy : IsRays y) (hf : Forced y v)
    {l : ℕ → Y} (hP : Placement16 (fun i => y (l i)) (y v))
    (hact : ∀ i ∈ Finset.range 16, ⟪y (l i), y v⟫_ℝ ≠ 0)
    (hl : ∀ w, Active y (y v) w → ∃ i ∈ Finset.range 16, w = l i) :
    ∃ T : Finset Y, T.card = 5 ∧ T ⊆ sides y v ∧ ∀ a ∈ T, ∀ b ∈ T, ¬Orth y a b := by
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
  refine ⟨(Finset.Icc 16 20).image f, by rw [Finset.card_image_of_injOn hinj]; decide, fun w hw => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hw
    have h1 : ⟪y (f k), y v⟫_ℝ = 0 := by
      rw [(hf' k hk).zero_iff, hp]
      exact (gr_zero hG (lt k hk) (by norm_num)).2 (side_fact k hk).1
    simp only [sides, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e => hy.ne_zero v (inner_self_eq_zero.1 (by rwa [e] at h1)), h1⟩
  · intro a ha b hb h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
    have := (gr_zero hG (lt i hi) (lt j hj)).1 (((hf' i hi).inner (hf' j hj)).1 h)
    have no : ∀ i ∈ Finset.Icc 16 20, ∀ j ∈ Finset.Icc 16 20, bit rowsG i j = false := by decide +kernel
    rw [no i hi j hj] at this; exact absurd this (by decide)

/-- **At most sixteen active rays on a side that forces `v` to 0** (given the searches at 15 and 16): the fifteen with
at most one more ray, and the fifteen alone force `v` to 0; or at least six horizontal rays, if two of them are at a right
angle. -/
theorem fifteen_of_searches [Finite V] (h : Enumeration) (h16 : OnlyOne16) (hx : IsRays x) {A : Set V}
    (hA : A ⊆ active x v) (hz : AllZero x (side x v A) v) (hc : A.ncard ≤ 16)
    (he : ∃ a b, Orth x v a ∧ Orth x v b ∧ Orth x a b) :
    15 ≤ A.ncard ∧ (A.ncard = 16 ∧ 6 ≤ (horizontal x v).ncard ∨ ∃ L l, IsFifteen x v A L l ∧ ¬Extends x v (l '' actives) ∅) := by
  classical
  have := Fintype.ofFinite V
  let C := side x v A
  let y : C → E := fun w => x w
  let v' : C := ⟨v, Or.inl rfl⟩
  have hy : IsRays y := isRays_sub hx
  have hf : Forced y v' := fun c hc hv => hz _ (isColouring_image hc) ⟨v', hv, rfl⟩
  have act : ∀ w : C, Active y (y v') w ↔ w.1 ∈ A := by
    intro w
    constructor
    · rintro ⟨h1, h2⟩
      rcases w.2 with e | e | e
      · exact absurd (by rw [one_smul]; exact congrArg x e) (h2 1)
      · exact absurd (symm0 e) h1
      · exact e
    · intro h
      exact ⟨fun k => (hA h).2 (symm0 k), hx.not_parallel v w (hA h).1.symm⟩
  have card : Fintype.card {w // Active y (y v') w} = A.ncard := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact Nat.card_congr ⟨fun w => ⟨w.1.1, (act w.1).1 w.2⟩,
      fun a => ⟨⟨a.1, Or.inr (Or.inr a.2)⟩, (act _).2 a.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hg := (ghz_of_forced hy hf).active
  have h15 := h.1 _ _ _ _ hg fun w => w.2
  rw [card] at h15
  refine ⟨h15, ?_⟩
  -- from a placement
  have fin : ∀ (l : ℕ → {w // Active y (y v') w}) , Placement (fun i => y (l i).1) (y v') →
      (∀ w ∈ A, ∀ w' ∈ A, (∀ i ∈ actives, w ≠ (l i).1.1) → (∀ i ∈ actives, w' ≠ (l i).1.1) → w = w') →
      ∃ L, IsFifteen x v A L (fun i => (l i).1.1) := by
    intro l hP h1
    obtain ⟨L, hL, hp⟩ := hP.isExample
    exact ⟨L, hx, hA, by rw [cl_ex (by norm_num)]; exact hp, fun i _ => (act _).1 (l i).2,
      fun i hi => by rw [cl_ex (actives_lt hi)]; exact hL i hi, h1⟩
  rcases (by omega : A.ncard = 15 ∨ A.ncard = 16) with hc | hc
  · obtain ⟨l, hl, hP⟩ := h.2 _ _ _ _ hg (fun w => w.2) (by rw [card, hc])
    have all : ∀ w ∈ A, ∃ i ∈ actives, w = (l i).1.1 := fun w hw => by
      obtain ⟨i, hi, e⟩ := hl.surjOn (Set.mem_univ ⟨⟨w, Or.inr (Or.inr hw)⟩, (act _).2 hw⟩)
      exact ⟨i, hi, (congrArg (fun u => u.1.1) e).symm⟩
    obtain ⟨L, F⟩ := fin l hP fun w hw w' _ hn _ => by
      obtain ⟨i, hi, e⟩ := all w hw; exact absurd e (hn i hi)
    refine Or.inr ⟨L, _, F, ?_⟩
    have : (fun i => (l i).1.1) '' (actives : Set ℕ) = A := by
      ext w
      refine ⟨by rintro ⟨i, hi, rfl⟩; exact F.mem i hi, fun hw => ?_⟩
      obtain ⟨i, hi, rfl⟩ := all w hw; exact ⟨i, hi, rfl⟩
    rw [this]; exact not_extends_of_allZero hx hA hz
  · rcases two_cases h h16 hg (fun w => w.2) (by rw [card, hc]) (bases_active Set.subset_union_left) with
      ⟨w, hw, l, hP, hl⟩ | ⟨l, hP, hl⟩
    · obtain ⟨L, F⟩ := fin l hP (by
        have one : ∀ a ∈ A, (∀ i ∈ actives, a ≠ (l i).1.1) → a = w.1.1 := by
          intro a ha hn
          by_contra hne
          obtain ⟨i, hi, e⟩ := hl ⟨⟨a, Or.inr (Or.inr ha)⟩, (act _).2 ha⟩ fun e => hne (congrArg (fun u => u.1.1) e)
          exact hn i hi (congrArg (fun u => u.1.1) e)
        intro a ha b hb na nb; rw [one a ha na, one b hb nb])
      refine Or.inr ⟨L, _, F, fun hE => ?_⟩
      have hvw : v' ≠ w.1 := fun e => w.2.2 1 (by rw [← e, one_smul])
      have hf' := forced_without hvw hw
      have hA0 : (fun i => (l i).1.1) '' (actives : Set ℕ) ⊆ active x v := by
        rintro _ ⟨i, hi, rfl⟩; exact hA (F.mem i hi)
      -- without `w` only the fifteen are left
      by_cases hwl : ∃ i ∈ actives, w = l i
      · -- then all active rays are listed, against the count
        have : A ⊆ (fun i => (l i).1.1) '' (actives : Set ℕ) := by
          intro a ha
          by_cases e : (⟨⟨a, Or.inr (Or.inr ha)⟩, (act _).2 ha⟩ : {w // Active y (y v') w}) = w
          · obtain ⟨i, hi, e'⟩ := hwl
            exact ⟨i, hi, (congrArg (fun u => u.1.1) (e.trans e')).symm⟩
          · obtain ⟨i, hi, e'⟩ := hl _ e
            exact ⟨i, hi, (congrArg (fun u => u.1.1) e').symm⟩
        have h1 := Set.ncard_le_ncard this (Set.toFinite _)
        have h2 := Set.ncard_image_le (f := fun i => (l i).1.1) (s := (actives : Set ℕ)) (Finset.finite_toSet _)
        rw [Set.ncard_coe_finset, show actives.card = 15 by decide] at h2
        omega
      · push Not at hwl
        obtain ⟨c, hc, hv⟩ := colouring_of_extends hx hA0 hE
        have up : ∀ u : {u : C // u ≠ w.1}, u.1.1 ∈ side x v ((fun i => (l i).1.1) '' (actives : Set ℕ)) := by
          rintro ⟨⟨u, hu⟩, hne⟩
          rcases hu with e | e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
          · obtain ⟨i, hi, e'⟩ := hl ⟨⟨u, Or.inr (Or.inr e)⟩, (act _).2 e⟩ fun k => hne (congrArg Subtype.val k)
            exact Or.inr (Or.inr ⟨i, hi, (congrArg (fun u => u.1.1) e').symm⟩)
        refine hf' {u | u.1.1 ∈ c} ⟨fun _ _ => trivial, fun a ha b hb hab =>
          hc.not_orth _ ha _ hb fun e => hab (Subtype.ext (Subtype.ext e)), fun T hT _ =>
          hc.meets (fun i => (T i).1.1) hT fun i => up (T i)⟩ hv
    · refine Or.inl ⟨hc, ?_⟩
      obtain ⟨T, hT, hs, ho⟩ := five_apart hy hf (l := fun i => (l i).1) hP (fun i _ => (l i).2.1) fun w hw => by
        obtain ⟨i, hi, e⟩ := hl ⟨w, hw⟩
        exact ⟨i, hi, congrArg Subtype.val e⟩
      let T' : Finset V := T.map (Function.Embedding.subtype _)
      have hsub : (T' : Set V) ⊆ horizontal x v := by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
        have := hs hb
        simp only [sides, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact symm0 this.2
      by_contra hlt
      have h5 : (T' : Set V).ncard = 5 := by rw [Set.ncard_coe_finset, Finset.card_map, hT]
      have heq := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
      obtain ⟨a, b, va, vb, ab⟩ := he
      have ha : a ∈ (T' : Set V) := heq ▸ va
      have hb : b ∈ (T' : Set V) := heq ▸ vb
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
      exact ho a' ha' b' hb' ab

end OneSide
