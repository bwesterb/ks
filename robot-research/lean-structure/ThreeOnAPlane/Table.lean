import TwoZeros.Main

/-! # Colourings from a table of right angles

`rows` is a table: row `i`, bit `j` (`bit rows i j`) says that the labels `i` and `j` are at a right angle.  The
colourings of the labels below `n` are listed by trying one label after the other (`enum`), and the list is proved
complete.  Then the passage between labels and rays. -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive

namespace ThreeOnAPlane

/-! ### Labels only -/

/-- `c` is a colouring of the labels below `n`: no right angle inside, a member in every triangle. -/
structure Good (rows : List ℕ) (n : ℕ) (c : Set ℕ) : Prop where
  apart : ∀ i < n, ∀ j < n, i ∈ c → j ∈ c → bit rows i j = false
  hits : ∀ i < n, ∀ j < i, ∀ k < j, bit rows i j = true → bit rows i k = true → bit rows j k = true →
    i ∈ c ∨ j ∈ c ∨ k ∈ c

/-- The triangles below `i + 1` with the label `i` in `O`, or another of its labels. -/
def hitsAt (rows : List ℕ) (i O : ℕ) : Bool :=
  (List.range i).all fun j => !bit rows i j || (List.range j).all fun k =>
    !(bit rows i k && bit rows j k) || (O.testBit i || O.testBit j || O.testBit k)

/-- All sets of labels below `n` without a right angle that meet all triangles below `n`, as numbers. -/
def enum (rows : List ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => ((enum rows n).flatMap fun O =>
      bif Nat.land (rows.getD n 0) O == 0 then [O, O + 2 ^ n] else [O]).filter (hitsAt rows n)

theorem hitsAt_of {rows : List ℕ} {i O : ℕ} (h : ∀ j < i, ∀ k < j, bit rows i j = true → bit rows i k = true →
    bit rows j k = true → O.testBit i = true ∨ O.testBit j = true ∨ O.testBit k = true) : hitsAt rows i O = true := by
  rw [hitsAt, List.all_eq_true]
  intro j hj
  rw [List.mem_range] at hj
  cases e1 : bit rows i j
  · rfl
  rw [Bool.not_true, Bool.false_or, List.all_eq_true]
  intro k hk
  rw [List.mem_range] at hk
  cases e2 : bit rows i k
  · rfl
  cases e3 : bit rows j k
  · rfl
  rcases h j hj k hk e1 e2 e3 with e | e | e <;> simp [e]

theorem of_hitsAt {rows : List ℕ} {i O : ℕ} (h : hitsAt rows i O = true) {j k : ℕ} (hj : j < i) (hk : k < j)
    (h1 : bit rows i j = true) (h2 : bit rows i k = true) (h3 : bit rows j k = true) :
    O.testBit i = true ∨ O.testBit j = true ∨ O.testBit k = true := by
  rw [hitsAt, List.all_eq_true] at h
  have := h j (List.mem_range.2 hj)
  rw [h1, Bool.not_true, Bool.false_or, List.all_eq_true] at this
  have := this k (List.mem_range.2 hk)
  rw [h2, h3] at this
  simpa [or_assoc] using this

theorem enum_complete {rows : List ℕ} {c : Set ℕ} : ∀ n, Good rows n c →
    ∃ O ∈ enum rows n, O < 2 ^ n ∧ ∀ i < n, (O.testBit i = true ↔ i ∈ c) := by
  classical
  intro n
  induction n with
  | zero => intro _; exact ⟨0, by simp [enum], by simp, by simp⟩
  | succ m ih =>
    intro h
    obtain ⟨O, hO, lO, hb⟩ := ih ⟨fun i hi j hj => h.apart i (by omega) j (by omega),
      fun i hi => h.hits i (by omega)⟩
    have out : ∀ i, m ≤ i → O.testBit i = false := fun i hi =>
      Nat.testBit_lt_two_pow (lO.trans_le (Nat.pow_le_pow_right (by norm_num) hi))
    obtain ⟨O', hO', lO', h'⟩ : ∃ O' ∈ (bif Nat.land (rows.getD m 0) O == 0 then [O, O + 2 ^ m] else [O]),
        O' < 2 ^ (m + 1) ∧ ∀ i < m + 1, (O'.testBit i = true ↔ i ∈ c) := by
      by_cases hc : m ∈ c
      · have h0 : Nat.land (rows.getD m 0) O = 0 := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.zero_testBit]
          change ((rows.getD m 0) &&& O).testBit i = false
          rw [Nat.testBit_and, Bool.and_eq_false_iff]
          by_contra hh
          simp only [not_or, Bool.not_eq_false] at hh
          have li : i < m := by
            by_contra hi
            rw [out i (by omega)] at hh; exact absurd hh.2 (by decide)
          have := h.apart m (by omega) i (by omega) hc ((hb i li).1 hh.2)
          rw [bit, hh.1] at this; exact absurd this (by decide)
        refine ⟨O + 2 ^ m, by rw [h0]; simp, by rw [pow_succ]; omega, fun i hi => ?_⟩
        have ha : O + 2 ^ m = 2 ^ m ||| O := by
          rw [add_comm]; simpa using Nat.two_pow_add_eq_or_of_lt lO 1
        rw [ha, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with e | rfl
        · rw [hb i e]
          exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩
        · exact ⟨fun _ => hc, fun _ => Or.inl rfl⟩
      · refine ⟨O, by cases (Nat.land (rows.getD m 0) O == 0) <;> simp,
          lO.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)), fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with e | rfl
        · exact hb i e
        · rw [out i le_rfl]; exact ⟨fun h => absurd h (by decide), fun h => absurd h hc⟩
    refine ⟨O', ?_, lO', h'⟩
    rw [enum, List.mem_filter]
    refine ⟨List.mem_flatMap.2 ⟨O, hO, hO'⟩, hitsAt_of fun j hj k hk h1 h2 h3 => ?_⟩
    rw [h' m (by omega), h' j (by omega), h' k (by omega)]
    exact h.hits m (by omega) j hj k hk h1 h2 h3

/-- The test that `O` is a colouring of the labels below `n`. -/
def okMask (rows : List ℕ) (n O : ℕ) : Bool :=
  (List.range n).all fun i => (!O.testBit i || (List.range n).all fun j => !(O.testBit j && bit rows i j)) &&
    hitsAt rows i O

theorem good_of_ok {rows : List ℕ} {n O : ℕ} (h : okMask rows n O = true) :
    Good rows n {i | O.testBit i = true} := by
  rw [okMask, List.all_eq_true] at h
  constructor
  · intro i hi j hj hiO hjO
    have := (Bool.and_eq_true_iff.1 (h i (List.mem_range.2 hi))).1
    rw [show O.testBit i = true from hiO, Bool.not_true, Bool.false_or, List.all_eq_true] at this
    have := this j (List.mem_range.2 hj)
    rw [show O.testBit j = true from hjO] at this
    simpa using this
  · intro i hi j hj k hk h1 h2 h3
    exact of_hitsAt (Bool.and_eq_true_iff.1 (h i (List.mem_range.2 hi))).2 hj hk h1 h2 h3

/-! ### Labels and rays -/

/-- The table gives the right angles of the vectors `X 0, ..., X (n-1)`. -/
def IsTable (rows : List ℕ) (n : ℕ) (X : ℕ → E) : Prop :=
  ∀ i < n, ∀ j < n, (⟪X i, X j⟫_ℝ = 0 ↔ bit rows i j = true)

variable {Y : Type} {y : Y → E} {rows : List ℕ} {n N : ℕ} {X : ℕ → E} {l : ℕ → Y}

theorem IsTable.map (h : IsTable rows n X) (L : E ≃ₗᵢ[ℝ] E) : IsTable rows n fun i => L (X i) := fun i hi j hj => by
  rw [L.inner_map_map]; exact h i hi j hj

/-- A colouring of the rays gives a colouring of the labels. -/
theorem good_of_colouring (hy : IsRays y) (hX : IsTable rows n X) (hl : ∀ i < n, Dir (y (l i)) (X i)) {c : Set Y}
    (hc : IsColouring y Set.univ c) : Good rows n {i | l i ∈ c} := by
  have o : ∀ i < n, ∀ j < n, (Orth y (l i) (l j) ↔ bit rows i j = true) := fun i hi j hj => by
    rw [← hX i hi j hj]; exact (hl i hi).inner (hl j hj)
  constructor
  · intro i hi j hj h1 h2
    by_contra h
    rw [Bool.not_eq_false, ← o i hi j hj] at h
    exact hc.not_orth _ h1 _ h2 (hy.ne_of_orth h) h
  · intro i hi j hj k hk h1 h2 h3
    have o1 := (o i hi j (by omega)).2 h1
    have o2 := (o i hi k (by omega)).2 h2
    have o3 := (o j (by omega) k (by omega)).2 h3
    obtain ⟨m, hm⟩ := hc.meets ![l i, l j, l k] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hab
        | exact o1
        | exact o2
        | exact o3
        | exact sym0 o1
        | exact sym0 o2
        | exact sym0 o3) fun _ => trivial
    fin_cases m
    exacts [Or.inl hm, Or.inr (Or.inl hm), Or.inr (Or.inr hm)]

/-- The rays in one of the directions `X i`, `i ∈ S`. -/
def inDir (y : Y → E) (X : ℕ → E) (S : Finset ℕ) : Set Y := {w | ∃ i ∈ S, Dir (y w) (X i)}

/-- The finite conditions for `colouring_of`: `S` has no right angle, and of any two labels below `n` at a right angle
one is in `S`, or the third direction is; if all rays have a label (`full`), only for right angles in a triangle. -/
def Covers (rows : List ℕ) (full : Bool) (n N : ℕ) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, i < N) ∧ (∀ i ∈ S, ∀ j ∈ S, bit rows i j = false) ∧
    ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, bit rows i j = true →
      i ∈ S ∨ j ∈ S ∨ (∃ k ∈ S, bit rows k i = true ∧ bit rows k j = true) ∨
        full = true ∧ ∀ k ∈ Finset.range n, bit rows k i = true → bit rows k j = false

instance (rows : List ℕ) (full : Bool) (n N : ℕ) (S : Finset ℕ) : Decidable (Covers rows full n N S) := by
  unfold Covers; infer_instance

/-- **A colouring from labels.**  All rays but at most one have a label below `n`; then `S` with `Covers` gives a
colouring: the rays in the directions of `S` are 1. -/
theorem colouring_of (hy : IsRays y) (hn : n ≤ N) (hX : IsTable rows N X) (hne : ∀ i < N, X i ≠ 0)
    (hl : ∀ i < n, Dir (y (l i)) (X i)) (h1 : ∀ w w', (∀ i < n, l i ≠ w) → (∀ i < n, l i ≠ w') → w = w')
    {full : Bool} (hf : full = true → ∀ w, ∃ i < n, l i = w) {S : Finset ℕ} (hS : Covers rows full n N S) : IsColouring y Set.univ (inDir y X S) := by
  classical
  obtain ⟨s1, s2, s3⟩ := hS
  refine isColouring_of hy ?_ ?_
  · rintro a ⟨i, hi, da⟩ b ⟨j, hj, db⟩ - h0
    rw [da.inner db, hX i (s1 i hi) j (s1 j hj), s2 i hi j hj] at h0
    exact absurd h0 (by decide)
  · rintro t ⟨h3, ho⟩
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := Finset.card_eq_three.1 h3
    have o1 := ho p (by simp) q (by simp) pq
    have o2 := ho p (by simp) r (by simp) pr
    have o3 := ho q (by simp) r (by simp) qr
    -- two labelled rays and the third ray
    have key : ∀ p q r, ⟪y p, y q⟫_ℝ = 0 → ⟪y r, y p⟫_ℝ = 0 → ⟪y r, y q⟫_ℝ = 0 → (∃ i < n, l i = p) →
        (∃ i < n, l i = q) → p ∈ inDir y X S ∨ q ∈ inDir y X S ∨ r ∈ inDir y X S := by
      rintro _ _ r o1 o2 o3 ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
      have h := (hl i hi).inner (hl j hj)
      rw [hX i (by omega) j (by omega)] at h
      rcases s3 i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj) (h.1 o1) with
        h | h | ⟨k, hk, k1, k2⟩ | ⟨h, k0⟩
      · exact Or.inl ⟨i, h, hl i hi⟩
      · exact Or.inr (Or.inl ⟨j, h, hl j hj⟩)
      · refine Or.inr (Or.inr ⟨k, hk, dir_perp (hy.ne_zero _) (hy.ne_zero _) o1 (hy.ne_zero _) (hne k (s1 k hk)) o2 o3
          ?_ ?_⟩)
        · exact ((Dir.refl _).inner (hl i hi)).2 ((hX k (s1 k hk) i (by omega)).2 k1)
        · exact ((Dir.refl _).inner (hl j hj)).2 ((hX k (s1 k hk) j (by omega)).2 k2)
      · obtain ⟨k, hk, rfl⟩ := hf h r
        have b1 := (hX k (by omega) i (by omega)).1 (((hl k hk).inner (hl i hi)).1 o2)
        have b2 := (hX k (by omega) j (by omega)).1 (((hl k hk).inner (hl j hj)).1 o3)
        rw [k0 k (Finset.mem_range.2 hk) b1] at b2; exact absurd b2 (by decide)
    have lab : ∀ a b, a ≠ b → (∃ i < n, l i = a) ∨ ∃ i < n, l i = b := by
      intro a b hab
      by_contra hno
      push Not at hno
      exact hab (h1 a b hno.1 hno.2)
    have fin : p ∈ inDir y X S ∨ q ∈ inDir y X S ∨ r ∈ inDir y X S := by
      by_cases hp : ∃ i < n, l i = p
      · rcases lab q r qr with hq | hr
        · exact key p q r o1 (sym0 o2) (sym0 o3) hp hq
        · have := key p r q o2 (sym0 o1) o3 hp hr; tauto
      · have hq := (lab p q pq).resolve_left hp
        have hr := (lab p r pr).resolve_left hp
        have := key q r p o3 o1 o2 hq hr; tauto
    rcases fin with h | h | h
    exacts [⟨p, by simp, h⟩, ⟨q, by simp, h⟩, ⟨r, by simp, h⟩]

/-- Labels with different rows are different directions. -/
theorem eq_of_dir (hX : IsTable rows N X) {i j : ℕ} (hi : i < N) (hj : j < N)
    (hs : i ≠ j → ∃ k ∈ Finset.range N, bit rows k i ≠ bit rows k j) {w : E} (h1 : Dir w (X i)) (h2 : Dir w (X j)) :
    i = j := by
  by_contra hij
  obtain ⟨k, hk, hne⟩ := hs hij
  have hk := Finset.mem_range.1 hk
  apply hne
  rw [Bool.eq_iff_iff, ← hX k hk i hi, ← hX k hk j hj, ← (Dir.refl (X k)).inner h1, (Dir.refl (X k)).inner h2]

/-- Vectors with a table in which different labels are separated are different rays. -/
theorem IsTable.rays (hX : IsTable rows n X) (h0 : ∀ i ∈ Finset.range n, bit rows i i = false)
    (hs : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, i ≠ j →
      ∃ k ∈ Finset.range n, bit rows k i = true ∧ bit rows k j = false) : IsRays fun i : Fin n => X i := by
  constructor
  · intro i h
    have := (hX i i.2 i i.2).1 (by rw [h, inner_zero_left])
    rw [h0 i (Finset.mem_range.2 i.2)] at this
    exact absurd this (by decide)
  · intro i j hij r e
    obtain ⟨k, hk, h1, h2⟩ := hs i (Finset.mem_range.2 i.2) j (Finset.mem_range.2 j.2) (fun h => hij (Fin.ext h))
    have hk := Finset.mem_range.1 hk
    have h3 := (hX k hk i i.2).2 h1
    have : ⟪X k, X j⟫_ℝ = 0 := by
      have e : X j = r • X i := e
      rw [e, real_inner_smul_right, h3, mul_zero]
    rw [hX k hk j j.2, h2] at this
    exact absurd this (by decide)

/-- For labels only: a good set of the labels below `n` is a colouring of the vectors. -/
theorem colouring_fin (hr : IsRays fun i : Fin n => X i) (hX : IsTable rows n X) (c : Set (Fin n)) :
    IsColouring (fun i : Fin n => X i) Set.univ c ↔ Good rows n {i | ∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ c} := by
  classical
  constructor
  · intro hc
    by_cases h0 : n = 0
    · subst h0; exact ⟨fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega)⟩
    · let l : ℕ → Fin n := fun i => if h : i < n then ⟨i, h⟩ else ⟨0, by omega⟩
      have hl : ∀ i (h : i < n), l i = ⟨i, h⟩ := fun i h => by simp [l, h]
      have g := good_of_colouring (l := l) hr hX (fun i hi => by rw [hl i hi]; exact Dir.refl _) hc
      have m : ∀ i < n, (i ∈ {i | l i ∈ c} ↔ i ∈ {i | ∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ c}) := fun i hi => by
        simp only [Set.mem_ofPred_eq, hl i hi]; exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
      exact ⟨fun i hi j hj h1 h2 => g.apart i hi j hj ((m i hi).2 h1) ((m j hj).2 h2),
        fun i hi j hj k hk h1 h2 h3 => by
          rw [← m i hi, ← m j (by omega), ← m k (by omega)]; exact g.hits i hi j hj k hk h1 h2 h3⟩
  · intro g
    refine isColouring_of hr ?_ ?_
    · intro a ha b hb _ h0
      have := g.apart a a.2 b b.2 ⟨a.2, ha⟩ ⟨b.2, hb⟩
      rw [(hX a a.2 b b.2).1 h0] at this; exact absurd this (by decide)
    · rintro t ⟨h3, ho⟩
      obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := Finset.card_eq_three.1 h3
      have o : ∀ a ∈ ({p, q, r} : Finset (Fin n)), ∀ b ∈ ({p, q, r} : Finset (Fin n)), a ≠ b →
          bit rows a b = true := fun a ha b hb hab => (hX a a.2 b b.2).1 (ho a ha b hb hab)
      -- sort the three labels
      have key : ∀ a ∈ ({p, q, r} : Finset (Fin n)), ∀ b ∈ ({p, q, r} : Finset (Fin n)),
          ∀ d ∈ ({p, q, r} : Finset (Fin n)), b < a → d < b → ∃ x ∈ ({p, q, r} : Finset (Fin n)), x ∈ c := by
        intro a ha b hb d hd h1 h2
        rcases g.hits a a.2 b h1 d h2 (o a ha b hb h1.ne') (o a ha d hd (h2.trans h1).ne') (o b hb d hd h2.ne') with
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        exacts [⟨a, ha, h⟩, ⟨b, hb, h⟩, ⟨d, hd, h⟩]
      rcases lt_or_gt_of_ne pq with a | a <;> rcases lt_or_gt_of_ne pr with b | b <;>
        rcases lt_or_gt_of_ne qr with d | d
      · exact key r (by simp) q (by simp) p (by simp) d a
      · exact key q (by simp) r (by simp) p (by simp) d b
      · exact absurd (a.trans d) (not_lt.2 b.le)
      · exact key q (by simp) p (by simp) r (by simp) a b
      · exact key r (by simp) p (by simp) q (by simp) b a
      · exact absurd (b.trans d) (not_lt.2 a.le)
      · exact key p (by simp) r (by simp) q (by simp) b d
      · exact key p (by simp) q (by simp) r (by simp) a d

/-- **The colourings of the vectors are the members of `enum rows n`**, read as sets of labels. -/
theorem colouring_enum (hr : IsRays fun i : Fin n => X i) (hX : IsTable rows n X)
    (ok : ∀ O ∈ enum rows n, okMask rows n O = true) (c : Set (Fin n)) :
    IsColouring (fun i : Fin n => X i) Set.univ c ↔ ∃ O ∈ enum rows n, c = {i : Fin n | O.testBit i = true} := by
  rw [colouring_fin hr hX]
  constructor
  · intro g
    obtain ⟨O, hO, -, h⟩ := enum_complete n g
    refine ⟨O, hO, ?_⟩
    ext i
    exact ⟨fun hi => (h i i.2).2 ⟨i.2, hi⟩, fun hi => ((h i i.2).1 hi).2⟩
  · rintro ⟨O, hO, rfl⟩
    have g := good_of_ok (ok O hO)
    exact ⟨fun i hi j hj h1 h2 => g.apart i hi j hj h1.2 h2.2, fun i hi j hj k hk h1 h2 h3 => by
      rcases g.hits i hi j hj k hk h1 h2 h3 with h | h | h
      exacts [Or.inl ⟨hi, h⟩, Or.inr (Or.inl ⟨by omega, h⟩), Or.inr (Or.inr ⟨by omega, h⟩)]⟩

/-- The number of colourings with a property that can be read off the number. -/
theorem ncard_enum (hr : IsRays fun i : Fin n => X i) (hX : IsTable rows n X)
    (ok : ∀ O ∈ enum rows n, okMask rows n O = true) (nd : (enum rows n).Nodup) (lt : ∀ O ∈ enum rows n, O < 2 ^ n)
    (P : Set (Fin n) → Prop) (p : ℕ → Bool) (hP : ∀ O, P {i : Fin n | O.testBit i = true} ↔ p O = true) :
    {c | IsColouring (fun i : Fin n => X i) Set.univ c ∧ P c}.ncard = ((enum rows n).filter p).length := by
  have e : {c | IsColouring (fun i : Fin n => X i) Set.univ c ∧ P c} =
      (fun O : ℕ => {i : Fin n | O.testBit i = true}) '' (((enum rows n).filter p).toFinset : Set ℕ) := by
    ext c
    rw [Set.mem_ofPred_eq, colouring_enum hr hX ok]
    simp only [Set.mem_image, List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter]
    constructor
    · rintro ⟨⟨O, h, rfl⟩, h'⟩; exact ⟨O, ⟨h, (hP O).1 h'⟩, rfl⟩
    · rintro ⟨O, ⟨h, h'⟩, rfl⟩; exact ⟨⟨O, h, rfl⟩, (hP O).2 h'⟩
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup (nd.filter _)]
  intro O hO O' hO' e
  simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter] at hO hO'
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact Bool.eq_iff_iff.2 (Set.ext_iff.1 e ⟨i, hi⟩)
  · have h2 : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow ((lt O hO.1).trans_le h2), Nat.testBit_lt_two_pow ((lt O' hO'.1).trans_le h2)]

end ThreeOnAPlane
