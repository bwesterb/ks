import ThreeTerminals.Statement

/-! # Types from a table of right angles

`rows` is a table: bit `j` of row `i` says that the rays `i` and `j` are at a right angle.  `enum rows n` lists the colourings of
the labels below `n`, trying one label after the other; the list is proved complete.  (The method is that of
`ThreeOnAPlane.Table`, made independent of the libraries below it.) -/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace ThreeTerminals

/-- `O` (as a set of labels) meets every triangle whose largest label is `i`. -/
def hitsAt (rows : List ℕ) (i O : ℕ) : Bool :=
  (List.range i).all fun j => !bit rows i j || (List.range j).all fun k =>
    !(bit rows i k && bit rows j k) || (O.testBit i || O.testBit j || O.testBit k)

/-- All sets of labels below `n` without a right angle that meet all triangles below `n`, as numbers. -/
def enum (rows : List ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => ((enum rows n).flatMap fun O =>
      bif Nat.land (rows.getD n 0) O == 0 then [O, O + 2 ^ n] else [O]).filter (hitsAt rows n)

/-- `c` is a colouring of the labels below `n`. -/
structure Good (rows : List ℕ) (n : ℕ) (c : Set ℕ) : Prop where
  apart : ∀ i < n, ∀ j < n, i ∈ c → j ∈ c → bit rows i j = false
  hits : ∀ i < n, ∀ j < i, ∀ k < j, bit rows i j = true → bit rows i k = true → bit rows j k = true → i ∈ c ∨ j ∈ c ∨ k ∈ c

theorem hitsAt_iff {rows : List ℕ} {i O : ℕ} : hitsAt rows i O = true ↔ ∀ j < i, ∀ k < j, bit rows i j = true →
    bit rows i k = true → bit rows j k = true → O.testBit i = true ∨ O.testBit j = true ∨ O.testBit k = true := by
  simp only [hitsAt, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  constructor
  · intro h j hj k hk h1 h2 h3
    rcases h j hj with h | h
    · rw [h1] at h; exact absurd h (by decide)
    · rcases h k hk with (h | h) | (h | h) | h
      · rw [h2] at h; exact absurd h (by decide)
      · rw [h3] at h; exact absurd h (by decide)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · intro h j hj
    cases e1 : bit rows i j
    · exact Or.inl rfl
    refine Or.inr fun k hk => ?_
    cases e2 : bit rows i k
    · exact Or.inl (Or.inl rfl)
    cases e3 : bit rows j k
    · exact Or.inl (Or.inr rfl)
    rcases h j hj k hk e1 e2 e3 with h | h | h <;> simp [h]

theorem enum_complete {rows : List ℕ} {c : Set ℕ} : ∀ n, Good rows n c →
    ∃ O ∈ enum rows n, O < 2 ^ n ∧ ∀ i < n, (O.testBit i = true ↔ i ∈ c) := by
  classical
  intro n
  induction n with
  | zero => intro _; exact ⟨0, by simp [enum], by simp, by simp⟩
  | succ m ih =>
    intro h
    obtain ⟨O, hO, lO, hb⟩ := ih ⟨fun i hi j hj => h.apart i (by omega) j (by omega), fun i hi => h.hits i (by omega)⟩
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
    refine ⟨List.mem_flatMap.2 ⟨O, hO, hO'⟩, hitsAt_iff.2 fun j hj k hk h1 h2 h3 => ?_⟩
    rw [h' m (by omega), h' j (by omega), h' k (by omega)]
    exact h.hits m (by omega) j hj k hk h1 h2 h3

/-- The test that `O` is a colouring of the labels below `n`. -/
def okMask (rows : List ℕ) (n O : ℕ) : Bool :=
  (List.range n).all fun i => (!O.testBit i || (List.range n).all fun j => !(O.testBit j && bit rows i j)) && hitsAt rows i O

theorem good_of_ok {rows : List ℕ} {n O : ℕ} (h : okMask rows n O = true) : Good rows n {i | O.testBit i = true} := by
  rw [okMask, List.all_eq_true] at h
  constructor
  · intro i hi j hj hiO hjO
    have := (Bool.and_eq_true_iff.1 (h i (List.mem_range.2 hi))).1
    rw [show O.testBit i = true from hiO, Bool.not_true, Bool.false_or, List.all_eq_true] at this
    have := this j (List.mem_range.2 hj)
    rw [show O.testBit j = true from hjO] at this
    simpa using this
  · intro i hi
    exact hitsAt_iff.1 (Bool.and_eq_true_iff.1 (h i (List.mem_range.2 hi))).2

/-! ### Labels and rays -/

/-- The table gives the right angles of the vectors `x`. -/
def IsTable {n : ℕ} (rows : List ℕ) (x : Fin n → E) : Prop := ∀ i j : Fin n, ⟪x i, x j⟫_ℝ = 0 ↔ bit rows i j = true

variable {n : ℕ} {rows : List ℕ} {x : Fin n → E}

/-- Different labels are separated by a third one. -/
def separated (rows : List ℕ) (n : ℕ) : Bool :=
  (List.range n).all fun i => !bit rows i i && (List.range n).all fun j => Nat.beq i j ||
    (List.range n).any fun k => bit rows k i && !bit rows k j

theorem IsTable.rays (h : IsTable rows x) (hs : separated rows n = true) : IsRays x := by
  have hs' : ∀ i : Fin n, bit rows i i = false ∧ ∀ j : Fin n, i ≠ j → ∃ k : Fin n, bit rows k i = true ∧ bit rows k j = false := by
    intro i
    simp only [separated, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      List.any_eq_true] at hs
    refine ⟨(hs i i.2).1, fun j hij => ?_⟩
    rcases (hs i i.2).2 j j.2 with e | ⟨k, hk, e⟩
    · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true e)) hij
    · exact ⟨⟨k, hk⟩, e⟩
  constructor
  · intro i e
    have := (h i i).1 (by rw [e, inner_zero_left])
    rw [(hs' i).1] at this; exact absurd this (by decide)
  · intro i j hij r e
    obtain ⟨k, h1, h2⟩ := (hs' i).2 j hij
    have := (h k j).1 (by rw [e, real_inner_smul_right, (h k i).2 h1, mul_zero])
    rw [h2] at this; exact absurd this (by decide)

theorem isBase_iff {V : Type} {x : V → E} {t : Finset V} :
    Exchange.IsBase x t ↔ t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ⟪x a, x b⟫_ℝ = 0 :=
  ⟨fun h => ⟨h.card_eq, fun _ ha _ hb hab => (h.isClique ha hb hab).2⟩,
    fun h => ⟨fun a ha b hb hab => ⟨hab, h.2 a ha b hb hab⟩, h.1⟩⟩

/-- Two members of `c` in one base are the same, so only "at least one" has to be shown. -/
theorem isColouring_of {V : Type} {x : V → E} {S c : Set V} (h0 : c ⊆ S) (h1 : NoRightAngle x c)
    (h2 : ∀ t, Exchange.IsBase x t → (∀ a ∈ t, a ∈ S) → ∃ a ∈ t, a ∈ c) : IsColouring x S c :=
  ⟨h0, h1, fun t ht hS => by
    obtain ⟨a, ha, hc⟩ := h2 t ht hS
    exact ⟨a, ⟨ha, hc⟩, fun b hb => by
      by_contra hne
      exact h1 b hb.2 a hc hne ((isBase_iff.1 ht).2 b hb.1 a ha hne)⟩⟩

/-- Labels as a set of natural numbers. -/
theorem colouring_good (h : IsTable rows x) (hx : IsRays x) (c : Set ℕ) :
    IsColouring x Set.univ {i : Fin n | (i : ℕ) ∈ c} ↔ Good rows n c := by
  classical
  have irr : ∀ i : Fin n, bit rows i i = false := fun i => by
    rw [Bool.eq_false_iff]; intro e
    exact hx.ne_zero i (inner_self_eq_zero.1 ((h i i).2 e))
  have sym : ∀ i j : Fin n, bit rows i j = true → bit rows j i = true := fun i j e =>
    (h j i).1 (by rw [real_inner_comm]; exact (h i j).2 e)
  constructor
  · intro hc
    constructor
    · intro i hi j hj h1 h2
      rw [Bool.eq_false_iff]; intro e
      by_cases hij : i = j
      · subst hij; rw [irr ⟨i, hi⟩] at e; exact absurd e (by decide)
      · exact hc.noRightAngle ⟨i, hi⟩ h1 ⟨j, hj⟩ h2 (fun e => hij (congrArg Fin.val e)) ((h ⟨i, hi⟩ ⟨j, hj⟩).2 e)
    · intro i hi j hj k hk h1 h2 h3
      let a : Fin n := ⟨i, hi⟩
      let b : Fin n := ⟨j, by omega⟩
      let d : Fin n := ⟨k, by omega⟩
      have ab : a ≠ b := fun e => by have := congrArg Fin.val e; simp only [a, b] at this; omega
      have ad : a ≠ d := fun e => by have := congrArg Fin.val e; simp only [a, d] at this; omega
      have bd : b ≠ d := fun e => by have := congrArg Fin.val e; simp only [b, d] at this; omega
      have o1 := (h a b).2 h1
      have o2 := (h a d).2 h2
      have o3 := (h b d).2 h3
      obtain ⟨z, ⟨hz, hzc⟩, -⟩ := hc.base {a, b, d} (isBase_iff.2 ⟨Finset.card_eq_three.2 ⟨a, b, d, ab, ad, bd, rfl⟩, by
        intro p hp q hq hpq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> first
          | exact absurd rfl hpq
          | assumption
          | (rwa [real_inner_comm])⟩) fun _ _ => trivial
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [Or.inl hzc, Or.inr (Or.inl hzc), Or.inr (Or.inr hzc)]
  · intro g
    refine isColouring_of (fun _ _ => trivial) ?_ ?_
    · intro i hi j hj _ e
      have := g.apart i i.2 j j.2 hi hj
      rw [(h i j).1 e] at this; exact absurd this (by decide)
    · intro t ht _
      obtain ⟨h3, ho⟩ := isBase_iff.1 ht
      obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := Finset.card_eq_three.1 h3
      have o : ∀ a ∈ ({p, q, r} : Finset (Fin n)), ∀ b ∈ ({p, q, r} : Finset (Fin n)), a ≠ b → bit rows a b = true :=
        fun a ha b hb hab => (h a b).1 (ho a ha b hb hab)
      have key : ∀ a ∈ ({p, q, r} : Finset (Fin n)), ∀ b ∈ ({p, q, r} : Finset (Fin n)), ∀ d ∈ ({p, q, r} : Finset (Fin n)),
          b < a → d < b → ∃ x ∈ ({p, q, r} : Finset (Fin n)), x ∈ {i : Fin n | (i : ℕ) ∈ c} := by
        intro a ha b hb d hd h1 h2
        rcases g.hits a a.2 b h1 d h2 (o a ha b hb h1.ne') (o a ha d hd (h2.trans h1).ne') (o b hb d hd h2.ne') with h | h | h
        exacts [⟨a, ha, h⟩, ⟨b, hb, h⟩, ⟨d, hd, h⟩]
      rcases lt_or_gt_of_ne pq with a | a <;> rcases lt_or_gt_of_ne pr with b | b <;> rcases lt_or_gt_of_ne qr with d | d
      · exact key r (by simp) q (by simp) p (by simp) d a
      · exact key q (by simp) r (by simp) p (by simp) d b
      · exact absurd (a.trans d) (not_lt.2 b.le)
      · exact key q (by simp) p (by simp) r (by simp) a b
      · exact key r (by simp) p (by simp) q (by simp) b a
      · exact absurd (b.trans d) (not_lt.2 a.le)
      · exact key p (by simp) r (by simp) q (by simp) b d
      · exact key p (by simp) q (by simp) r (by simp) a d

/-- The number of the string on the labels `a, b, d`: 4, 2, 1. -/
def code (a b d O : ℕ) : ℕ := (if O.testBit a then 4 else 0) + (if O.testBit b then 2 else 0) + if O.testBit d then 1 else 0

/-- The number of a string. -/
def num (s : Fin 3 → Bool) : ℕ := (if s 0 then 4 else 0) + (if s 1 then 2 else 0) + if s 2 then 1 else 0

/-- **The type of a table by computation**: the strings with the numbers in `T` occur (the masks `ws` are colourings with these
strings), and no other. -/
theorem typ_of (h : IsTable rows x) (hx : IsRays x) (m : Fin 3 → Fin n) (T : List ℕ)
    (h1 : ((enum rows n).all fun O => T.contains (code (m 0) (m 1) (m 2) O)) = true)
    (ws : List ℕ) (h2 : (T.all fun p => ws.any fun O => okMask rows n O && Nat.beq (code (m 0) (m 1) (m 2) O) p) = true) :
    typ x m = {s | num s ∈ T} := by
  have cod : ∀ (O : ℕ) (s : Fin 3 → Bool), (∀ i, s i = true ↔ O.testBit (m i) = true) → code (m 0) (m 1) (m 2) O = num s := by
    intro O s hs
    have e : ∀ i, O.testBit (m i) = s i := fun i => (Bool.eq_iff_iff.2 (hs i)).symm
    rw [code, num, e, e, e]
  have inj : ∀ s s' : Fin 3 → Bool, num s = num s' → s = s' := by decide
  ext s
  constructor
  · rintro ⟨c, hc, hs⟩
    have g := (colouring_good h hx {i | ∃ hi : i < n, (⟨i, hi⟩ : Fin n) ∈ c}).1 (by
      convert hc using 1; ext i; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩)
    obtain ⟨O, hO, -, hb⟩ := enum_complete n g
    rw [List.all_eq_true] at h1
    have := h1 O hO
    rw [cod O s fun i => by rw [hs, hb _ (m i).2]; exact ⟨fun h => ⟨(m i).2, h⟩, fun ⟨_, h⟩ => h⟩] at this
    simpa using this
  · intro hs
    rw [List.all_eq_true] at h2
    obtain ⟨O, -, hO⟩ := List.any_eq_true.1 (h2 _ hs)
    rw [Bool.and_eq_true] at hO
    refine ⟨{i | O.testBit i = true}, (colouring_good h hx {i | O.testBit i = true}).2 (good_of_ok hO.1), fun i => ?_⟩
    have e := inj (fun i => O.testBit (m i)) s ((cod O _ fun _ => Iff.rfl).symm.trans (Nat.eq_of_beq_eq_true hO.2))
    rw [← e]; exact Iff.rfl

/-! ### The picture: right angles and bases -/

/-- The finite condition for `HasPicture`. -/
def pictureOK (rows : List ℕ) (n : ℕ) (B : List (ℕ × ℕ × ℕ)) (P : List (ℕ × ℕ)) : Bool :=
  ((List.range n).all fun j => (List.range j).all fun i => (bit rows i j ==
    (B.any (fun t => [t.1, t.2.1, t.2.2].contains i && [t.1, t.2.1, t.2.2].contains j) || P.contains (i, j))) &&
    (List.range i).all fun k => ((bit rows k i && bit rows k j && bit rows i j) == B.contains (k, i, j))) &&
  (B.all fun t => Nat.blt t.1 t.2.1 && Nat.blt t.2.1 t.2.2 && Nat.blt t.2.2 n) && decide B.Nodup &&
  P.all fun p => !B.any fun t => [t.1, t.2.1, t.2.2].contains p.1 && [t.1, t.2.1, t.2.2].contains p.2

theorem hasPicture_of (h : IsTable rows x) {B : List (ℕ × ℕ × ℕ)} {P : List (ℕ × ℕ)}
    (hB : pictureOK rows n B P = true) : HasPicture x B P := by
  classical
  simp only [pictureOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, Nat.blt_eq, decide_eq_true_eq] at hB
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hB
  have tri : ∀ i j k : Fin n, i < j → j < k →
      (⟪x i, x j⟫_ℝ = 0 ∧ ⟪x i, x k⟫_ℝ = 0 ∧ ⟪x j, x k⟫_ℝ = 0 ↔ ((i : ℕ), (j : ℕ), (k : ℕ)) ∈ B) := by
    intro i j k hij hjk
    rw [h, h, h]
    have := (h1 k k.2 j hjk).2 i hij
    rw [Bool.eq_iff_iff] at this
    simp only [Bool.and_eq_true, List.contains_iff_mem] at this
    rw [← this, and_assoc]
  refine ⟨fun i j hij => ?_, tri, ?_, fun p hp hh => ?_⟩
  · rw [h, (h1 j j.2 i hij).1]
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem]
  · let f : ℕ × ℕ × ℕ → Finset ℕ := fun t => {t.1, t.2.1, t.2.2}
    have e : (bases x).map (Finset.mapEmbedding Fin.valEmbedding).toEmbedding = B.toFinset.image f := by
      ext s
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨c3, ho⟩ := isBase_iff.1 (Finset.mem_filter.1 ht).2
        obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := Finset.card_eq_three.1 c3
        have key : ∀ a ∈ ({p, q, r} : Finset (Fin n)), ∀ b ∈ ({p, q, r} : Finset (Fin n)), ∀ d ∈ ({p, q, r} : Finset (Fin n)),
            a < b → b < d → ({p, q, r} : Finset (Fin n)) = {a, b, d} →
            ∃ a ∈ B, f a = Finset.map Fin.valEmbedding {p, q, r} := fun a ha b hb d hd l1 l2 e =>
          ⟨_, (tri a b d l1 l2).1 ⟨ho a ha b hb l1.ne, ho a ha d hd (l1.trans l2).ne, ho b hb d hd l2.ne⟩, by
            rw [e]; simp [f, Finset.map_insert]⟩
        rcases lt_or_gt_of_ne pq with a | a <;> rcases lt_or_gt_of_ne pr with b | b <;> rcases lt_or_gt_of_ne qr with d | d
        · exact key p (by simp) q (by simp) r (by simp) a d rfl
        · exact key p (by simp) r (by simp) q (by simp) b d (by ext; simp; tauto)
        · exact absurd (a.trans d) (not_lt.2 b.le)
        · exact key r (by simp) p (by simp) q (by simp) b a (by ext; simp; tauto)
        · exact key q (by simp) p (by simp) r (by simp) a b (by ext; simp; tauto)
        · exact absurd (b.trans d) (not_lt.2 a.le)
        · exact key q (by simp) r (by simp) p (by simp) d b (by ext; simp; tauto)
        · exact key r (by simp) q (by simp) p (by simp) d a (by ext; simp; tauto)
      · rintro ⟨⟨i, j, k⟩, ht, rfl⟩
        obtain ⟨⟨l1, l2⟩, l3⟩ := h2 _ ht
        simp only at l1 l2 l3
        let a : Fin n := ⟨i, by omega⟩
        let b : Fin n := ⟨j, by omega⟩
        let d : Fin n := ⟨k, l3⟩
        have ab : a < b := l1
        have bd : b < d := l2
        obtain ⟨o1, o2, o3⟩ := (tri a b d ab bd).2 ht
        refine ⟨{a, b, d}, Finset.mem_filter.2 ⟨Finset.mem_univ _, isBase_iff.2 ⟨Finset.card_eq_three.2 ⟨a, b, d, ab.ne, (ab.trans bd).ne, bd.ne, rfl⟩, ?_⟩⟩, ?_⟩
        · intro p hp q hq hpq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> first
            | exact absurd rfl hpq
            | assumption
            | (rwa [real_inner_comm])
        · simp [f, Finset.map_insert, a, b, d]
    rw [← Finset.card_map, e, Finset.card_image_of_injOn, List.toFinset_card_of_nodup h3]
    rintro ⟨i, j, k⟩ h1 ⟨i', j', k'⟩ h1' e
    have a := h2 _ (List.mem_toFinset.1 h1)
    have b := h2 _ (List.mem_toFinset.1 h1')
    simp only [f] at a b e
    have m1 : i ∈ ({i', j', k'} : Finset ℕ) := by rw [← e]; simp
    have m2 : j ∈ ({i', j', k'} : Finset ℕ) := by rw [← e]; simp
    have m3 : k ∈ ({i', j', k'} : Finset ℕ) := by rw [← e]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2 m3
    ext <;> simp only <;> omega
  · have := h4 p hp
    rw [Bool.not_eq_true', Bool.eq_false_iff] at this
    apply this
    simpa only [List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] using hh

/-- The table of a list of numbers from a computation with `n²` entries. -/
def tableOK (rows : List ℕ) (n : ℕ) (z : ℕ → ℕ → Bool) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => z i j == bit rows i j

theorem tableOK_iff {n : ℕ} {z : ℕ → ℕ → Bool} (h : tableOK rows n z = true) (i j : Fin n) : z i j = bit rows i j := by
  simp only [tableOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h i i.2 j j.2

end ThreeTerminals
