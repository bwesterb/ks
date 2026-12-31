import OutsideTwoPlanes.Adjoin

/-! # Section 2: inequality (1), and the five types of bases -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies FifteenActive TwoThreefold

namespace OutsideTwoPlanes

variable {V : Type} [Fintype V] {x : V → E} {X Y : E}

set_option linter.unusedSectionVars false

/-- **"Each `X`-leaf occurs in one of the `a + s` bases"**, for the leaves that are in a base avoiding `X`.  Uncolourability is not used. -/
theorem busy_le (S : Dirs x X Y) : (leaves x X Y \ idle x X Y).card ≤ (singles x X Y).card + (pairs x X Y).card := by
  have hc : ∀ l ∈ leaves x X Y \ idle x X Y, ∃ s ∈ bases (orthGraph x), l ∈ s ∧ ∀ w ∈ s, ∀ r : ℝ, x w ≠ r • X := fun l hl => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hl
    by_contra h
    exact h2 (Finset.mem_filter.2 ⟨h1, h⟩)
  choose f f1 f2 f3 using hc
  refine le_trans ?_ (Finset.card_union_le _ _)
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn (fun l => f l.1 l.2) (fun l _ => ?_) fun l _ l' _ e => ?_
  · obtain ⟨l, hl0⟩ := l
    have hl := (Finset.mem_sdiff.1 hl0).1
    have b := f1 l hl0
    have key : ∀ z ∈ f l hl0, z ≠ l → z ∈ off x X Y ∨ z ∈ leaves x Y X := fun z hz n => leaf_base S hl b (f2 l hl0) (f3 l hl0) hz n
    refine Finset.mem_coe.2 (Finset.mem_union.2 ?_)
    by_cases h : ∃ l' ∈ f l hl0, l' ∈ leaves x Y X
    · obtain ⟨l', h1, h2⟩ := h
      left
      obtain ⟨u, hu, n1, n2⟩ := third b l l'
      refine mem_singles.2 ⟨b, l, f2 l hl0, l', h1, u, hu, hl, h2, (key u hu n1).resolve_right fun h3 => ?_⟩
      -- two `Y`-leaves in the base: the leaf `l` would be on the line of `Y`
      have ll' : l ≠ l' := by rintro rfl; exact (mem_leaves.1 hl).2 (mem_leaves.1 h2).1
      have nY : ∀ r : ℝ, x l ≠ r • Y := fun r e => by
        have := (mem_leaves.1 hl).1
        rw [e, real_inner_smul_left] at this
        rcases mul_eq_zero.1 this with o | o
        · exact S.rays.ne_zero l (by rw [e, o, zero_smul])
        · exact S.C (ip0 o)
      exact n2 (uniq S.rays S.Y0 nY (base_perp b hu (f2 l hl0) n1) (mem_leaves.1 h3).1 (base_perp b h1 (f2 l hl0) ll'.symm) (mem_leaves.1 h2).1)
    · push Not at h
      exact Or.inr (mem_pairs.2 ⟨b, l, f2 l hl0, hl, fun z hz => by
        obtain ⟨n, hz⟩ := Finset.mem_erase.1 hz
        exact (key z hz n).resolve_right (h z hz)⟩)
  · obtain ⟨l, hl⟩ := l
    obtain ⟨l', hl'⟩ := l'
    have e : f l hl = f l' hl' := e
    exact Subtype.ext (one_perp S.rays S.X0 (f1 l hl) (f3 l hl) (f2 l hl) (by rw [e]; exact f2 l' hl') (mem_leaves.1 (Finset.mem_sdiff.1 hl).1).1
      (mem_leaves.1 (Finset.mem_sdiff.1 hl').1).1)

/-- `L ≤ s + a + (number of idle leaves)`. -/
theorem leaves_le_idle (S : Dirs x X Y) : (leaves x X Y).card ≤ (singles x X Y).card + (pairs x X Y).card + (idle x X Y).card := by
  have h1 := busy_le S
  have h2 := Finset.card_sdiff_add_card_eq_card (show idle x X Y ⊆ leaves x X Y from Finset.filter_subset _ _)
  omega

lemma idle_empty (hc : Covered x X Y) : idle x X Y = ∅ := Finset.filter_eq_empty_iff.2 fun l hl h => h (hc l hl)

/-- **`L ≤ s + a`** if all `X`-leaves are covered. -/
theorem leaves_le (S : Dirs x X Y) (hc : Covered x X Y) : (leaves x X Y).card ≤ (singles x X Y).card + (pairs x X Y).card := by
  have := leaves_le_idle S
  rwa [idle_empty hc, Finset.card_empty, add_zero] at this

lemma three_blocks {m : ℕ} (h : 4 ≤ m + m.choose 2) : 3 ≤ m := by
  by_contra n
  have : m ≤ 2 := by omega
  interval_cases m <;> revert h <;> decide

lemma two_blocks {m : ℕ} (h : 3 ≤ m + m.choose 2) : 2 ≤ m := by
  by_contra n
  have : m ≤ 1 := by omega
  interval_cases m <;> revert h <;> decide

lemma delta_le : delta x X Y ≤ 1 := by unfold delta; split_ifs <;> omega

/-- **Inequality (1)**: `|F| ≥ s + a + e + 3 ≥ L + e + 3`.  `x` uncolourable; `X`, `Y` neither at a right angle nor on one line; every
`X`-leaf is in a base that avoids `X`.  Nothing is assumed about `Y`, about the order, or about other rays; `X` need not be absent. -/
theorem one (hx : IsKS x) (S : Dirs x X Y) (hc : Covered x X Y) :
    (singles x X Y).card + (pairs x X Y).card + (common x X Y).card + 3 ≤ (off x X Y).card ∧
    (leaves x X Y).card + (common x X Y).card + 3 ≤ (singles x X Y).card + (pairs x X Y).card + (common x X Y).card + 3 := by
  obtain ⟨R, β, B⟩ := exists_blocks S
  have h1 := (count S B).2 hc
  have h2 := two hx S
  have h3 := three_blocks (m := R.card) (by omega)
  have h4 := B.card
  have h5 := leaves_le S hc
  exact ⟨by omega, by omega⟩

/-- **(1) without any assumption on the leaves**: `|F| ≥ s + a + e + 2`. -/
theorem one_uncovered (hx : IsKS x) (S : Dirs x X Y) :
    (singles x X Y).card + (pairs x X Y).card + (common x X Y).card + 2 ≤ (off x X Y).card := by
  obtain ⟨R, β, B⟩ := exists_blocks S
  have h1 := (count S B).1
  have h2 := two hx S
  have h3 := delta_le (x := x) (X := X) (Y := Y)
  have h4 := two_blocks (m := R.card) (by omega)
  have h5 := B.card
  omega

/-- **"The `a + e` pairs form a matching avoiding all singletons"**, as a count: `2 (a + e) + s ≤ |F|`.  Only geometry. -/
theorem matching (S : Dirs x X Y) : 2 * ((pairs x X Y).card + (common x X Y).card) + (singles x X Y).card ≤ (off x X Y).card := by
  have h1 : ((paired x X Y).biUnion fun p => p ∩ off x X Y).card = 2 * (paired x X Y).card := by
    rw [Finset.card_biUnion, Finset.sum_const_nat (m := 2), mul_comm]
    · intro p hp
      obtain ⟨b, c, u, v, e, uv, cX, uF, vF⟩ := paired_form hp
      have : p ∩ off x X Y = {u, v} := by
        ext w; rw [e]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl | h | h, wF⟩
          exacts [absurd rfl (off_ne wF cX), Or.inl h, Or.inr h]
        · rintro (rfl | rfl)
          exacts [⟨Or.inr (Or.inl rfl), uF⟩, ⟨Or.inr (Or.inr rfl), vF⟩]
      rw [this, Finset.card_pair uv]
    · intro p hp q hq n
      refine Finset.disjoint_left.2 fun w h h' => n ?_
      obtain ⟨b, c, c1, c2, -⟩ := mem_paired.1 hp
      obtain ⟨b', c', c1', c2', -⟩ := mem_paired.1 hq
      obtain ⟨w1, w2⟩ := Finset.mem_inter.1 h
      exact same_at S w2 b b' w1 (Finset.mem_inter.1 h').1 c1 c1' c2 c2'
  have h2 : ((paired x X Y).biUnion fun p => p ∩ off x X Y) ⊆ off x X Y \ singletons x X Y := fun w hw => by
    obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.1 hw
    obtain ⟨w1, w2⟩ := Finset.mem_inter.1 h
    exact Finset.mem_sdiff.2 ⟨w2, paired_not_single S hp w1⟩
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_sdiff_add_card_eq_card (show singletons x X Y ⊆ off x X Y from Finset.filter_subset _ _)
  have h5 := card_singletons S
  have h6 := card_paired (x := x) (X := X) (Y := Y)
  omega

/-- **"Consider the bases avoiding `X` and `Y`"**: each is of exactly one of the five kinds, so their number is `t + a + b + e + s`. -/
theorem types (S : Dirs x X Y) : ((bases (orthGraph x)).filter fun s => ∀ w ∈ s, (∀ r : ℝ, x w ≠ r • X) ∧ ∀ r : ℝ, x w ≠ r • Y).card =
    (triples x X Y).card + (pairs x X Y).card + (pairs x Y X).card + (common x X Y).card + (singles x X Y).card := by
  set A := (bases (orthGraph x)).filter fun s => ∀ w ∈ s, (∀ r : ℝ, x w ≠ r • X) ∧ ∀ r : ℝ, x w ≠ r • Y with hA
  have mA : ∀ {s}, s ∈ A ↔ s ∈ bases (orthGraph x) ∧ ∀ w ∈ s, (∀ r : ℝ, x w ≠ r • X) ∧ ∀ r : ℝ, x w ≠ r • Y := by simp [hA]
  let P : Finset V → Prop := fun s => ∃ c ∈ s, ⟪x c, X⟫_ℝ = 0
  let Q : Finset V → Prop := fun s => ∃ c ∈ s, ⟪x c, Y⟫_ℝ = 0
  let B : Finset V → Prop := fun s => ∃ c ∈ s, ⟪x c, X⟫_ℝ = 0 ∧ ⟪x c, Y⟫_ℝ = 0
  have npar : ∀ {Z Z' : E}, ⟪Z, Z'⟫_ℝ ≠ 0 → ∀ {v}, ⟪x v, Z'⟫_ℝ = 0 → ∀ r : ℝ, x v ≠ r • Z := fun {Z Z'} h {v} o r e => by
    rw [e, real_inner_smul_left] at o
    rcases mul_eq_zero.1 o with o | o
    exacts [S.rays.ne_zero v (by rw [e, o, zero_smul]), h o]
  have offA : ∀ {w}, w ∈ off x X Y → (∀ r : ℝ, x w ≠ r • X) ∧ ∀ r : ℝ, x w ≠ r • Y := fun hw => ⟨(mem_off.1 hw).1.2, (mem_off.1 hw).2.2⟩
  have hoff : ∀ {s}, s ∈ A → ∀ {w}, w ∈ s → ⟪x w, X⟫_ℝ ≠ 0 → ⟪x w, Y⟫_ℝ ≠ 0 → w ∈ off x X Y := fun {s} hs {w} hw h1 h2 =>
    mem_off.2 ⟨⟨h1, ((mA.1 hs).2 w hw).1⟩, h2, ((mA.1 hs).2 w hw).2⟩
  have uX : ∀ {s}, s ∈ A → ∀ {u w}, u ∈ s → w ∈ s → ⟪x u, X⟫_ℝ = 0 → ⟪x w, X⟫_ℝ = 0 → u = w := fun {s} hs {u w} hu hw =>
    one_perp S.rays S.X0 (mA.1 hs).1 (fun w hw => ((mA.1 hs).2 w hw).1) hu hw
  have uY : ∀ {s}, s ∈ A → ∀ {u w}, u ∈ s → w ∈ s → ⟪x u, Y⟫_ℝ = 0 → ⟪x w, Y⟫_ℝ = 0 → u = w := fun {s} hs {u w} hu hw =>
    one_perp S.rays S.Y0 (mA.1 hs).1 (fun w hw => ((mA.1 hs).2 w hw).2) hu hw
  have e1 : triples x X Y = (A.filter fun s => ¬P s).filter fun s => ¬Q s := by
    ext s; simp only [Finset.mem_filter, mem_triples]
    refine ⟨fun ⟨b, sub⟩ => ⟨⟨mA.2 ⟨b, fun w hw => offA (sub hw)⟩, ?_⟩, ?_⟩, fun ⟨⟨h, p⟩, q⟩ => ⟨(mA.1 h).1, fun w hw => ?_⟩⟩
    · rintro ⟨c, cs, h⟩; exact (mem_off.1 (sub cs)).1.1 h
    · rintro ⟨c, cs, h⟩; exact (mem_off.1 (sub cs)).2.1 h
    · exact hoff h hw (fun o => p ⟨w, hw, o⟩) fun o => q ⟨w, hw, o⟩
  have e2 : pairs x X Y = (A.filter fun s => P s).filter fun s => ¬Q s := by
    ext s; simp only [Finset.mem_filter, mem_pairs]
    refine ⟨fun ⟨b, l, ls, hl, sub⟩ => ?_, fun ⟨⟨h, l, ls, p⟩, q⟩ => ⟨(mA.1 h).1, l, ls, mem_leaves.2 ⟨p, fun o => q ⟨l, ls, o⟩⟩, fun w hw => ?_⟩⟩
    · obtain ⟨l1, l2⟩ := mem_leaves.1 hl
      refine ⟨⟨mA.2 ⟨b, fun w hw => ?_⟩, l, ls, l1⟩, ?_⟩
      · by_cases e : w = l
        · subst e
          refine ⟨fun r e => ?_, npar (fun h => S.C (ip0 h)) l1⟩
          rw [e, real_inner_smul_left] at l1
          rcases mul_eq_zero.1 l1 with o | o
          exacts [S.rays.ne_zero w (by rw [e, o, zero_smul]), S.X0 (inner_self_eq_zero.1 o)]
        · exact offA (sub (Finset.mem_erase.2 ⟨e, hw⟩))
      · rintro ⟨c, cs, o⟩
        by_cases e : c = l
        · exact l2 (e ▸ o)
        · exact (mem_off.1 (sub (Finset.mem_erase.2 ⟨e, cs⟩))).2.1 o
    · obtain ⟨n, ws⟩ := Finset.mem_erase.1 hw
      exact hoff h ws (fun o => n (uX h ws ls o p)) fun o => q ⟨w, ws, o⟩
  have e3 : pairs x Y X = (A.filter fun s => ¬P s).filter fun s => Q s := by
    ext s; simp only [Finset.mem_filter, mem_pairs]
    refine ⟨fun ⟨b, l, ls, hl, sub⟩ => ?_, fun ⟨⟨h, p⟩, l, ls, q⟩ => ⟨(mA.1 h).1, l, ls, mem_leaves.2 ⟨q, fun o => p ⟨l, ls, o⟩⟩, fun w hw => ?_⟩⟩
    · obtain ⟨l1, l2⟩ := mem_leaves.1 hl
      rw [off_symm] at sub
      refine ⟨⟨mA.2 ⟨b, fun w hw => ?_⟩, ?_⟩, l, ls, l1⟩
      · by_cases e : w = l
        · subst e
          refine ⟨npar S.C l1, fun r e => ?_⟩
          rw [e, real_inner_smul_left] at l1
          rcases mul_eq_zero.1 l1 with o | o
          exacts [S.rays.ne_zero w (by rw [e, o, zero_smul]), S.Y0 (inner_self_eq_zero.1 o)]
        · exact offA (sub (Finset.mem_erase.2 ⟨e, hw⟩))
      · rintro ⟨c, cs, o⟩
        by_cases e : c = l
        · exact l2 (e ▸ o)
        · exact (mem_off.1 (sub (Finset.mem_erase.2 ⟨e, cs⟩))).1.1 o
    · obtain ⟨n, ws⟩ := Finset.mem_erase.1 hw
      rw [off_symm]
      exact hoff h ws (fun o => p ⟨w, ws, o⟩) fun o => n (uY h ws ls o q)
  have e4 : common x X Y = ((A.filter fun s => P s).filter fun s => Q s).filter fun s => B s := by
    ext s; simp only [Finset.mem_filter, mem_common]
    refine ⟨fun ⟨b, l, ls, hl, sub⟩ => ?_, fun ⟨⟨⟨h, _⟩, _⟩, l, ls, q⟩ => ⟨(mA.1 h).1, l, ls, q, fun w hw => ?_⟩⟩
    · refine ⟨⟨⟨mA.2 ⟨b, fun w hw => ?_⟩, l, ls, hl.1⟩, l, ls, hl.2⟩, l, ls, hl⟩
      by_cases e : w = l
      · subst e; exact ⟨npar S.C hl.2, npar (fun h => S.C (ip0 h)) hl.1⟩
      · exact offA (sub (Finset.mem_erase.2 ⟨e, hw⟩))
    · obtain ⟨n, ws⟩ := Finset.mem_erase.1 hw
      exact hoff h ws (fun o => n (uX h ws ls o q.1)) fun o => n (uY h ws ls o q.2)
  have e5 : singles x X Y = ((A.filter fun s => P s).filter fun s => Q s).filter fun s => ¬B s := by
    ext s; simp only [Finset.mem_filter]
    refine ⟨fun hs => ?_, fun ⟨⟨⟨h, l, ls, p⟩, l', ls', q⟩, r⟩ => ?_⟩
    · obtain ⟨b, l, l', u, e, n, hl, hl', hu⟩ := single_form hs
      obtain ⟨l1, l2⟩ := mem_leaves.1 hl
      obtain ⟨m1, m2⟩ := mem_leaves.1 hl'
      have all : ∀ {T : V → Prop}, T l → T l' → T u → ∀ w ∈ s, T w := fun a b c w hw => by
        rw [e] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have nX : ∀ r : ℝ, x l ≠ r • X := fun r e => by
        rw [e, real_inner_smul_left] at l1
        rcases mul_eq_zero.1 l1 with o | o
        exacts [S.rays.ne_zero l (by rw [e, o, zero_smul]), S.X0 (inner_self_eq_zero.1 o)]
      have nY : ∀ r : ℝ, x l' ≠ r • Y := fun r e => by
        rw [e, real_inner_smul_left] at m1
        rcases mul_eq_zero.1 m1 with o | o
        exacts [S.rays.ne_zero l' (by rw [e, o, zero_smul]), S.Y0 (inner_self_eq_zero.1 o)]
      refine ⟨⟨⟨mA.2 ⟨b, all ⟨nX, npar (fun h => S.C (ip0 h)) l1⟩ ⟨npar S.C m1, nY⟩ (offA hu)⟩, l, by rw [e]; simp, l1⟩, l', by rw [e]; simp, m1⟩, ?_⟩
      rintro ⟨c, cs, o1, o2⟩
      exact all (T := fun c => ⟪x c, X⟫_ℝ = 0 → ⟪x c, Y⟫_ℝ = 0 → False) (fun _ h => l2 h) (fun h _ => m2 h) (fun h _ => (mem_off.1 hu).1.1 h) c cs o1 o2
    · have l2 : ⟪x l, Y⟫_ℝ ≠ 0 := fun o => r ⟨l, ls, p, o⟩
      have m2 : ⟪x l', X⟫_ℝ ≠ 0 := fun o => r ⟨l', ls', o, q⟩
      obtain ⟨u, us, n1, n2⟩ := third (mA.1 h).1 l l'
      exact mem_singles.2 ⟨(mA.1 h).1, l, ls, l', ls', u, us, mem_leaves.2 ⟨p, l2⟩, mem_leaves.2 ⟨q, m2⟩,
        hoff h us (fun o => n1 (uX h us ls o p)) fun o => n2 (uY h us ls' o q)⟩
  have split : ∀ {A B C : Finset (Finset V)} (P : Finset V → Prop), (∀ s, s ∈ B ↔ s ∈ A ∧ P s) → (∀ s, s ∈ C ↔ s ∈ A ∧ ¬P s) → B.card + C.card = A.card :=
    fun {A B C} P hB hC => by
      rw [← Finset.card_filter_add_card_filter_not (s := A) P, show B = A.filter P by ext s; simp [hB], show C = A.filter fun s => ¬P s by ext s; simp [hC]]
  have h1 := split (A := A) (B := A.filter fun s => P s) (C := A.filter fun s => ¬P s) P (by simp) (by simp)
  have h2 := split (A := A.filter fun s => P s) (B := (A.filter fun s => P s).filter fun s => Q s) (C := pairs x X Y) Q (by simp) (by rw [e2]; simp)
  have h3 := split (A := A.filter fun s => ¬P s) (B := pairs x Y X) (C := triples x X Y) Q (by rw [e3]; simp) (by rw [e1]; simp)
  have h4 := split (A := (A.filter fun s => P s).filter fun s => Q s) (B := common x X Y) (C := singles x X Y) B (by rw [e4]; simp) (by rw [e5]; simp)
  omega

end OutsideTwoPlanes
