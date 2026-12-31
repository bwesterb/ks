import SelectedAfterDeletion.Exchange

/-!
# Counting right angles and bases (068b, section 3)

Ordered pairs throughout: a right angle counts twice.
-/

namespace SelectedAfterDeletion

open Classical TriangleRules
open TwoThreefold (bases)

/-! ### Pairs with a common neighbour, for any relation -/

section
variable {α : Type} (r : α → α → Prop)

/-- The degree of `w` inside `W`. -/
noncomputable def dg (W : Finset α) (w : α) : ℕ := {a ∈ W | r w a}.card
/-- The joined ordered pairs inside `W`. -/
noncomputable def ed (W : Finset α) : Finset (α × α) := {q ∈ W ×ˢ W | r q.1 q.2}

variable {r}

lemma mem_ed {W : Finset α} {q : α × α} : q ∈ ed r W ↔ q.1 ∈ W ∧ q.2 ∈ W ∧ r q.1 q.2 := by simp [ed, and_assoc]

lemma card_ed (W : Finset α) : (ed r W).card = ∑ w ∈ W, dg r W w := by
  unfold ed dg
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.card_filter]

/-- Each right angle counts twice. -/
lemma even_ed (hs : ∀ a b, r a b → r b a) (hn : ∀ a, ¬r a a) (W : Finset α) : 2 ∣ (ed r W).card := by
  have : ∑ _q ∈ ed r W, (1 : ZMod 2) = 0 := Finset.sum_involution (fun q _ => (q.2, q.1)) (fun _ _ => by decide) (fun q hq _ e => by
    have h := (mem_ed.1 hq).2.2
    rw [show q.2 = q.1 from (Prod.mk.inj e).1] at h; exact hn _ h) (fun q hq => by
    obtain ⟨h1, h2, h3⟩ := mem_ed.1 hq; exact mem_ed.2 ⟨h2, h1, hs _ _ h3⟩) (fun _ _ => rfl)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact (ZMod.natCast_eq_zero_iff _ _).1 this

/-- **The count of ordered pairs with a common neighbour**; `X`: pairs without one. -/
theorem square_count (W : Finset α) (one : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ∀ w ∈ W, ∀ w' ∈ W, r w a → r w b → r w' a → r w' b → w = w') (X : Finset (α × α))
    (hX : ∀ q ∈ X, q.1 ∈ W ∧ q.2 ∈ W ∧ q.1 ≠ q.2 ∧ ∀ w ∈ W, r w q.1 → r w q.2 → False) :
    ∑ w ∈ W, dg r W w ^ 2 + X.card + W.card ≤ W.card ^ 2 + ∑ w ∈ W, dg r W w := by
  let Y := W.biUnion fun w => ({a ∈ W | r w a} : Finset α).offDiag
  have mY : ∀ q, q ∈ Y ↔ ∃ w ∈ W, (q.1 ∈ W ∧ r w q.1) ∧ (q.2 ∈ W ∧ r w q.2) ∧ q.1 ≠ q.2 := fun q => by simp [Y, Finset.mem_offDiag]
  have cY : Y.card + ∑ w ∈ W, dg r W w = ∑ w ∈ W, dg r W w ^ 2 := by
    rw [Finset.card_biUnion, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.offDiag_card, sq]
      exact Nat.sub_add_cancel (Nat.le_mul_self _)
    · intro w hw w' hw' n
      rw [Function.onFun, Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_offDiag, Finset.mem_filter] at h1 h2
      exact n (one q.1 h1.1.1 q.2 h1.2.1.1 h1.2.2 w hw w' hw' h1.1.2 h1.2.1.2 h2.1.2 h2.2.1.2)
  have dj : Disjoint X Y := Finset.disjoint_left.2 fun q h1 h2 => by
    obtain ⟨w, hw, h3, h4, -⟩ := (mY q).1 h2
    exact (hX q h1).2.2.2 w hw h3.2 h4.2
  have sub : X ∪ Y ⊆ W.offDiag := Finset.union_subset (fun q h => Finset.mem_offDiag.2 ⟨(hX q h).1, (hX q h).2.1, (hX q h).2.2.1⟩) fun q h => by
    obtain ⟨w, hw, h3, h4, n⟩ := (mY q).1 h
    exact Finset.mem_offDiag.2 ⟨h3.1, h4.1, n⟩
  have c := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dj, Finset.offDiag_card, ← sq] at c
  have : W.card ≤ W.card ^ 2 := Nat.le_self_pow two_ne_zero _
  omega

/-- The least sum of squares, by a tangent. -/
lemma tangent (W : Finset α) (d : α → ℕ) (a : ℕ) : (2 * a + 1) * ∑ w ∈ W, d w ≤ ∑ w ∈ W, d w ^ 2 + W.card * (a * (a + 1)) := by
  rw [Finset.mul_sum, Finset.card_eq_sum_ones, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rcases _root_.le_or_gt (d w) a with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; nlinarith
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h; rw [hk]; nlinarith
end

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-! ### Bases and pairs -/

/-- A family of parts of bases with at least two rays each: the pairs inside them are different. -/
lemma pairs_card (h1 : OneCommon G) (T : Finset (Finset V)) (hT : T ⊆ bases G) (P : Finset V) :
    (T.biUnion fun t => ({a ∈ t | a ∈ P} : Finset V).offDiag).card = ∑ t ∈ T, ({a ∈ t | a ∈ P} : Finset V).offDiag.card := by
  refine Finset.card_biUnion fun s hs t ht st => ?_
  rw [Function.onFun, Finset.disjoint_left]
  intro q as at'
  simp only [Finset.mem_offDiag, Finset.mem_filter] at as at'
  exact st (h1.eq_of_two (hT hs) (hT ht) as.2.2 as.1.1 as.2.1.1 at'.1.1 at'.2.1.1)

/-- Three joined rays are a base. -/
lemma base_of_three {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : ({a, b, c} : Finset V) ∈ bases G := mem_bases.2 (SimpleGraph.is3Clique_iff.2 ⟨a, b, c, ab, ac, bc, rfl⟩)

/-- **Rays and bases inside a set `W`** (for `H(u)`): `t` bases inside, right angles `ed`. -/
theorem inside (h1 : OneCommon G) (W : Finset V) :
    ∑ w ∈ W, dg G.Adj W w ^ 2 + W.card ≤ W.card ^ 2 + 6 * ({t ∈ bases G | t ⊆ W} : Finset (Finset V)).card ∧ 6 * ({t ∈ bases G | t ⊆ W} : Finset (Finset V)).card + W.card ≤ W.card ^ 2 := by
  set T : Finset (Finset V) := {t ∈ bases G | t ⊆ W} with hT
  have Tb : T ⊆ bases G := Finset.filter_subset _ _
  let Y := T.biUnion fun t => ({a ∈ t | a ∈ W} : Finset V).offDiag
  have cY : Y.card = 6 * T.card := by
    rw [pairs_card h1 T Tb W, Finset.sum_congr rfl fun t ht => (by
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      rw [Finset.filter_true_of_mem fun a ha => t2 ha, Finset.offDiag_card, (mem_bases.1 t1).card_eq] : ({a ∈ t | a ∈ W} : Finset V).offDiag.card = 6), Finset.sum_const, smul_eq_mul, mul_comm]
  have mY : ∀ q ∈ Y, q.1 ∈ W ∧ q.2 ∈ W ∧ q.1 ≠ q.2 := fun q hq => by
    obtain ⟨t, -, h⟩ := Finset.mem_biUnion.1 hq
    simp only [Finset.mem_offDiag, Finset.mem_filter] at h
    exact ⟨h.1.2, h.2.1.2, h.2.2⟩
  have c := square_count (r := G.Adj) W (fun a _ b _ ab w _ w' _ => h1 a b ab w w') (ed G.Adj W \ Y) fun q hq => by
    obtain ⟨q1, q2⟩ := Finset.mem_sdiff.1 hq
    obtain ⟨a1, a2, a3⟩ := mem_ed.1 q1
    refine ⟨a1, a2, a3.ne, fun w hw k1 k2 => q2 (Finset.mem_biUnion.2 ⟨{w, q.1, q.2}, Finset.mem_filter.2 ⟨base_of_three k1 k2 a3, ?_⟩, ?_⟩)⟩
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [hw, a1, a2]
    · simp only [Finset.mem_offDiag, Finset.mem_filter]
      exact ⟨⟨by simp, a1⟩, ⟨by simp, a2⟩, a3.ne⟩
  have d := Finset.le_card_sdiff Y (ed G.Adj W)
  rw [card_ed, cY] at d
  refine ⟨by omega, ?_⟩
  have := Finset.card_le_card (show Y ⊆ W.offDiag from fun q hq => Finset.mem_offDiag.2 (mY q hq))
  rw [cY, Finset.offDiag_card, ← sq] at this
  have : W.card ≤ W.card ^ 2 := Nat.le_self_pow two_ne_zero _
  omega

/-! ### Bases joined at shared rays: a graph without rings of three or four -/

/-- The bases of `T`, joined to a chosen base `c v` at each shared ray `v`. -/
def star (c : V → Finset V) (s t : Finset V) : Prop := s ≠ t ∧ ∃ v, v ∈ s ∧ v ∈ t ∧ (c v = s ∨ c v = t)

omit [Fintype V] in
lemma star_symm {c : V → Finset V} {s t : Finset V} (h : star c s t) : star c t s := ⟨h.1.symm, by obtain ⟨v, h1, h2, h3⟩ := h.2; exact ⟨v, h2, h1, h3.symm⟩⟩

/-- **`4 (3 t - h)² ≤ t² (t - 1)`** for `t` bases on at most `h` rays. -/
theorem few_bases (hg : SelectionCode.Girth5 (bases G)) (T : Finset (Finset V)) (hT : T ⊆ bases G) (W : Finset V) (hW : ∀ t ∈ T, t ⊆ W) :
    4 * (3 * T.card - W.card) ^ 2 + T.card ^ 2 ≤ T.card ^ 3 := by
  -- a base through each covered ray
  have ex : ∀ v, ∃ s, (∃ t ∈ T, v ∈ t) → s ∈ T ∧ v ∈ s := fun v => by
    by_cases h : ∃ t ∈ T, v ∈ t
    · obtain ⟨t, h1, h2⟩ := h; exact ⟨t, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun k => (h k).elim⟩
  choose c hc using ex
  have uniq : ∀ {s t : Finset V}, s ∈ T → t ∈ T → s ≠ t → ∀ {a b}, a ∈ s → a ∈ t → b ∈ s → b ∈ t → a = b := by
    intro s t hs ht st a b h1 h2 h3 h4
    exact hg.linear _ (hT hs) _ (hT ht) a h1 b h3 h2 h4 st
  have tri : ∀ {s t u : Finset V}, s ∈ T → t ∈ T → u ∈ T → s ≠ t → t ≠ u → u ≠ s → ∀ {a b d}, a ∈ s → a ∈ t → b ∈ t → b ∈ u → d ∈ u → d ∈ s → a = b ∧ b = d := by
    intro s t u hs ht hu st tu us a b d h1 h2 h3 h4 h5 h6
    exact ⟨hg.three s (hT hs) t (hT ht) u (hT hu) a b d h1 h2 h3 h4 h5 h6 st tu us, hg.three t (hT ht) u (hT hu) s (hT hs) b d a h3 h4 h5 h6 h1 h2 tu us st⟩
  -- no ring of three
  have no3 : ∀ s ∈ T, ∀ t ∈ T, ∀ u ∈ T, star c s t → star c t u → star c u s → False := by
    rintro s hs t ht u hu ⟨st, a, a1, a2, a3⟩ ⟨tu, b, b1, b2, b3⟩ ⟨us, d, d1, d2, d3⟩
    obtain ⟨rfl, rfl⟩ := tri hs ht hu st tu us a1 a2 b1 b2 d1 d2
    rcases a3 with e | e <;> rcases b3 with e' | e' <;> rcases d3 with e'' | e'' <;> first
      | exact st (e.symm.trans e') | exact tu (e'.symm.trans e'') | exact us (e''.symm.trans e) | exact st (e''.symm.trans e) | exact tu (e.symm.trans e') | exact us (e'.symm.trans e'')
  -- no ring of four
  have no4 : ∀ r ∈ T, ∀ t ∈ T, r ≠ t → ∀ s ∈ T, ∀ u ∈ T, star c s r → star c s t → star c u r → star c u t → s = u := by
    rintro r hr t ht rt s hs u hu ⟨sr, a, a1, a2, a3⟩ ⟨st, b, b1, b2, b3⟩ ⟨ur, d, d1, d2, d3⟩ ⟨ut, e, e1, e2, e3⟩
    by_contra su
    have all : ∀ z, z ∈ r → z ∈ s → z ∈ t → z ∈ u → False := by
      intro z z1 z2 z3 z4
      have ea := uniq hs hr sr a1 a2 z2 z1
      have eb := uniq hs ht st b1 b2 z2 z3
      have ed := uniq hu hr ur d1 d2 z4 z1
      have ee := uniq hu ht ut e1 e2 z4 z3
      subst ea; subst eb; subst ed; subst ee
      rcases a3 with k | k
      · rcases e3 with k' | k'
        exacts [su (k.symm.trans k'), st (k.symm.trans k')]
      · rcases b3 with k' | k'
        · exact sr (k'.symm.trans k)
        · exact rt (k.symm.trans k')
    by_cases ab : a = b
    · subst ab
      obtain ⟨k, k'⟩ := tri hr ht hu rt ut.symm ur a2 b2 e2 e1 d1 d2
      exact all a a2 a1 b2 (k ▸ e1)
    by_cases be : b = e
    · subst be
      obtain ⟨k, k'⟩ := tri hs hu hr su ur sr.symm b1 e1 d1 d2 a2 a1
      exact all b (k ▸ d2) b1 b2 e1
    by_cases ed : e = d
    · subst ed
      obtain ⟨k, k'⟩ := tri hr ht hs rt st.symm sr d2 e2 b2 b1 a1 a2
      exact all e d2 (k ▸ b1) e2 e1
    by_cases da : d = a
    · subst da
      obtain ⟨k, k'⟩ := tri hs hu ht su ut st.symm a1 d1 e1 e2 b2 b1
      exact all d d2 a1 (k ▸ e2) d1
    rcases hg.four r (hT hr) s (hT hs) t (hT ht) u (hT hu) a b e d a2 a1 b1 b2 e2 e1 d1 d2 ab be ed da with k | k
    · subst k; exact all a a2 a1 e2 e1
    · subst k; exact all b d2 b1 b2 d1
  have cnt := square_count (r := star c) T (fun r hr t ht rt s hs u hu h1 h2 h3 h4 => no4 r hr t ht rt s hs u hu h1 h2 h3 h4) (ed (star c) T) fun q hq => by
    obtain ⟨q1, q2, q3⟩ := mem_ed.1 hq
    exact ⟨q1, q2, q3.1, fun w hw k1 k2 => no3 w hw q.1 q1 q.2 q2 k1 q3 (star_symm k2)⟩
  rw [card_ed] at cnt
  -- number of joined pairs
  have low : 2 * (3 * T.card) ≤ (ed (star c) T).card + 2 * W.card := by
    let thr : V → Finset (Finset V) := fun v => {t ∈ T | v ∈ t}
    have s3 : 3 * T.card = ∑ v ∈ W, (thr v).card := by
      simp only [thr, Finset.card_filter]
      rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [← Finset.card_filter, ← (mem_bases.1 (hT ht)).card_eq]
      congr 1; ext v; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hW t ht h, h⟩, fun h => h.2⟩
    let P : V → Finset (Finset V × Finset V) := fun v => ((thr v).erase (c v)).image (fun t => (c v, t)) ∪ ((thr v).erase (c v)).image fun t => (t, c v)
    have mP : ∀ v q, q ∈ P v → (q.1 ∈ T ∧ q.2 ∈ T) ∧ q.1 ≠ q.2 ∧ v ∈ q.1 ∧ v ∈ q.2 ∧ (c v = q.1 ∨ c v = q.2) := by
      intro v q hq
      rcases Finset.mem_union.1 hq with h | h <;> obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h <;> obtain ⟨n, ht⟩ := Finset.mem_erase.1 ht <;> obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht <;>
        obtain ⟨c1, c2⟩ := hc v ⟨t, t1, t2⟩
      exacts [⟨⟨c1, t1⟩, n.symm, c2, t2, Or.inl rfl⟩, ⟨⟨t1, c1⟩, n, t2, c2, Or.inr rfl⟩]
    have cP : ∀ v, 2 * (thr v).card ≤ (P v).card + 2 := by
      intro v
      have dj : Disjoint (((thr v).erase (c v)).image fun t => (c v, t)) (((thr v).erase (c v)).image fun t => (t, c v)) := Finset.disjoint_left.2 fun q h1 h2 => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨t', ht', e⟩ := Finset.mem_image.1 h2
        exact Finset.ne_of_mem_erase ht (Prod.mk.inj e).2.symm
      have e : (P v).card = 2 * ((thr v).erase (c v)).card := by
        rw [Finset.card_union_of_disjoint dj, Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).2, Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).1]; ring
      have := Finset.pred_card_le_card_erase (s := thr v) (a := c v)
      omega
    have sub : W.biUnion P ⊆ ed (star c) T := fun q hq => by
      obtain ⟨v, -, h⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := mP v q h
      exact mem_ed.2 ⟨h1, h2, h3, v, h4, h5, h6⟩
    have cU : (W.biUnion P).card = ∑ v ∈ W, (P v).card := Finset.card_biUnion fun v _ w _ vw => by
      rw [Function.onFun, Finset.disjoint_left]
      intro q h1 h2
      obtain ⟨⟨a1, a2⟩, a3, a4, a5, -⟩ := mP v q h1
      obtain ⟨-, -, b4, b5, -⟩ := mP w q h2
      exact vw (uniq a1 a2 a3 a4 a5 b4 b5)
    have := Finset.card_le_card sub
    rw [cU] at this
    have k := Finset.sum_le_sum fun v (_ : v ∈ W) => cP v
    rw [← Finset.mul_sum, ← s3, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at k
    omega
  rw [card_ed] at low
  have cs := sq_sum_le_card_mul_sum_sq (s := T) (f := dg (star c) T)
  set e := ∑ s ∈ T, dg (star c) T s
  set z := ∑ s ∈ T, dg (star c) T s ^ 2
  have h2 : 2 * (3 * T.card - W.card) ≤ e := by omega
  have h3 : (2 * (3 * T.card - W.card)) ^ 2 ≤ e ^ 2 := Nat.pow_le_pow_left h2 2
  have h4 : z + T.card ≤ T.card ^ 2 := by omega
  have h5 := Nat.mul_le_mul_left T.card h4
  nlinarith

end SelectedAfterDeletion
