import SevenStarts.Blocks

/-!
# The largest number of right angles among at most twelve rays

A graph without a ring of four on `d` vertices has at most `f(d)` = 0, 0, 1, 3, 4, 6, 7, 9, 11, 13, 16, 18, 21
edges (`d = 1, …, 12`; `le_ff`).  To 6 this is in `SevenStarts`.  Then: a vertex with the fewest neighbours is
removed, so the graphs with many edges on `k+1` vertices come from such graphs on `k` vertices.  `L k` lists
them up to names; the lists and the renamings `Z k` are data written by `num/lists.py`, and `chk` tests them by
kernel computation (`Valid.step`: the test is sound).  7, 10 and 12 follow from 6, 9 and 11 by averages.
-/

namespace SixStarts

open Classical NoFourfold SevenStarts

/-! ### The test -/

def row (R : List ℕ) (i : ℕ) : ℕ := R.getD i 0
def cnt (k r : ℕ) : ℕ := (List.range k).countP r.testBit
def tot (k : ℕ) (R : List ℕ) : ℕ := ((List.range k).map fun i => cnt k (row R i)).sum
/-- One more vertex `k`, joined to the vertices in the binary number `r`. -/
def child (k : ℕ) (R : List ℕ) (r : ℕ) : List ℕ :=
  (List.range (k + 1)).map fun i => if i < k then row R i ||| (if r.testBit i then 2 ^ k else 0) else r
def okay (k : ℕ) (R : List ℕ) (r : ℕ) : Bool :=
  (List.range k).all fun a => !r.testBit a || (List.range a).all fun b => !r.testBit b || (row R a &&& row R b) == 0
def kids (k e : ℕ) (R : List ℕ) : List ℕ := (List.range (2 ^ k)).filter fun r =>
  okay k R r && (decide (cnt k r * (k + 1) ≤ tot k R + 2 * cnt k r) && decide (2 * e ≤ tot k R + 2 * cnt k r))
/-- `R'` is `c` with the names changed by `p`. -/
def fit (k : ℕ) (c R' p : List ℕ) : Bool :=
  ((List.range k).all fun i => decide (row p i < k) && (List.range i).all fun j => !(row p i == row p j)) &&
  (List.range k).all fun i => (List.range k).all fun j =>
    (row R' i).testBit j == (row c (row p i)).testBit (row p j)
def allZip {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: l, b :: m => f a b && allZip f l m
  | _, _ => false
def chk (k e : ℕ) (L L' : List (List ℕ)) (Z : List (List (ℕ × List ℕ))) : Bool :=
  allZip (fun R z => allZip (fun r q => decide (q.1 < L'.length) && fit (k + 1) (child k R r) (L'.getD q.1 []) q.2)
    (kids k e R) z) L Z

lemma allZip_mem {α β : Type} {f : α → β → Bool} : ∀ {l : List α} {m : List β}, allZip f l m = true →
    ∀ a ∈ l, ∃ b, f a b = true
  | [], _, _, a, ha => by simp at ha
  | a :: l, [], h, _, _ => by simp [allZip] at h
  | a :: l, b :: m, h, x, hx => by
    simp only [allZip, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, h.1⟩
    · exact allZip_mem h.2 x hx

/-! ### Its meaning -/

variable {V : Type} {G : SimpleGraph V}

/-- `R` is the table of the graph on `W`, for the names `f 0, …, f (k-1)`. -/
def Rep (G : SimpleGraph V) (k : ℕ) (R : List ℕ) (W : Finset V) (f : ℕ → V) : Prop :=
  (∀ i < k, ∀ j < k, f i = f j → i = j) ∧ (Finset.range k).image f = W ∧
    ∀ i < k, ∀ j < k, (row R i).testBit j = decide (G.Adj (f i) (f j))

/-- `L` contains every graph on `k` vertices without a ring of four that has at least `e` edges. -/
def Valid (k e : ℕ) (L : List (List ℕ)) : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), NoSquare G → ∀ W : Finset V, W.card = k → 2 * e ≤ pairs G W W →
    ∃ R ∈ L, ∃ f, Rep G k R W f

/-- The neighbours of `v` in `W`. -/
noncomputable def dg (G : SimpleGraph V) (W : Finset V) (v : V) : ℕ := (W.filter fun b => G.Adj v b).card

lemma pairs_dg (P Q : Finset V) : pairs G P Q = ∑ v ∈ P, dg G Q v := by
  unfold pairs dg; simp only [Finset.card_filter]

lemma Rep.cnt_eq {k : ℕ} {R : List ℕ} {W : Finset V} {f : ℕ → V} (h : Rep G k R W f) {r : ℕ} {v : V}
    (hr : ∀ i < k, r.testBit i = decide (G.Adj v (f i))) : cnt k r = dg G W v := by
  have h1 : cnt k r = ((Finset.range k).filter fun i => G.Adj v (f i)).card := by
    unfold cnt
    rw [List.countP_eq_length_filter, Finset.card_def]
    show _ = Multiset.card (Multiset.filter _ (Multiset.range k))
    rw [Multiset.range, Multiset.filter_coe, Multiset.coe_card]
    congr 1
    refine List.filter_congr fun i hi => ?_
    rw [hr i (List.mem_range.1 hi)]
  rw [h1, dg, ← h.2.1, Finset.filter_image, Finset.card_image_of_injOn]
  intro i hi j hj e
  exact h.1 i (by simpa using (Finset.mem_filter.1 hi).1) j (by simpa using (Finset.mem_filter.1 hj).1) e

lemma Rep.tot_eq {k : ℕ} {R : List ℕ} {W : Finset V} {f : ℕ → V} (h : Rep G k R W f) :
    tot k R = pairs G W W := by
  have h1 : tot k R = ∑ i ∈ Finset.range k, cnt k (row R i) := by
    unfold tot; simp [Finset.sum, Finset.range, Multiset.range]
  rw [h1, pairs_dg]
  rw [Finset.sum_congr h.2.1.symm fun _ _ => rfl, Finset.sum_image fun i hi j hj e => h.1 i (by simpa using hi) j (by simpa using hj) e]
  exact Finset.sum_congr rfl fun i hi => h.cnt_eq fun j hj => h.2.2 i (by simpa using hi) j hj

lemma pairs_erase {W : Finset V} {v : V} (hv : v ∈ W) :
    pairs G W W = pairs G (W.erase v) (W.erase v) + 2 * dg G (W.erase v) v ∧ dg G W v = dg G (W.erase v) v := by
  have e1 : ∀ u, dg G W u = dg G (W.erase v) u + if G.Adj u v then 1 else 0 := fun u => by
    unfold dg; simp only [Finset.card_filter]; rw [← Finset.sum_erase_add _ _ hv]
  refine ⟨?_, by rw [e1]; simp⟩
  rw [pairs_dg, ← Finset.sum_erase_add _ _ hv, e1 v, pairs_dg]
  simp only [e1, Finset.sum_add_distrib, G.loopless.irrefl, ite_false]
  have : (∑ x ∈ W.erase v, if G.Adj x v then 1 else 0) = dg G (W.erase v) v := by
    unfold dg; rw [Finset.card_filter]; exact Finset.sum_congr rfl fun x _ => by rw [G.adj_comm]
  rw [this]; simp; ring

lemma pairs_two (W : Finset V) : ∃ m, pairs G W W = 2 * m := by
  induction W using Finset.induction_on with
  | empty => exact ⟨0, by simp [pairs]⟩
  | insert v W hv ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + dg G W v, ?_⟩
    rw [(pairs_erase (Finset.mem_insert_self v W)).1, Finset.erase_insert hv, hm]; ring

/-- A vertex with few neighbours. -/
lemma few {W : Finset V} {k : ℕ} (hW : W.card = k + 1) : ∃ v ∈ W, dg G W v * (k + 1) ≤ pairs G W W := by
  by_contra h
  push Not at h
  have hne : W.Nonempty := Finset.card_pos.1 (by omega)
  have := Finset.sum_lt_sum_of_nonempty hne h
  rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul, ← pairs_dg, hW, mul_comm] at this
  exact lt_irrefl _ this

lemma okay_of (hN : NoSquare G) {k : ℕ} {R : List ℕ} {W : Finset V} {f : ℕ → V} (h : Rep G k R W f)
    (hb : ∀ i < k, row R i < 2 ^ k) {r : ℕ} {v : V} (hv : v ∉ W)
    (hr : ∀ i < k, r.testBit i = decide (G.Adj v (f i))) : okay k R r = true := by
  have mem : ∀ i < k, f i ∈ W := fun i hi => h.2.1 ▸ Finset.mem_image_of_mem f (Finset.mem_range.2 hi)
  simp only [okay, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  intro a ha
  by_cases h1 : r.testBit a = true
  swap
  · exact Or.inl (by simpa using h1)
  refine Or.inr fun b hb' => ?_
  by_cases h2 : r.testBit b = true
  swap
  · exact Or.inl (by simpa using h2)
  refine Or.inr (Nat.eq_of_testBit_eq fun j => ?_)
  rw [Nat.zero_testBit, Nat.testBit_and]
  by_contra h3
  simp only [Bool.not_eq_false, Bool.and_eq_true] at h3
  have hj : j < k := by
    by_contra hj
    have := Nat.testBit_lt_two_pow ((hb a ha).trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj)))
    rw [this] at h3; exact absurd h3.1 (by simp)
  have hbk : b < k := hb'.trans ha
  rw [h.2.2 a ha j hj, h.2.2 b hbk j hj] at h3
  rw [hr a ha] at h1; rw [hr b hbk] at h2
  simp only [decide_eq_true_eq] at h1 h2 h3
  rcases hN v (f a) (f j) (f b) h1 h3.1 h3.2.symm h2.symm with e | e
  · exact hv (e ▸ mem j hj)
  · exact absurd (h.1 a ha b hbk e) (by omega)

/-- **The test is sound.** -/
theorem Valid.step {k e e' : ℕ} {L L' : List (List ℕ)} {Z : List (List (ℕ × List ℕ))} (h : Valid k e L)
    (hb : (L.all fun R => (List.range k).all fun i => decide (row R i < 2 ^ k)) = true)
    (hm : ∀ m c, e' ≤ m → c * (k + 1) ≤ 2 * m → e ≤ m - c) (hc : chk k e' L L' Z = true) :
    Valid (k + 1) e' L' := by
  intro V G hN W hW he
  obtain ⟨v, hv, hd⟩ := few (G := G) hW
  obtain ⟨p1, p2⟩ := pairs_erase (G := G) hv
  obtain ⟨m, m2⟩ := pairs_two (G := G) W
  set W0 := W.erase v with hW0
  have hv0 : v ∉ W0 := Finset.notMem_erase v W
  obtain ⟨R, hR, f, hf⟩ := h G hN W0 (by rw [hW0, Finset.card_erase_of_mem hv]; omega) (by
    have := hm m (dg G W v) (by omega) (by omega)
    have : dg G W v ≤ m := by omega
    omega)
  let r := Nat.ofBits fun i : Fin k => decide (G.Adj v (f i))
  have hr : ∀ i < k, r.testBit i = decide (G.Adj v (f i)) := fun i hi => Nat.testBit_ofBits_lt _ i hi
  have hb' : ∀ i < k, row R i < 2 ^ k := by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hb; exact hb R hR
  have hk : r ∈ kids k e' R := by
    refine List.mem_filter.2 ⟨List.mem_range.2 (Nat.ofBits_lt_two_pow _), ?_⟩
    rw [okay_of hN hf hb' hv0 hr, hf.cnt_eq hr, hf.tot_eq]
    simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    rw [← p1, ← p2]
    exact ⟨hd, he⟩
  obtain ⟨z, hz⟩ := allZip_mem hc R hR
  obtain ⟨⟨n, p⟩, hq⟩ := allZip_mem hz r hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨hn, hq⟩ := hq
  refine ⟨L'.getD n [], by rw [List.getD_eq_getElem _ _ hn]; exact List.getElem_mem hn, ?_⟩
  simp only [fit, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at hq
  obtain ⟨q1, q2⟩ := hq
  -- names for the child
  let g : ℕ → V := fun i => if i < k then f i else v
  have gW : ∀ i < k, g i ∈ W0 := fun i hi => by
    simp only [g, hi, ite_true]; exact hf.2.1 ▸ Finset.mem_image_of_mem f (Finset.mem_range.2 hi)
  have g1 : ∀ i < k + 1, ∀ j < k + 1, g i = g j → i = j := by
    intro i hi j hj hij
    by_cases a : i < k <;> by_cases b : j < k
    · simp only [g, a, b, ite_true] at hij; exact hf.1 i a j b hij
    · have := gW i a; rw [hij] at this; simp only [g, b, ite_false] at this; exact absurd this hv0
    · have := gW j b; rw [← hij] at this; simp only [g, a, ite_false] at this; exact absurd this hv0
    · omega
  have g2 : ∀ i < k + 1, ∀ j < k + 1, (row (child k R r) i).testBit j = decide (G.Adj (g i) (g j)) := by
    intro i hi j hj
    have e1 : row (child k R r) i =
        if i < k then row R i ||| (if r.testBit i then 2 ^ k else 0) else r := by
      unfold row child
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]; rfl
    rw [e1]
    by_cases a : i < k <;> by_cases b : j < k
    · simp only [g, a, b, ite_true, Nat.testBit_or, hf.2.2 i a j b]
      have : (if r.testBit i = true then 2 ^ k else 0).testBit j = false := by
        split_ifs
        · rw [Nat.testBit_two_pow]; simp; omega
        · simp
      rw [this, Bool.or_false]
    · obtain rfl : j = k := by omega
      simp only [g, a, ite_true, Nat.testBit_or, lt_irrefl, ite_false]
      rw [Nat.testBit_lt_two_pow (hb' i a), Bool.false_or, hr i a]
      by_cases c : G.Adj v (f i)
      · simp [c, c.symm]
      · have : ¬G.Adj (f i) v := fun h => c h.symm
        simp [c, this]
    · simp only [g, a, b, ite_true, ite_false]; exact hr j b
    · obtain rfl : j = k := by omega
      obtain rfl : i = j := by omega
      simp only [g, lt_irrefl, ite_false]
      rw [Nat.testBit_lt_two_pow (Nat.ofBits_lt_two_pow _)]; simp
  have inj : ∀ i < k + 1, ∀ j < k + 1, g (row p i) = g (row p j) → i = j := by
    intro i hi j hj hij
    have e := g1 _ (q1 i hi).1 _ (q1 j hj).1 hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e.symm ((q1 j hj).2 i h)
    · exact h
    · exact absurd e ((q1 i hi).2 j h)
  refine ⟨fun i => g (row p i), inj, ?_, fun i hi j hj => ?_⟩
  · refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
      have := (q1 i (Finset.mem_range.1 hi)).1
      by_cases a : row p i < k
      · exact Finset.mem_of_mem_erase (gW _ a)
      · simp only [g, a, ite_false]; exact hv
    · rw [Finset.card_image_of_injOn fun i hi j hj e => inj i (by simpa using hi) j (by simpa using hj) e,
        Finset.card_range, hW]
  · rw [q2 i hi j hj, g2 _ (q1 i hi).1 _ (q1 j hj).1]

lemma valid_one : Valid 1 0 [[0]] := by
  intro V G _ W hW _
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hW
  refine ⟨[0], by simp, fun _ => v, fun i hi j hj _ => by omega, by simp, fun i hi j hj => ?_⟩
  obtain rfl : i = 0 := by omega
  simp [row]

/-! ### The lists (data) -/

/-- The graph with one vertex. -/
def L1 : List (List ℕ) := [[0]]

/-- Graphs on 2 vertices with at least 1 edges and no ring of four, up to names. -/
def L2 : List (List ℕ) := [[2, 1]]
def Z2 : List (List (ℕ × List ℕ)) := [[(0, [0, 1])]]

/-- Graphs on 3 vertices with at least 2 edges and no ring of four, up to names. -/
def L3 : List (List ℕ) := [[6, 1, 1], [6, 5, 3]]
def Z3 : List (List (ℕ × List ℕ)) := [[(0, [0, 1, 2]), (0, [1, 0, 2]), (1, [0, 1, 2])]]

/-- Graphs on 4 vertices with at least 3 edges and no ring of four, up to names. -/
def L4 : List (List ℕ) := [[14, 1, 1, 1], [6, 9, 1, 2], [14, 9, 1, 3], [6, 5, 3, 0]]
def Z4 : List (List (ℕ × List ℕ)) := [[(0, [0, 1, 2, 3]), (1, [0, 1, 2, 3]), (2, [0, 1, 2, 3]), (1, [0, 2, 1, 3]), (2, [0, 2, 1, 3])],
  [(3, [0, 1, 2, 3]), (2, [0, 1, 3, 2]), (2, [1, 0, 3, 2]), (2, [2, 0, 3, 1])]]

/-- Graphs on 5 vertices with at least 5 edges and no ring of four, up to names. -/
def L5 : List (List ℕ) := [[30, 17, 1, 1, 3], [22, 25, 1, 2, 3], [22, 9, 17, 2, 5], [6, 9, 17, 18, 12], [30, 9, 17, 3, 5]]
def Z5 : List (List (ℕ × List ℕ)) := [[(0, [0, 1, 2, 3, 4]), (0, [0, 2, 1, 3, 4]), (0, [0, 3, 1, 2, 4])],
  [(1, [0, 1, 2, 3, 4]), (2, [0, 1, 2, 3, 4]), (2, [1, 0, 3, 2, 4]), (3, [0, 1, 2, 3, 4])],
  [(0, [0, 1, 2, 4, 3]), (1, [0, 1, 2, 4, 3]), (2, [0, 2, 1, 4, 3]), (4, [0, 1, 2, 3, 4]), (1, [0, 3, 2, 4, 1])],
  [(2, [0, 4, 1, 3, 2]), (2, [1, 4, 0, 3, 2]), (2, [2, 4, 0, 3, 1])]]

/-- Graphs on 6 vertices with at least 7 edges and no ring of four, up to names. -/
def L6 : List (List ℕ) := [[62, 17, 33, 1, 3, 5], [54, 25, 33, 2, 3, 5], [22, 25, 33, 34, 3, 12], [22, 41, 17, 34, 5, 10]]
def Z6 : List (List (ℕ × List ℕ)) := [[(0, [0, 1, 2, 3, 4, 5]), (0, [0, 1, 3, 2, 4, 5])],
  [(1, [0, 1, 2, 3, 4, 5]), (1, [1, 0, 3, 2, 4, 5]), (2, [0, 1, 2, 3, 4, 5])],
  [(1, [0, 1, 2, 3, 5, 4]), (3, [0, 1, 2, 3, 4, 5]), (2, [0, 2, 1, 5, 4, 3]), (2, [0, 4, 1, 5, 2, 3])],
  [(2, [0, 1, 2, 3, 5, 4]), (2, [0, 2, 1, 4, 5, 3]), (2, [1, 3, 0, 4, 5, 2]), (2, [2, 4, 0, 3, 5, 1]), (2, [3, 4, 1, 2, 5, 0])],
  [(0, [0, 1, 2, 5, 3, 4]), (1, [0, 1, 2, 5, 3, 4]), (1, [0, 2, 1, 5, 4, 3]), (1, [0, 3, 2, 5, 1, 4]), (1, [0, 4, 1, 5, 2, 3])]]

/-- Graphs on 7 vertices with at least 9 edges and no ring of four, up to names. -/
def L7 : List (List ℕ) := [[126, 17, 33, 65, 3, 5, 9], [54, 89, 33, 66, 3, 5, 10], [54, 25, 97, 66, 3, 5, 12], [22, 25, 97, 34, 3, 76, 36], [22, 25, 33, 34, 67, 76, 48]]
def Z7 : List (List (ℕ × List ℕ)) := [[(0, [0, 1, 2, 3, 4, 5, 6])],
  [(1, [0, 1, 2, 3, 4, 5, 6]), (2, [0, 1, 2, 3, 4, 5, 6]), (2, [0, 1, 5, 3, 4, 2, 6])],
  [(2, [0, 1, 2, 3, 4, 6, 5]), (2, [1, 0, 3, 2, 4, 6, 5]), (3, [0, 1, 2, 3, 4, 5, 6]), (3, [1, 0, 3, 2, 4, 5, 6]), (4, [0, 1, 2, 3, 4, 5, 6])],
  [(1, [0, 1, 2, 3, 6, 4, 5]), (3, [0, 2, 1, 6, 4, 3, 5]), (3, [0, 4, 1, 6, 2, 3, 5]), (3, [0, 2, 1, 6, 4, 5, 3]), (3, [0, 4, 1, 6, 2, 5, 3])]]

/-- Graphs on 8 vertices with at least 11 edges and no ring of four, up to names. -/
def L8 : List (List ℕ) := [[54, 89, 161, 194, 3, 5, 10, 12], [54, 25, 97, 194, 3, 133, 12, 40], [54, 25, 97, 194, 3, 5, 140, 72], [22, 25, 97, 34, 131, 204, 36, 48], [22, 25, 97, 34, 131, 76, 164, 80]]
def Z8 : List (List (ℕ × List ℕ)) := [[],
  [(0, [0, 1, 2, 3, 4, 5, 6, 7]), (0, [0, 1, 5, 3, 4, 2, 6, 7]), (0, [0, 1, 2, 6, 4, 5, 3, 7]), (0, [0, 1, 5, 6, 4, 2, 3, 7])],
  [(0, [0, 1, 2, 3, 4, 5, 7, 6]), (1, [0, 1, 2, 3, 4, 5, 6, 7]), (0, [0, 2, 1, 6, 5, 4, 7, 3]), (2, [0, 1, 2, 3, 4, 5, 6, 7]), (1, [0, 2, 1, 6, 5, 4, 3, 7])],
  [(0, [0, 2, 1, 5, 7, 4, 6, 3]), (2, [1, 0, 3, 2, 4, 7, 5, 6]), (2, [5, 2, 3, 0, 6, 7, 1, 4]), (3, [0, 1, 2, 3, 4, 5, 6, 7]), (3, [2, 5, 0, 3, 6, 1, 4, 7]), (4, [0, 1, 2, 3, 4, 5, 6, 7])],
  [(1, [0, 2, 1, 5, 7, 4, 3, 6]), (1, [1, 3, 0, 5, 7, 4, 2, 6]), (3, [0, 1, 2, 3, 4, 5, 7, 6]), (3, [1, 0, 3, 2, 4, 5, 7, 6]), (1, [4, 6, 0, 5, 7, 1, 2, 3]), (3, [4, 0, 6, 2, 1, 5, 7, 3])]]

/-- Graphs on 9 vertices with at least 13 edges and no ring of four, up to names. -/
def L9 : List (List ℕ) := [[54, 89, 161, 450, 3, 261, 10, 12, 40], [54, 89, 161, 194, 3, 261, 266, 12, 96], [54, 89, 417, 194, 3, 5, 10, 268, 132], [54, 89, 161, 194, 259, 5, 10, 268, 144], [54, 25, 97, 450, 3, 133, 268, 40, 72], [54, 25, 97, 194, 259, 133, 268, 40, 80], [310, 25, 97, 194, 3, 5, 140, 328, 129], [54, 25, 97, 194, 259, 5, 140, 328, 144], [22, 281, 97, 34, 131, 204, 292, 48, 66], [22, 25, 97, 290, 131, 76, 164, 336, 136]]
def Z9 : List (List (ℕ × List ℕ)) := [[(0, [0, 1, 2, 3, 4, 5, 6, 7, 8]), (0, [1, 0, 3, 2, 4, 6, 5, 7, 8]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8]), (2, [0, 1, 2, 3, 4, 5, 6, 7, 8]), (2, [1, 0, 3, 2, 4, 6, 5, 7, 8]), (3, [0, 1, 2, 3, 4, 5, 6, 7, 8])],
  [(0, [0, 1, 2, 3, 4, 5, 8, 6, 7]), (3, [0, 2, 1, 6, 5, 4, 8, 3, 7]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8]), (5, [0, 1, 2, 3, 4, 5, 6, 7, 8]), (4, [0, 1, 5, 3, 4, 2, 7, 6, 8]), (5, [0, 1, 5, 3, 4, 2, 7, 6, 8]), (3, [0, 5, 1, 7, 2, 4, 8, 3, 6])],
  [(2, [1, 0, 3, 2, 4, 8, 5, 6, 7]), (4, [0, 1, 2, 3, 4, 5, 6, 8, 7]), (2, [2, 0, 6, 1, 5, 8, 4, 3, 7]), (4, [0, 2, 1, 6, 5, 4, 3, 8, 7]), (6, [0, 1, 2, 3, 4, 5, 6, 7, 8]), (7, [0, 1, 2, 3, 4, 5, 6, 7, 8]), (7, [0, 2, 1, 6, 5, 4, 3, 7, 8])],
  [(0, [0, 2, 1, 5, 8, 4, 6, 3, 7]), (4, [1, 3, 0, 5, 8, 4, 2, 7, 6]), (6, [5, 2, 3, 0, 6, 8, 1, 4, 7]), (8, [0, 1, 2, 3, 4, 5, 6, 7, 8]), (8, [0, 4, 2, 7, 1, 5, 6, 3, 8]), (4, [4, 7, 0, 5, 8, 1, 2, 3, 6]), (6, [5, 2, 7, 0, 6, 8, 4, 1, 3])],
  [(1, [0, 2, 1, 5, 8, 4, 6, 3, 7]), (7, [1, 0, 3, 2, 4, 8, 5, 6, 7]), (7, [5, 2, 3, 0, 6, 8, 1, 4, 7]), (8, [0, 4, 2, 8, 1, 5, 6, 3, 7]), (8, [0, 1, 2, 8, 4, 6, 5, 7, 3]), (9, [0, 1, 2, 3, 4, 5, 6, 7, 8]), (7, [4, 0, 7, 2, 1, 8, 6, 5, 3]), (7, [6, 2, 7, 0, 5, 8, 4, 1, 3])]]

/-- Graphs on 10 vertices with at least 16 edges and no ring of four, up to names. -/
def L10 : List (List ℕ) := [[54, 89, 161, 194, 515, 261, 266, 524, 608, 400], [54, 25, 97, 194, 259, 517, 140, 840, 656, 416]]
def Z10 : List (List (ℕ × List ℕ)) := [[],
  [(0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])], [],
  [(0, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8])], [],
  [(0, [0, 4, 2, 8, 1, 5, 9, 6, 7, 3]), (0, [0, 5, 1, 7, 2, 4, 9, 3, 8, 6])], [],
  [(1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])], [],
  [(0, [0, 2, 1, 5, 9, 4, 6, 3, 7, 8])]]

/-- Graphs on 11 vertices with at least 19 edges and no ring of four, up to names. -/
def L11 : List (List ℕ) := []
def Z11 : List (List (ℕ × List ℕ)) := [[], []]

/-! ### The computation -/

set_option maxRecDepth 100000

lemma v2 : Valid 2 1 L2 := valid_one.step (Z := Z2) (by decide +kernel) (by omega) (by decide +kernel)
lemma v3 : Valid 3 2 L3 := v2.step (Z := Z3) (by decide +kernel) (by omega) (by decide +kernel)
lemma v4 : Valid 4 3 L4 := v3.step (Z := Z4) (by decide +kernel) (by omega) (by decide +kernel)
lemma v5 : Valid 5 5 L5 := v4.step (Z := Z5) (by decide +kernel) (by omega) (by decide +kernel)
lemma v6 : Valid 6 7 L6 := v5.step (Z := Z6) (by decide +kernel) (by omega) (by decide +kernel)
lemma v7 : Valid 7 9 L7 := v6.step (Z := Z7) (by decide +kernel) (by omega) (by decide +kernel)
lemma v8 : Valid 8 11 L8 := v7.step (Z := Z8) (by decide +kernel) (by omega) (by decide +kernel)
lemma v9 : Valid 9 13 L9 := v8.step (Z := Z9) (by decide +kernel) (by omega) (by decide +kernel)
lemma v10 : Valid 10 16 L10 := v9.step (Z := Z10) (by decide +kernel) (by omega) (by decide +kernel)
/-- None on 8 vertices with 12 edges, on 9 with 14, on 11 with 19. -/
lemma none8 : Valid 8 12 [] := v7.step (Z := L7.map fun _ => []) (by decide +kernel) (by omega) (by decide +kernel)
lemma none9 : Valid 9 14 [] := v8.step (Z := L8.map fun _ => []) (by decide +kernel) (by omega) (by decide +kernel)
lemma none11 : Valid 11 19 [] :=
  v10.step (Z := L10.map fun _ => []) (by decide +kernel) (by omega) (by decide +kernel)

/-- The table `f(d)` of math-model 034b, `d ≤ 12`. -/
def ff : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 7 | 7 => 9 | 8 => 11 | 9 => 13 | 10 => 16
  | 11 => 18 | _ => 21

/-- Averages: a bound for `k` vertices gives one for `k + 1`. -/
lemma average {k F F' : ℕ} (h : ∀ W : Finset V, W.card = k → pairs G W W ≤ 2 * F)
    (hm : ∀ m c, c * (k + 1) ≤ 2 * m → m ≤ F + c → m ≤ F') {W : Finset V} (hW : W.card = k + 1) :
    pairs G W W ≤ 2 * F' := by
  obtain ⟨v, hv, hd⟩ := few (G := G) hW
  obtain ⟨p1, p2⟩ := pairs_erase (G := G) hv
  obtain ⟨m, m2⟩ := pairs_two (G := G) W
  have := h (W.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)
  have := hm m (dg G W v) (by omega) (by omega)
  omega

lemma none_le {k e : ℕ} (h : Valid k (e + 1) []) (hN : NoSquare G) {W : Finset V} (hW : W.card = k) :
    pairs G W W ≤ 2 * e := by
  by_contra hc
  obtain ⟨m, m2⟩ := pairs_two (G := G) W
  obtain ⟨R, hR, -⟩ := h G hN W hW (by omega)
  simp at hR

/-- **At most `f(d)` pairs** in a set of `d ≤ 12` vertices without a ring of four. -/
theorem le_ff (hN : NoSquare G) {W : Finset V} (h12 : W.card ≤ 12) : pairs G W W ≤ 2 * ff W.card := by
  have h7 : ∀ W : Finset V, W.card = 7 → pairs G W W ≤ 2 * 9 := fun W hW =>
    average (F := 7) (fun U hU => by simpa [hU, tbl] using pairs_le hN (U := U) (by omega)) (by omega) hW
  have h9 : ∀ W : Finset V, W.card = 9 → pairs G W W ≤ 2 * 13 := fun W hW => none_le none9 hN hW
  have h10 : ∀ W : Finset V, W.card = 10 → pairs G W W ≤ 2 * 16 := fun W hW => average h9 (by omega) hW
  have h11 : ∀ W : Finset V, W.card = 11 → pairs G W W ≤ 2 * 18 := fun W hW => none_le none11 hN hW
  by_cases h6 : W.card ≤ 6
  · have := pairs_le hN h6
    generalize W.card = d at *
    interval_cases d <;> exact this
  · have c : W.card = 7 ∨ W.card = 8 ∨ W.card = 9 ∨ W.card = 10 ∨ W.card = 11 ∨ W.card = 12 := by omega
    rcases c with c | c | c | c | c | c <;> rw [c]
    · exact h7 W c
    · exact none_le none8 hN c
    · exact h9 W c
    · exact h10 W c
    · exact h11 W c
    · exact average (F' := 21) h11 (by omega) c

end SixStarts
