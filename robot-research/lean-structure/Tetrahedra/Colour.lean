import Tetrahedra.Place
import Tetrahedra.Copy
import ParityBlocks.Examples

/-!
# Colourings, whole-number examples, and the consequence for a separator (057zzbk, sections 2 to 4)

READ THIS.  `colourings5`, `colourings6`: the numbers of colourings, by branching over the bases in the kernel.  `wholeExamples`.  `separator`.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays NoSquare noSquare)
open EvenBases (mult used)
open ParityBlocks

namespace Tetrahedra

set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The right angles with one more pair. -/
def nearE (e : Fin 16 × Fin 16) (v w : Fin 16) : Bool := near nine v w || (v == e.1 && w == e.2) || (v == e.2 && w == e.1)

def names5 : List (Fin 16) := [0, 1, 2, 3, 4]
def names6 : List (Fin 18) := [0, 1, 2, 3, 4, 17]
theorem names5_eq : ends5 = names5.toFinset := by decide
theorem names6_eq : ends6 = names6.toFinset := by decide

theorem table9 : Table nine (near nine) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem table9' : ∀ e ∈ pairs, (∀ a b c, nearE e a b = true → nearE e a c = true → nearE e b c = true → ∃ t ∈ nine, a ∈ t ∧ b ∈ t ∧ c ∈ t) ∧ ∀ t ∈ nine, t.toFinset.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → nearE e a b = true := by decide +kernel
theorem table6 : Table six (near six) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok9 : ∀ s ∈ branch (near nine) nine [], (∀ t ∈ nine, (s.toFinset ∩ t.toFinset).card = 1) ∧ ∀ v ∈ s, ∀ w ∈ s, near nine v w = false := by decide +kernel
theorem ok9' : ∀ e ∈ pairs, ∀ s ∈ branch (nearE e) nine [], (∀ t ∈ nine, (s.toFinset ∩ t.toFinset).card = 1) ∧ ∀ v ∈ s, ∀ w ∈ s, nearE e v w = false := by decide +kernel
theorem ok6 : ∀ s ∈ branch (near six) six [], (∀ t ∈ six, (s.toFinset ∩ t.toFinset).card = 1) ∧ ∀ v ∈ s, ∀ w ∈ s, near six v w = false := by decide +kernel
theorem num9 : (found nine (near nine)).card = 18 ∧ ∀ A ∈ names5.sublists, ((found nine (near nine)).filter fun C => C ∩ ends5 = A.toFinset).card = table5 A.toFinset := by decide +kernel
theorem num9' : ∀ e ∈ pairs, (found nine (nearE e)).card = 15 ∧ ∀ A ∈ names5.sublists, ((found nine (nearE e)).filter fun C => C ∩ ends5 = A.toFinset).card = table5 A.toFinset - (lost e).count A.toFinset := by decide +kernel
theorem num6 : (found six (near six)).card = 30 ∧ ∀ A ∈ names6.sublists, ((found six (near six)).filter fun C => C ∩ ends6 = A.toFinset).card = if A.toFinset.card = 2 then 2 else 0 := by decide +kernel
theorem single_left : ∀ e ∈ pairs, ∀ i ∈ ends5, table5 {i} - (lost e).count {i} ≠ 0 := by decide +kernel
theorem single_table : ∀ i ∈ ends5, table5 {i} ≠ 0 := by decide +kernel

theorem adj_of {n : ℕ} {y : Fin n → E} {adj : Fin n → Fin n → Bool} (A : ∀ v w, v ≠ w → (⟪y v, y w⟫_ℝ = 0 ↔ adj v w = true)) (irr : ∀ v, adj v v = false) (v w : Fin n) : (orthGraph y).Adj v w ↔ adj v w = true := by
  constructor
  · exact fun k => (A v w k.1).1 k.2
  · intro k
    have vw : v ≠ w := fun e => by rw [e, irr] at k; exact absurd k (by decide)
    exact ⟨vw, (A v w vw).2 k⟩

/-- **057zzbk, section 3.** -/
theorem colourings5 : Colourings5 := fun y hy => by
  obtain ⟨r, u, h, A⟩ := placed_iff hy
  have cz : ∀ {e : Fin 16 × Fin 16}, Cond r u e → ⟪y e.1, y e.2⟫_ℝ = 0 := fun {e} c => (A _ _ (pairs_lt _ (cond_pairs c)).1.ne).2 (Or.inr (Or.inl c))
  have one : (∀ e ∈ pairs, ⟪y e.1, y e.2⟫_ℝ ≠ 0) → (colourings y).ncard = 18 ∧ ∀ A ⊆ ends5, {C ∈ colourings y | C ∩ ends5 = A}.ncard = table5 A := fun n => by
    have B : ∀ v w, v ≠ w → (⟪y v, y w⟫_ℝ = 0 ↔ near nine v w = true) := fun v w vw => by
      rw [A v w vw]; exact ⟨fun k => k.resolve_right fun k => k.elim (fun c => n _ (cond_pairs c) (cz c)) fun c => n _ (cond_pairs c) (cz c), Or.inl⟩
    have e := colourings_eq table9 (adj_of B (by decide +kernel)) ok9
    refine ⟨by rw [e, Set.ncard_coe_finset]; exact num9.1, fun A hA => ?_⟩
    rw [count_part e]; exact subsets (t := names5) (p := fun A => ((found nine (near nine)).filter fun C => C ∩ ends5 = A).card = table5 A) num9.2 (names5_eq ▸ hA)
  have two : ∀ e ∈ pairs, ⟪y e.1, y e.2⟫_ℝ = 0 → (colourings y).ncard = 15 ∧ ∀ A ⊆ ends5, {C ∈ colourings y | C ∩ ends5 = A}.ncard = table5 A - (lost e).count A := fun e he z => by
    have pe := pairs_lt e he
    have c : Cond r u e := by
      rcases (A _ _ pe.1.ne).1 z with k | k | k
      · rw [pe.2] at k; exact absurd k (by decide)
      · exact k
      · exact absurd (pairs_lt _ (cond_pairs k)).1 (not_lt.2 pe.1.le)
    have B : ∀ v w, v ≠ w → (⟪y v, y w⟫_ℝ = 0 ↔ nearE e v w = true) := fun v w vw => by
      rw [A v w vw, nearE, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, beq_iff_eq, or_assoc]
      refine or_congr_right (or_congr ⟨fun k => ?_, fun ⟨k, l⟩ => ?_⟩ ⟨fun k => ?_, fun ⟨k, l⟩ => ?_⟩)
      · rw [← cond_unique h k c]; exact ⟨rfl, rfl⟩
      · rw [k, l]; exact c
      · rw [← cond_unique h k c]; exact ⟨rfl, rfl⟩
      · rw [k, l]; exact c
    have t := table9' e he
    have q := colourings_eq ⟨t.1, t.2, table9.cover⟩ (adj_of B ((by decide +kernel : ∀ e ∈ pairs, ∀ v, nearE e v v = false) e he)) (ok9' e he)
    refine ⟨by rw [q, Set.ncard_coe_finset]; exact (num9' e he).1, fun A hA => ?_⟩
    rw [count_part q]; exact subsets (t := names5) (p := fun A => ((found nine (nearE e)).filter fun C => C ∩ ends5 = A).card = table5 A - (lost e).count A) (num9' e he).2 (names5_eq ▸ hA)
  refine ⟨one, two, fun i hi => ?_⟩
  have s : {i} ⊆ ends5 := singleton_subset_iff.2 hi
  have k : {C ∈ colourings y | C ∩ ends5 = {i}}.ncard ≠ 0 := by
    by_cases n : ∀ e ∈ pairs, ⟪y e.1, y e.2⟫_ℝ ≠ 0
    · rw [(one n).2 _ s]; exact single_table i hi
    · push Not at n; obtain ⟨e, he, z⟩ := n
      rw [(two e he z).2 _ s]; exact single_left e he i hi
  exact Set.nonempty_of_ncard_ne_zero k

/-- **057zzbk, section 4, the colourings.** -/
theorem colourings6 : Colourings6 := fun y B => by
  have e := colourings_eq table6 (adj_of B (by decide +kernel)) ok6
  refine ⟨by rw [e, Set.ncard_coe_finset]; exact num6.1, fun A hA => ?_⟩
  rw [count_part e]; exact subsets (t := names6) (p := fun A => ((found six (near six)).filter fun C => C ∩ ends6 = A).card = if A.card = 2 then 2 else 0) num6.2 (names6_eq ▸ hA)

/-! ### Whole numbers -/

/-- `r = 2`, `u = 1`. -/
def coord5 : Fin 16 → Fin 3 → ℤ := ![![-15, 3, -19], ![0, 2, -1], ![-3, 2, 13], ![-1, 0, 1], ![4, 6, 13], ![-5, -6, 3], ![-3, 4, 3], ![0, 1, 2], ![1, 0, 0], ![2, 3, 0], ![-3, 2, -1], ![1, 0, 1], ![0, 1, 0], ![3, -2, 0], ![2, 3, -2], ![0, 0, 1]]

theorem whole_dot (a b : Fin 3 → ℤ) : ⟪whole a, whole b⟫_ℝ = 0 ↔ a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by
  rw [inner3]; simp only [whole, PiLp.toLp_apply, Matrix.cons_val]; norm_cast

theorem boundary_nine : boundary (fam nine) = ends5 := by ext v; rw [mem_boundary]; revert v; decide +kernel
theorem boundary_six : boundary (fam six) = ends6 := by ext v; rw [mem_boundary]; revert v; decide +kernel

theorem separated_of {n : ℕ} {l : List (List (Fin n))} {B : Finset (Fin n)} (e : boundary (fam l) = B) (s : ∀ v ∈ B, ∀ w ∈ B, near l v w = false ∧ (v ≠ w → ∀ u, ¬(near l v u = true ∧ near l w u = true))) : Separated (fam l) := by
  refine ⟨fun v hv w hw k => ?_, fun v hv w hw vw u k => ?_⟩ <;> rw [e] at hv hw
  · have := (s v hv w hw).1; rw [ParityBlocks.Examples.frame_near.1 k] at this; exact absurd this (by decide)
  · exact (s v hv w hw).2 vw u ⟨ParityBlocks.Examples.frame_near.1 k.1, ParityBlocks.Examples.frame_near.1 k.2⟩
theorem separated_nine : Separated (fam nine) := separated_of boundary_nine (by decide +kernel)
theorem separated_six : Separated (fam six) := separated_of boundary_six (by decide +kernel)

theorem wholeExamples : WholeExamples := by
  have A5 : ∀ v w : Fin 16, v ≠ w → (⟪whole (coord5 v), whole (coord5 w)⟫_ℝ = 0 ↔ near nine v w = true) := fun v w vw => by
    rw [whole_dot]; revert v w; decide +kernel
  have A6 : ∀ v w : Fin 18, v ≠ w → (⟪whole (coord6 v), whole (coord6 w)⟫_ℝ = 0 ↔ near six v w = true) := fun v w vw => by
    rw [whole_dot]; revert v w; decide +kernel
  exact ⟨⟨coord5, rays_of A5 (by decide +kernel) (by decide +kernel), A5, fun t ht => (clique_iff table9 (adj_of A5 (by decide +kernel)) t).2 ht, separated_nine, boundary_nine⟩,
    rays_of A6 (by decide +kernel) (by decide +kernel), A6, fun t ht => (clique_iff table6 (adj_of A6 (by decide +kernel)) t).2 ht, separated_six, boundary_six⟩

/-! ### The consequence for a separator -/

theorem third_nine : ∀ i j : Fin 16, near nine i j = true → ∃ l, near nine i l = true ∧ near nine j l = true := by decide +kernel

theorem separator : Separator := fun V _ x f W hx fi hp sub n ex => by
  have sq := noSquare hx.1 hx.2
  obtain ⟨un, comp⟩ := oneExtra _ hp
  set F := univ.image f with hF
  have mF : ∀ {v}, v ∈ F ↔ ∃ i, f i = v := by simp [hF]
  have cF : F.card = 16 := by rw [hF, card_image_of_injective _ fi]; rfl
  have c2 : (W \ F).card ≤ 2 := by rw [card_sdiff_of_subset sub]; omega
  have three : ∀ a b c, a ∈ W → b ∈ W → c ∈ W → a ∉ F → b ∉ F → c ∉ F → a ≠ b → a ≠ c → b ≠ c → False := fun a b c a1 b1 c1 a2 b2 c2' ab ac bc => by
    have : ({a, b, c} : Finset V) ⊆ W \ F := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [mem_sdiff.2 ⟨a1, a2⟩, mem_sdiff.2 ⟨b1, b2⟩, mem_sdiff.2 ⟨c1, c2'⟩]
    have := card_le_card this; rw [card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩] at this; omega
  have adjF : ∀ {i j}, (orthGraph x).Adj (f i) (f j) → ⟪x (f i), x (f j)⟫_ℝ = 0 ∧ i ≠ j := fun {i j} k => ⟨k.2, fun e => k.1 (by rw [e])⟩
  have unord : ∀ {i j i' j'}, i ≠ j → i' ≠ j' → ⟪x (f i), x (f j)⟫_ℝ = 0 → ⟪x (f i'), x (f j')⟫_ℝ = 0 → near nine i j = false → near nine i' j' = false → i = i' ∧ j = j' ∨ i = j' ∧ j = i' := fun {i j i' j'} h1 h2 o o' m m' => by
    have co := (real_inner_comm (x (f i)) (x (f j))).trans o; have co' := (real_inner_comm (x (f i')) (x (f j'))).trans o'
    have m2 := (near_symm j i).trans m; have m2' := (near_symm j' i').trans m'
    rcases lt_or_gt_of_ne h1 with l | l <;> rcases lt_or_gt_of_ne h2 with l' | l'
    · exact Or.inl (un _ _ _ _ l l' o o' m m')
    · exact Or.inr (un _ _ _ _ l l' o co' m m2')
    · exact Or.inr (un _ _ _ _ l l' co o' m2 m').symm
    · exact Or.inl (un _ _ _ _ l l' co co' m2 m2').symm
  -- a new ray at right angles to two old rays at a right angle completes the further pair
  have new : ∀ {v i j}, v ∉ F → (orthGraph x).Adj v (f i) → (orthGraph x).Adj v (f j) → (orthGraph x).Adj (f i) (f j) → near nine i j = false := fun {v i j} hv a b c => by
    by_contra k
    obtain ⟨l, l1, l2⟩ := third_nine i j (by simpa using k)
    have o : ∀ {i l}, near nine i l = true → (orthGraph x).Adj (f i) (f l) := fun {i l} k => ⟨fun e => near_ne k (fi e), hp.orth _ _ k⟩
    exact hv (mF.2 ⟨l, (sq _ _ _ _ c.1 a.symm b.symm (o l1) (o l2)).symm⟩)
  have key : ∀ v ∈ W, v ∉ F → ∃ w ∈ W, w ∉ F ∧ v ≠ w ∧ ∃ k, (orthGraph x).IsNClique 3 {v, w, f k} := fun v vW vF => by
    -- a base with another new ray
    have mix : ∀ v ∈ W, v ∉ F → ∀ b, (orthGraph x).IsNClique 3 b → b ⊆ W → v ∈ b → (∃ w ∈ W, w ∉ F ∧ v ≠ w ∧ ∃ k, b = {v, w, f k}) ∨ ∃ i j, b = {v, f i, f j} := fun v vW vF b hb bW vb => by
      obtain ⟨a, c, ac, av, cv, e⟩ := split3 hb.card_eq vb
      have aW : a ∈ W := bW (by rw [e]; simp)
      have cW : c ∈ W := bW (by rw [e]; simp)
      by_cases aF : a ∈ F <;> by_cases cF' : c ∈ F
      · obtain ⟨i, rfl⟩ := mF.1 aF; obtain ⟨j, rfl⟩ := mF.1 cF'; exact Or.inr ⟨i, j, e⟩
      · obtain ⟨i, rfl⟩ := mF.1 aF; exact Or.inl ⟨c, cW, cF', cv.symm, i, by rw [e, pair_comm]⟩
      · obtain ⟨j, rfl⟩ := mF.1 cF'; exact Or.inl ⟨a, aW, aF, av.symm, j, e⟩
      · exact (three v a c vW aW cW vF aF cF' av.symm cv.symm ac).elim
    obtain ⟨⟨b, hb, bW, vb⟩, m, mW, m3, ma⟩ := ex v vW vF
    rcases mix v vW vF b hb bW vb with ⟨w, w1, w2, w3, k, e⟩ | ⟨i, j, e⟩
    · exact ⟨w, w1, w2, w3, k, e ▸ hb⟩
    rw [e] at hb
    obtain ⟨p1, p2, p3⟩ := SimpleGraph.is3Clique_triple_iff.1 hb
    have nn := new vF p1 p2 p3
    obtain ⟨w, wm, w1, w2⟩ : ∃ w ∈ m, w ≠ f i ∧ w ≠ f j := by
      by_contra k; push Not at k
      have : m ⊆ {f i, f j} := fun z hz => by
        by_cases e : z = f i
        · simp [e]
        · simp [k z hz e]
      have := card_le_card this; have := card_le_two (a := f i) (b := f j); omega
    have wF : w ∉ F := fun k => by
      obtain ⟨l, rfl⟩ := mF.1 k
      exact comp i j (adjF p3).2 p3.2 nn (x v) (hx.1 v) p1.2 p2.2 l (fun e => w1 (by rw [e])) (fun e => w2 (by rw [e])) (ma _ wm).2
    obtain ⟨⟨b', hb', bW', wb'⟩, -⟩ := ex w (mW wm) wF
    rcases mix w (mW wm) wF b' hb' bW' wb' with ⟨v', v1, v2, v3, k, e'⟩ | ⟨i', j', e'⟩
    · have : v' = v := by
        by_contra q; exact three v w v' vW (mW wm) v1 vF wF v2 (ma _ wm).1 (Ne.symm q) v3
      subst this
      exact ⟨w, mW wm, wF, (ma _ wm).1, k, by rw [e'] at hb'; rwa [insert_comm]⟩
    · rw [e'] at hb'
      obtain ⟨q1, q2, q3⟩ := SimpleGraph.is3Clique_triple_iff.1 hb'
      have := unord (adjF p3).2 (adjF q3).2 p3.2 q3.2 nn (new wF q1 q2 q3)
      refine ((ma _ wm).1 ?_).elim
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sq _ _ _ _ p3.1 p1.symm p2.symm q1.symm q2.symm
      · exact sq _ _ _ _ p3.1 p1.symm p2.symm q2.symm q1.symm
  by_cases e : W ⊆ F
  · exact Or.inl (e.antisymm sub)
  right
  obtain ⟨p, pW, pF⟩ := not_subset.1 e
  obtain ⟨q, qW, qF, pq, k, hk⟩ := key p pW pF
  refine ⟨p, q, k, pq, pF, qF, ?_, hk⟩
  have : W \ F = {p, q} := (eq_of_subset_of_card_le (insert_subset (mem_sdiff.2 ⟨pW, pF⟩) (singleton_subset_iff.2 (mem_sdiff.2 ⟨qW, qF⟩))) (by rw [card_pair pq]; exact c2)).symm
  rw [← sdiff_union_of_subset sub, this]; ext z; simp

end Tetrahedra
