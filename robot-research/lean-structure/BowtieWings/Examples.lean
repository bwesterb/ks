import BowtieWings.General
import BowTies.System36

/-!
# Controls for `TwoStars` (math-model 020) and `BowtieWings` (math-model 017)

No uncolourable set with eleven bases is known, so the hypotheses of the main theorems cannot be met together in an
example.  Instead, with explicit whole-number rays:
* `stars_need`: two disjoint stars and five loose bases on 29 rays exist (`IsTwoStars` can be met) with fewer than 36
  extra pairs, so "no colouring" is needed in 020;
* `wings_need`: two bow-ties and seven loose bases on 31 rays with the profile 2,2 exist, with fewer than 33 extra
  pairs, so "no colouring" is needed in 017, and the hypotheses of the joint bound can be met.
-/

namespace BowtieWings.Examples

open TriangleRules NoFourfold
open BowTies.Examples (Z3 idot vec orth_iff isRays)

section
variable {n k : ℕ}

/-- The list of bases. -/
def lst (t : Fin k → Fin 3 → Fin n) : Finset (Finset (Fin n)) := Finset.univ.image fun i => {t i 0, t i 1, t i 2}

/-- Extra pairs in whole numbers. -/
def exD (l : Fin n → Z3) (T : Finset (Finset (Fin n))) (i j : Fin n) : Prop :=
  (i ≠ j ∧ idot (l i) (l j) = 0) ∧ ∀ t ∈ T, i ∈ t → j ∉ t

instance (l : Fin n → Z3) (T : Finset (Finset (Fin n))) (i j : Fin n) : Decidable (exD l T i j) := by
  unfold exD; infer_instance

lemma extra_iff {l : Fin n → Z3} {T : Finset (Finset (Fin n))} {i j : Fin n} :
    Extra (orthGraph fun i => vec (l i)) T i j ↔ exD l T i j :=
  and_congr_left' (and_congr_right' orth_iff)

lemma triple {l : Fin n → Z3} {a b c : Fin n} (h : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    idot (l a) (l b) = 0 ∧ idot (l a) (l c) = 0 ∧ idot (l b) (l c) = 0) :
    (orthGraph fun i => vec (l i)).IsNClique 3 {a, b, c} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact SimpleGraph.is3Clique_iff.2 ⟨a, b, c, ⟨h1, orth_iff.2 h4⟩, ⟨h2, orth_iff.2 h5⟩, ⟨h3, orth_iff.2 h6⟩, rfl⟩

lemma bases {l : Fin n → Z3} {t : Fin k → Fin 3 → Fin n} (h : ∀ i, t i 0 ≠ t i 1 ∧ t i 0 ≠ t i 2 ∧ t i 1 ≠ t i 2 ∧
    idot (l (t i 0)) (l (t i 1)) = 0 ∧ idot (l (t i 0)) (l (t i 2)) = 0 ∧ idot (l (t i 1)) (l (t i 2)) = 0) :
    ∀ s ∈ lst t, (orthGraph fun i => vec (l i)).IsNClique 3 s := by
  intro s hs
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
  exact triple (h i)

lemma e_eq (l : Fin n → Z3) (T : Finset (Finset (Fin n))) (P Q : Finset (Fin n)) :
    e (orthGraph fun i => vec (l i)) T P Q = ∑ a ∈ P, ∑ b ∈ Q, if exD l T a b then 1 else 0 := by
  unfold e
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h1 h2 h2
  exacts [rfl, absurd (extra_iff.1 h1) h2, absurd (extra_iff.2 h2) h1, rfl]

lemma numExtra_le (l : Fin n → Z3) (T : Finset (Finset (Fin n))) :
    2 * TwoStars.numExtra (fun i => vec (l i)) T ≤ ∑ a, ∑ b, if exD l T a b then 1 else 0 := by
  rw [TwoStars.two_numExtra, e_eq]
  exact (Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans
    (Finset.sum_le_sum_of_subset (f := fun a => ∑ b, if exD l T a b then 1 else 0) (Finset.subset_univ _))

/-- The same test, with the list of bases as a table. -/
def exT (l : Fin n → Z3) (t : Fin k → Fin 3 → Fin n) (i j : Fin n) : Bool :=
  decide (i ≠ j) && decide (idot (l i) (l j) = 0) &&
    (List.finRange k).all fun s => !((t s 0 == i || t s 1 == i || t s 2 == i) && (t s 0 == j || t s 1 == j || t s 2 == j))

lemma exD_iff {l : Fin n → Z3} {t : Fin k → Fin 3 → Fin n} {i j : Fin n} : exD l (lst t) i j ↔ exT l t i j = true := by
  unfold exD exT lst
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    Finset.mem_insert, Finset.mem_singleton, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine and_congr_right fun _ => forall_congr' fun s => ?_
  constructor
  · intro h
    by_cases hi : i = t s 0 ∨ i = t s 1 ∨ i = t s 2
    · have := h hi; right; tauto
    · left; tauto
  · rintro (h | h) hi hj <;> tauto

lemma row {l : Fin n → Z3} {t : Fin k → Fin 3 → Fin n} (a : Fin n) :
    (∑ b, if exD l (lst t) a b then 1 else 0) = ((List.finRange n).filter (exT l t a)).length := by
  rw [← Finset.card_filter]
  have : (Finset.univ.filter fun b => exD l (lst t) a b) = ((List.finRange n).filter (exT l t a)).toFinset := by
    ext b; simp [exD_iff]
  rw [this, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]

/-- Total of the rows. -/
lemma rows {l : Fin n → Z3} {t : Fin k → Fin 3 → Fin n} {m : ℕ}
    (h : ((List.finRange n).map fun a => ((List.finRange n).filter (exT l t a)).length).sum ≤ m) :
    (∑ a, ∑ b, if exD l (lst t) a b then 1 else 0) ≤ m := by
  refine le_trans (le_of_eq ?_) h
  rw [Finset.sum_congr rfl fun a _ => row a, ← List.sum_ofFn, List.ofFn_eq_map]

lemma cover {t : Fin k → Fin 3 → Fin n} (h : ∀ v, ∃ i j, t i j = v) : ∀ v, ∃ s ∈ lst t, v ∈ s := by
  intro v
  obtain ⟨i, j, rfl⟩ := h v
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
  fin_cases j <;> simp

lemma apart {t : Fin k → Fin 3 → Fin n} {a b : Fin n} (h : ∀ i, ¬((∃ j, t i j = a) ∧ ∃ j, t i j = b)) :
    ∀ s ∈ lst t, ¬(a ∈ s ∧ b ∈ s) := by
  intro s hs
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro ⟨h1, h2⟩
  refine h i ⟨?_, ?_⟩
  · rcases h1 with h | h | h
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩]
  · rcases h2 with h | h | h
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩]

lemma card_through {T : Finset (Finset (Fin n))} {v : Fin n} {m : ℕ} (h : (T.filter fun t => v ∈ t).card = m) :
    (through T v).card = m := by
  rw [← h]; unfold through; congr!

lemma card_cover {T : Finset (Finset (Fin n))} (h : ∀ v, ∃ t ∈ T, v ∈ t) :
    (@Finset.biUnion _ _ (Classical.decEq _) T id) = Finset.univ :=
  Finset.eq_univ_iff_forall.2 fun v => mem_union_iff.2 (h v)

end

/-! ### Two disjoint stars -/

def l29 : Fin 29 → Z3 := ![(1, 2, -2), (2, -11, -10), (14, -2, 5), (2, 10, 11), (14, -5, 2), (2, -2, -1), (2, 1, 2), (2, -1, -2), (5, 14, -2), (10, -2, 11), (1, -2, 2), (2, 2, 1), (2, 14, -5), (11, 2, 10), (2, 2, -1), (5, 2, 14), (10, -11, -2), (1, 8, -4), (4, -4, -7), (8, 1, 4), (1, -12, 12), (12, -8, -9), (12, 9, 8), (3, -18, -14), (6, -13, 18), (22, 6, -3), (2, -6, -9), (6, -7, 6), (9, 6, -2)]

def t29 : Fin 11 → Fin 3 → Fin 29 := ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![7, 8, 9], ![7, 10, 11], ![7, 12, 13], ![14, 15, 16], ![17, 18, 19], ![20, 21, 22], ![23, 24, 25], ![26, 27, 28]]

lemma bases29 : ∀ s ∈ lst t29, (orthGraph fun i => vec (l29 i)).IsNClique 3 s := bases (by decide +kernel)
lemma card29 : (lst t29).card = 11 := by decide +kernel
lemma cov29 : ∀ v, ∃ t ∈ lst t29, v ∈ t := cover (by decide +kernel)
lemma th29 : ((lst t29).filter fun t => (0 : Fin 29) ∈ t).card = 3 ∧
    ((lst t29).filter fun t => (7 : Fin 29) ∈ t).card = 3 := by decide +kernel
lemma ap29 : ∀ t ∈ lst t29, (0 : Fin 29) ∈ t → (7 : Fin 29) ∉ t :=
  fun t ht h1 h2 => apart (by decide +kernel) t ht ⟨h1, h2⟩
lemma ex29 : (∑ a, ∑ b, if exD l29 (lst t29) a b then 1 else 0) ≤ 64 := rows (by decide +kernel)

theorem stars_need : ∃ (x : Fin 29 → E) (T : Finset (Finset (Fin 29))) (v w : Fin 29), TwoStars.IsTwoStars x T v w ∧
    ¬36 ≤ TwoStars.numExtra x T := by
  refine ⟨fun i => vec (l29 i), lst t29, 0, 7, ⟨isRays l29 (by decide +kernel) (by decide +kernel),
    bases29, card29, ?_, card_through th29.1, card_through th29.2, ap29⟩, ?_⟩
  · rw [card_cover cov29, Finset.card_univ, Fintype.card_fin]
  · have := (numExtra_le l29 (lst t29)).trans ex29
    omega

/-! ### Two bow-ties and seven loose bases -/

def l31 : Fin 31 → Z3 := ![(1, 0, 0), (0, 3, -4), (0, 4, 3), (0, 5, -12), (0, 12, 5), (0, 1, 0), (3, 0, -4), (4, 0, 3), (5, 0, 12), (12, 0, -5), (2, 2, -1), (2, 5, 14), (11, -10, 2), (3, -6, 22), (14, 18, 3), (18, -13, -6), (6, -3, -22), (13, -18, 6), (18, 14, 3), (3, -18, -14), (6, -13, 18), (22, 6, -3), (6, -2, -9), (6, 9, 2), (7, -6, 6), (1, 2, -2), (2, -2, -1), (2, 1, 2), (0, 0, 1), (5, -12, 0), (12, 5, 0)]

def t31 : Fin 11 → Fin 3 → Fin 31 := ![![0, 1, 2], ![0, 3, 4], ![5, 6, 7], ![5, 8, 9], ![10, 11, 12], ![13, 14, 15], ![16, 17, 18], ![19, 20, 21], ![22, 23, 24], ![25, 26, 27], ![28, 29, 30]]

lemma bases31 : ∀ s ∈ lst t31, (orthGraph fun i => vec (l31 i)).IsNClique 3 s := bases (by decide +kernel)
lemma card31 : (lst t31).card = 11 := by decide +kernel
lemma cov31 : ∀ v, ∃ t ∈ lst t31, v ∈ t := cover (by decide +kernel)
lemma th31 : ∀ v : Fin 31, ((lst t31).filter fun t => v ∈ t).card = if v = 0 ∨ v = 5 then 2 else 1 := by decide +kernel
lemma ap31 : ∀ t ∈ lst t31, ¬((0 : Fin 31) ∈ t ∧ (5 : Fin 31) ∈ t) := apart (by decide +kernel)
lemma ex31 : (∑ a, ∑ b, if exD l31 (lst t31) a b then 1 else 0) ≤ 64 := rows (by decide +kernel)
lemma dg31 : (∑ b, if exD l31 (lst t31) 0 b then 1 else 0) = 2 ∧
    (∑ b, if exD l31 (lst t31) 5 b then 1 else 0) = 2 := ⟨(row 0).trans (by decide +kernel), (row 5).trans (by decide +kernel)⟩

lemma shared31 (v : Fin 31) : Shared (lst t31) v ↔ v = 0 ∨ v = 5 := by
  rw [shared_iff, card_through (th31 v)]
  split_ifs with h <;> simp [h]

theorem flat31 : Flat (lst t31) := by
  constructor
  · intro v
    rw [card_through (th31 v)]; split_ifs <;> norm_num
  · intro t ht v hv w hw h1 h2
    rcases (shared31 v).1 h1 with rfl | rfl <;> rcases (shared31 w).1 h2 with rfl | rfl
    · rfl
    · exact absurd ⟨hv, hw⟩ (ap31 t ht)
    · exact absurd ⟨hw, hv⟩ (ap31 t ht)
    · rfl

lemma deg31 (v : Fin 31) : deg (fun i => vec (l31 i)) (lst t31) v = ∑ b, if exD l31 (lst t31) v b then 1 else 0 := by
  unfold deg
  rw [e_eq, Finset.sum_singleton, card_cover cov31]

theorem wings_need : ∃ (x : Fin 31 → E) (T : Finset (Finset (Fin 31))), BowTies.IsRays x ∧
    (∀ t ∈ T, (orthGraph x).IsNClique 3 t) ∧ Flat T ∧ T.card = 11 ∧ (sharedRays T).val.map (deg x T) = {2, 2} ∧
    ¬33 ≤ TwoStars.numExtra x T := by
  refine ⟨fun i => vec (l31 i), lst t31, isRays l31 (by decide +kernel) (by decide +kernel), bases31, flat31, card31,
    ?_, ?_⟩
  · have h : sharedRays (lst t31) = {0, 5} := by
      ext v
      unfold sharedRays
      classical
      rw [Finset.mem_filter, mem_union_iff, shared31]
      have : Covered (lst t31) v := cov31 v
      simp [this]
    rw [h, Finset.insert_val_of_notMem (by decide), Multiset.map_cons, Finset.singleton_val, Multiset.map_singleton,
      deg31, deg31, dg31.1, dg31.2]
    rfl
  · have := (numExtra_le l31 (lst t31)).trans ex31
    omega

end BowtieWings.Examples
