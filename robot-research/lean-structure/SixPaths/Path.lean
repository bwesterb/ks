import SixPaths.Statement
import Mathlib.Tactic

/-! # Section 1: the path test and the properties of a path (any graph) -/

namespace SixPaths

variable {V : Type*} {G : SimpleGraph V} {T : Set (Finset V)} {A B : Set V} {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V}

/-! ### Cutting out a repetition -/

/-- If a point is repeated, the section between the two occurrences can be cut out of the walk. -/
theorem IsWalk.cut (h : IsWalk G T A B k a b F) {i j : ℕ} (hij : i < j) (hj : j < k) (e : a i = a j ∨ b i = b j) :
    IsWalk G T A B (k - (j - i)) (fun m => if m ≤ i then a m else a (m + (j - i))) (fun m => if m < i then b m else b (m + (j - i)))
      (fun m => if m ≤ i then F m else F (m + (j - i))) where
  pos := by omega
  base m hm := by
    split_ifs
    · exact h.base _ (by omega)
    · exact h.base _ (by omega)
  inA m hm := by
    split_ifs
    · exact h.inA _ (by omega)
    · exact h.inA _ (by omega)
  inB m hm := by
    by_cases h1 : m < i
    · simp only [h1, ite_true, show m + 1 ≤ i by omega]; exact h.inB _ (by omega)
    · simp only [h1, ite_false, show ¬m + 1 ≤ i by omega]
      rw [show m + 1 + (j - i) = m + (j - i) + 1 by omega]; exact h.inB _ (by omega)
  first := by simpa using h.first
  last := by
    simp only [show ¬k - (j - i) ≤ i by omega, ite_false, show k - (j - i) + (j - i) = k by omega]; exact h.last
  contact m hm := by
    by_cases h1 : m < i
    · simp only [h1, ite_true, h1.le]; exact h.contact _ (by omega)
    · by_cases h2 : m = i
      · subst h2
        simp only [le_refl, ite_true, lt_irrefl, ite_false, show m + (j - m) = j by omega]
        rcases e with e | e
        · rw [e]; exact h.contact _ hj
        · rw [← e]; exact h.contact _ (by omega)
      · simp only [h1, ite_false, show ¬m ≤ i by omega]; exact h.contact _ (by omega)

/-- **Every walk contains a path**, with bases from the list of the walk. -/
theorem IsWalk.exists_path (h : IsWalk G T A B k a b F) :
    ∃ k' ≤ k, ∃ a' b' F', IsPath G T A B k' a' b' F' ∧ ∀ i ≤ k', ∃ j ≤ k, F' i = F j := by
  induction k using Nat.strong_induction_on generalizing a b F with
  | _ k ih =>
    by_cases hp : ∃ i j, i < j ∧ j < k ∧ (a i = a j ∨ b i = b j)
    · obtain ⟨i, j, h1, h2, h3⟩ := hp
      obtain ⟨k', hk, a', b', F', h4, h5⟩ := ih _ (by omega) (h.cut h1 h2 h3)
      refine ⟨k', by omega, a', b', F', h4, fun m hm => ?_⟩
      obtain ⟨l, hl, e⟩ := h5 m hm
      by_cases c : l ≤ i
      · exact ⟨l, by omega, by simpa [c] using e⟩
      · exact ⟨l + (j - i), by omega, by simpa [c] using e⟩
    · push Not at hp
      refine ⟨k, le_rfl, a, b, F, ⟨h, fun i hi j hj e => ?_, fun i hi j hj e => ?_⟩, fun i hi => ⟨i, hi, rfl⟩⟩
      · rcases lt_trichotomy i j with c | c | c
        · exact ((hp i j c hj).1 e).elim
        · exact c
        · exact ((hp j i c hi).1 e.symm).elim
      · rcases lt_trichotomy i j with c | c | c
        · exact ((hp i j c hj).2 e).elim
        · exact c
        · exact ((hp j i c hi).2 e.symm).elim

/-! ### The path test -/

/-- The point `u` of `A` is reached: a walk without its last contact. -/
def Reached (G : SimpleGraph V) (T : Set (Finset V)) (A B : Set V) (u : V) : Prop :=
  ∃ (k : ℕ) (a b : ℕ → V) (F : ℕ → Finset V), (∀ i ≤ k, F i ∈ T ∧ a i ∈ A ∧ a i ∈ F i) ∧
    (∀ i < k, b i ∈ B ∧ b i ∈ F (i + 1) ∧ G.Adj (a i) (b i)) ∧ (∀ w ∈ F 0, w ∉ B) ∧ a k = u

theorem Reached.step {u w u' : V} (h : Reached G T A B u) (o : G.Adj u w) (hw : w ∈ B) {t : Finset V} (ht : t ∈ T) (h1 : w ∈ t)
    (h2 : u' ∈ t) (h3 : u' ∈ A) : Reached G T A B u' := by
  obtain ⟨k, a, b, F, p, q, r, rfl⟩ := h
  refine ⟨k + 1, fun m => if m ≤ k then a m else u', fun m => if m < k then b m else w, fun m => if m ≤ k then F m else t,
    fun i hi => ?_, fun i hi => ?_, by simpa using r, by simp⟩
  · by_cases c : i ≤ k
    · simpa [c] using p i c
    · simpa [c] using ⟨ht, h3, h2⟩
  · by_cases c : i < k
    · simpa [c, c.le, Nat.succ_le_of_lt c] using q i c
    · obtain rfl : i = k := by omega
      simpa using ⟨hw, h1, o⟩

/-- **The path test.**  `A`, `B` independent, each base has a point of `A ∪ B`, and no independent set inside `A ∪ B` meets every base.
Then there is an alternating path from a base without points of `B` to a base without points of `A`.  Nothing is needed about the bases
themselves, `V` and `T` may be infinite, and `A`, `B` may even overlap. -/
theorem exists_path (hA : Independent G A) (hB : Independent G B) (hm : ∀ t ∈ T, ∃ u ∈ t, u ∈ A ∨ u ∈ B)
    (hu : UncolourableIn G T A B) : ∃ k a b F, IsPath G T A B k a b F := by
  by_contra hn
  let c : Set V := {u | u ∈ A ∧ Reached G T A B u} ∪ {w | w ∈ B ∧ ∀ u, Reached G T A B u → ¬G.Adj u w}
  obtain ⟨t, ht, h⟩ := hu c (by rintro u (h | h); exacts [Or.inl h.1, Or.inr h.1]) (by
    rintro u (h | h) w (h' | h') o
    · exact hA u h.1 w h'.1 o
    · exact h'.2 u h.2 o
    · exact h.2 w h'.2 o.symm
    · exact hB u h.1 w h'.1 o)
  have stop : ∀ w ∈ t, w ∈ B → ∃ u, Reached G T A B u ∧ G.Adj u w := fun w hw hwB => by
    by_contra q; push Not at q; exact h w hw (Or.inr ⟨hwB, q⟩)
  by_cases cB : ∃ w ∈ t, w ∈ B
  · obtain ⟨w, hw, hwB⟩ := cB
    obtain ⟨u, r, o⟩ := stop w hw hwB
    by_cases cA : ∃ u ∈ t, u ∈ A
    · obtain ⟨u', hu', hA'⟩ := cA
      exact h u' hu' (Or.inl ⟨hA', r.step o hwB ht hw hu' hA'⟩)
    · push Not at cA
      obtain ⟨k, a, b, F, p, q, r, rfl⟩ := r
      have W : IsWalk G T A B (k + 1) a (fun m => if m < k then b m else w) (fun m => if m ≤ k then F m else t) := by
        refine ⟨by omega, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, by simpa using r, by simpa using cA, fun i hi => ?_⟩
        · by_cases c : i ≤ k
          · simpa [c] using (p i c).1
          · simpa [c] using ht
        · simpa [Nat.lt_succ_iff.1 hi] using (p i (by omega)).2
        · by_cases c : i < k
          · simpa [c, Nat.succ_le_of_lt c] using ⟨(q i c).1, (q i c).2.1⟩
          · simpa [c, show ¬i + 1 ≤ k by omega] using ⟨hwB, hw⟩
        · by_cases c : i < k
          · simpa [c] using (q i c).2.2
          · obtain rfl : i = k := by omega
            simpa using o
      obtain ⟨k', -, a', b', F', h', -⟩ := W.exists_path
      exact hn ⟨k', a', b', F', h'⟩
  · push Not at cB
    obtain ⟨u, hu', hA'⟩ := hm t ht
    have hA' := hA'.resolve_right (cB u hu')
    exact h u hu' (Or.inl ⟨hA', 0, fun _ => u, fun _ => u, fun _ => t, fun _ _ => ⟨ht, hA', hu'⟩, fun _ h => absurd h (by omega), cB, rfl⟩)

/-- **The converse**: if there is a walk and `A`, `B` have at most one point each in the bases, then no independent set inside `A ∪ B` meets
every base of the walk. -/
theorem IsWalk.missed (h : IsWalk G T A B k a b F) (hT : Cliques G T) (hA : Independent G A) (hB : Independent G B) {c : Set V}
    (hc : c ⊆ A ∪ B) (ic : Independent G c) : ∃ i ≤ k, ∀ u ∈ F i, u ∉ c := by
  by_contra! hn
  have one : ∀ {S : Set V}, Independent G S → ∀ i ≤ k, ∀ u ∈ F i, ∀ w ∈ F i, u ∈ S → w ∈ S → u = w := by
    intro S hS i hi u hu w hw h1 h2
    by_contra hne
    exact hS u h1 w h2 (hT _ (h.base i hi) hu hw hne)
  have key : ∀ i < k, a i ∈ c := by
    intro i
    induction i with
    | zero =>
      intro hi
      obtain ⟨u, hu, uc⟩ := hn 0 (by omega)
      have uA := (hc uc).resolve_right (h.first u hu)
      rwa [one hA 0 (by omega) _ (h.inA 0 hi).2 u hu (h.inA 0 hi).1 uA]
    | succ i ih =>
      intro hi
      have ai := ih (by omega)
      obtain ⟨u, hu, uc⟩ := hn (i + 1) (by omega)
      rcases hc uc with uA | uB
      · rwa [one hA _ (by omega) _ (h.inA _ hi).2 u hu (h.inA _ hi).1 uA]
      · rw [one hB _ (by omega) u hu _ (h.inB i (by omega)).2 uB (h.inB i (by omega)).1] at uc
        exact (ic _ ai _ uc (h.contact i (by omega))).elim
  obtain ⟨u, hu, uc⟩ := hn k le_rfl
  have uB := (hc uc).resolve_left (h.last u hu)
  have p := h.pos
  have q := h.inB (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at q
  rw [one hB k le_rfl u hu _ q.2 uB q.1] at uc
  exact ic _ (key (k - 1) (by omega)) _ uc (h.contact _ (by omega))

/-! ### Properties of a path that need only a graph -/

namespace IsPath

theorem uniqA (h : IsPath G T A B k a b F) (hT : Cliques G T) (hA : Independent G A) {i : ℕ} (hi : i < k) {j : ℕ} (hj : j ≤ k)
    (e : a i ∈ F j) : i = j := by
  by_cases c : j < k
  · by_contra hne
    exact hA _ (h.inA i hi).1 _ (h.inA j c).1 (hT _ (h.base j hj) e (h.inA j c).2 fun q => hne (h.a_inj i hi j c q))
  · obtain rfl : j = k := by omega
    exact (h.last _ e (h.inA i hi).1).elim

theorem uniqB (h : IsPath G T A B k a b F) (hT : Cliques G T) (hB : Independent G B) {i : ℕ} (hi : i < k) {j : ℕ} (hj : j ≤ k)
    (e : b i ∈ F j) : j = i + 1 := by
  rcases j with _ | j
  · exact (h.first _ e (h.inB i hi).1).elim
  · by_contra hne
    exact hB _ (h.inB i hi).1 _ (h.inB j (by omega)).1
      (hT _ (h.base _ hj) e (h.inB j (by omega)).2 fun q => hne (by rw [h.b_inj i hi j (by omega) q]))

/-- **The bases of a path are different.** -/
theorem bases_ne (h : IsPath G T A B k a b F) (hT : Cliques G T) (hA : Independent G A) :
    ∀ i ≤ k, ∀ j ≤ k, F i = F j → i = j := by
  intro i hi j hj e
  by_cases c : i < k
  · exact h.uniqA hT hA c hj (e ▸ (h.inA i c).2)
  · by_cases c' : j < k
    · exact (h.uniqA hT hA c' hi (e ▸ (h.inA j c').2)).symm
    · omega

/-- The path has `2 k` different points. -/
theorem card_points (h : IsPath G T A B k a b F) (hAB : Disjoint A B) : (pathPoints k a b).ncard = 2 * k := by
  have e : pathPoints k a b = (a '' Set.Iio k) ∪ (b '' Set.Iio k) := by
    ext u; simp only [pathPoints, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨i, hi, rfl | rfl⟩; exacts [Or.inl ⟨i, hi, rfl⟩, Or.inr ⟨i, hi, rfl⟩]
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩); exacts [⟨i, hi, Or.inl rfl⟩, ⟨i, hi, Or.inr rfl⟩]
  rw [e, Set.ncard_union_eq _ ((Set.finite_Iio k).image _) ((Set.finite_Iio k).image _),
    Set.InjOn.ncard_image (s := Set.Iio k) fun i hi j hj q => h.a_inj i hi j hj q, Set.InjOn.ncard_image (s := Set.Iio k) fun i hi j hj q => h.b_inj i hi j hj q]
  · simp [Set.ncard_eq_toFinset_card']; omega
  · rw [Set.disjoint_left]
    rintro u ⟨i, hi, rfl⟩ ⟨j, hj, q⟩
    exact Set.disjoint_left.1 hAB (h.inA i hi).1 (q ▸ (h.inB j hj).1)

/-- **A contact that lies in a base** `t` uses a base outside the list of the path; so both its points are in two different bases. -/
theorem contact_base (h : IsPath G T A B k a b F) (hT : Cliques G T) (hA : Independent G A) (hB : Independent G B) {i : ℕ} (hi : i < k)
    {t : Finset V} (h1 : a i ∈ t) (h2 : b i ∈ t) : ∀ j ≤ k, F j ≠ t := by
  rintro j hj rfl
  have := h.uniqA hT hA hi hj h1
  have := h.uniqB hT hB hi hj h2
  omega

/-- On a shortest path **every chord goes backwards and lies in no base** of `T`: if `a i` and `b j` are joined, this is a contact
(`j = i`), or the pair inside a base (`j + 1 = i`), or `j + 1 < i` and no base of `T` contains both. -/
theorem chord (h : IsShortest G T A B k a b F) {i j : ℕ} (hi : i < k) (hj : j < k) (o : G.Adj (a i) (b j)) :
    j = i ∨ j + 1 = i ∨ j + 1 < i ∧ ∀ t ∈ T, a i ∈ t → b j ∉ t := by
  obtain ⟨h, hs⟩ := h
  have h1 : j ≤ i := by
    by_contra hij
    -- go from `a i` to `b j` at once
    have W : IsWalk G T A B (k - (j - i)) (fun m => if m ≤ i then a m else a (m + (j - i))) (fun m => if m < i then b m else b (m + (j - i)))
        (fun m => if m ≤ i then F m else F (m + (j - i))) := by
      refine ⟨by omega, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_, by simpa using h.first, ?_, fun m hm => ?_⟩
      · split_ifs
        · exact h.base _ (by omega)
        · exact h.base _ (by omega)
      · split_ifs
        · exact h.inA _ (by omega)
        · exact h.inA _ (by omega)
      · by_cases h1 : m < i
        · simp only [h1, ite_true, show m + 1 ≤ i by omega]; exact h.inB _ (by omega)
        · simp only [h1, ite_false, show ¬m + 1 ≤ i by omega]
          rw [show m + 1 + (j - i) = m + (j - i) + 1 by omega]; exact h.inB _ (by omega)
      · simp only [show ¬k - (j - i) ≤ i by omega, ite_false, show k - (j - i) + (j - i) = k by omega]; exact h.last
      · by_cases h1 : m < i
        · simp only [h1, ite_true, h1.le]; exact h.contact _ (by omega)
        · by_cases h2 : m = i
          · subst h2
            simpa only [le_refl, ite_true, lt_irrefl, ite_false, show m + (j - m) = j by omega] using o
          · simp only [h1, ite_false, show ¬m ≤ i by omega]; exact h.contact _ (by omega)
    have := hs _ _ _ _ W; omega
  by_cases h2 : j = i
  · exact Or.inl h2
  by_cases h3 : j + 1 = i
  · exact Or.inr (Or.inl h3)
  refine Or.inr (Or.inr ⟨by omega, fun t ht h4 h5 => ?_⟩)
  -- go back from `b j` to `a i` in the base `t`
  have W : IsWalk G T A B (k - (i - j - 1)) (fun m => if m ≤ j then a m else a (m + (i - j - 1)))
      (fun m => if m ≤ j then b m else b (m + (i - j - 1))) (fun m => if m ≤ j then F m else if m = j + 1 then t else F (m + (i - j - 1))) := by
    refine ⟨by omega, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_, by simpa using h.first, ?_, fun m hm => ?_⟩
    · split_ifs
      · exact h.base _ (by omega)
      · exact ht
      · exact h.base _ (by omega)
    · by_cases c : m ≤ j
      · simpa [c] using h.inA m (by omega)
      · by_cases c' : m = j + 1
        · subst c'; simpa [show j + 1 + (i - j - 1) = i by omega] using ⟨(h.inA i hi).1, h4⟩
        · simpa [c, c'] using h.inA _ (by omega)
    · by_cases c : m < j
      · simpa [c.le, Nat.succ_le_of_lt c] using h.inB m (by omega)
      · by_cases c' : m = j
        · subst c'; simpa using ⟨(h.inB m hj).1, h5⟩
        · simp only [show ¬m ≤ j by omega, show ¬m + 1 ≤ j by omega, show ¬m + 1 = j + 1 by omega, ite_false]
          rw [show m + 1 + (i - j - 1) = m + (i - j - 1) + 1 by omega]; exact h.inB _ (by omega)
    · simp only [show ¬k - (i - j - 1) ≤ j by omega, show ¬k - (i - j - 1) = j + 1 by omega, ite_false,
        show k - (i - j - 1) + (i - j - 1) = k by omega]
      exact h.last
    · split_ifs
      · exact h.contact _ (by omega)
      · exact h.contact _ (by omega)
  have := hs _ _ _ _ W; omega

end IsPath

/-- If there is a path, there is a shortest one. -/
theorem exists_shortest (h : ∃ k a b F, IsPath G T A B k a b F) : ∃ k a b F, IsShortest G T A B k a b F := by
  classical
  have h' : ∃ k a b F, IsWalk G T A B k a b F := by obtain ⟨k, a, b, F, h⟩ := h; exact ⟨k, a, b, F, h.toIsWalk⟩
  obtain ⟨a, b, F, w⟩ := Nat.find_spec h'
  obtain ⟨k, hk, a, b, F, p, -⟩ := w.exists_path
  exact ⟨k, a, b, F, p, fun k' a' b' F' w' => hk.trans (Nat.find_min' h' ⟨a', b', F', w'⟩)⟩

end SixPaths
