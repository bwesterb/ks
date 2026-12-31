import TypeCosts.Six

/-!
# Every equality on six bases contains two Clifton gadgets (math-model 057b)

The only hypothesis is `NinePatterns` (`Patterns.lean`), the result of the computer search.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open SevenApart (noSquare NoSquare)

namespace TypeCosts

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {u v : V}

theorem named_of (hx : IsRays x) {φ : ℕ → V} {n : ℕ} {L : List (ℕ × ℕ)} (hne : ∀ i j, i < n ∧ j < n ∧ i ≠ j → φ i ≠ φ j)
    (hed : ∀ e ∈ L, (orthGraph x).Adj (φ e.1) (φ e.2))
    (h : ((0, 1) ∈ L ∧ (0, 2) ∈ L ∧ (1, 2) ∈ L ∧ (0, 3) ∈ L ∧ (0, 4) ∈ L ∧ (3, 4) ∈ L) ∧ 4 < n) (nBD : ¬(orthGraph x).Adj (φ 1) (φ 3)) :
    ∃ t X Y Z, Named (orthGraph x).Adj φ n L t X Y Z := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hn⟩ := h
  obtain ⟨t, X, Y, Z, k⟩ := coord_exists hx (hed (0, 1) h1) (hed (0, 2) h2) (hed (1, 2) h3) (hed (0, 3) h4) (hed (0, 4) h5) (hed (3, 4) h6) nBD (hne 1 3 ⟨by omega, by omega, by norm_num⟩)
  exact ⟨t, X, Y, Z, k, hne, hed⟩

/-- The numbers in the triples of a pattern are in order and below its size. -/
def Pattern.Sorted (P : Pattern) : Prop := ∀ s ∈ P.triples, s.1 < s.2.1 ∧ s.2.1 < s.2.2 ∧ s.2.2 < P.size

theorem Shows.edges (hF : ∀ t ∈ F, IsBase x t) {P : Pattern} {φ : ℕ → V} (h : Shows (orthGraph x) F u v P φ) (hP : P.Sorted) :
    ∀ e ∈ P.edges, (orthGraph x).Adj (φ e.1) (φ e.2) := by
  classical
  intro e he
  rcases List.mem_append.1 he with k | k
  · exact h.adj e k
  obtain ⟨s, hs, k⟩ := List.mem_flatMap.1 k
  obtain ⟨l1, l2, l3⟩ := hP s hs
  have ht : ({φ s.1, φ s.2.1, φ s.2.2} : Finset V) ∈ F := (h.list _).2 ⟨s, hs, fun w => by simp⟩
  have cl := fun {a b} (ha) (hb) (hab) => (hF _ ht).isClique (x := a) ha (y := b) hb hab
  have ne : ∀ i j, i < P.size → j < P.size → i ≠ j → φ i ≠ φ j := fun i j hi hj hij e => hij (h.inj i j hi hj e)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with rfl | rfl | rfl
  · exact cl (by simp) (by simp) (ne _ _ (by omega) (by omega) (by omega))
  · exact cl (by simp) (by simp) (ne _ _ (by omega) (by omega) (by omega))
  · exact cl (by simp) (by simp) (ne _ _ (by omega) (by omega) (by omega))

/-- The exchange of the letters for case 9: `A C B E D L M N O Q P F G H I J K`. -/
def swap9 (i : ℕ) : ℕ := [0, 2, 1, 4, 3, 11, 12, 13, 14, 16, 15, 5, 6, 7, 8, 9, 10].getD i 0

theorem swap9_ok : ∀ i < 17, ∀ j < 17, i ≠ j → swap9 i < 17 ∧ swap9 j < 17 ∧ swap9 i ≠ swap9 j := by decide

/-- **057b, theorem**: six bases of real rays that force equality of two different rays show pattern 7 (more right angles and unused rays are
allowed).  Hypothesis: the computed list of nine patterns. -/
theorem six_bases (h9 : NinePatterns) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h6 : F.card = 6) (hne : u ≠ v)
    (h : ¬Occurs (orthGraph x) F u v true false) (h' : ¬Occurs (orthGraph x) F u v false true) :
    ¬(orthGraph x).Adj u v ∧ ∃ φ, Shows (orthGraph x) F u v seventh φ := by
  classical
  have hG := noSquare hx
  have h1 : ∃ c, Colours (orthGraph x) F c ∧ u ∈ c := by
    by_contra hcon
    have := never_one hx hF hcon
    have := Finset.card_filter_le F fun t => u ∉ t
    omega
  have nuv : ¬(orthGraph x).Adj u v := by
    obtain ⟨c, hc, hu⟩ := h1
    exact hc.indep u hu v (not_occurs h hc hu)
  refine ⟨nuv, ?_⟩
  obtain ⟨P, hP, φ, hs⟩ := h9 V (orthGraph x) F u v hG hF h6 hne h h' h1
  have nBD : ¬(orthGraph x).Adj (φ 1) (φ 3) := by
    rcases hs.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact nuv
    · exact fun k => nuv k.symm
  have hne' : ∀ i j, i < P.size ∧ j < P.size ∧ i ≠ j → φ i ≠ φ j := fun i j hij e => hij.2.2 (hs.inj i j hij.1 hij.2.1 e)
  simp only [patterns, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ed := hs.edges hF (by unfold Pattern.Sorted; decide)
    obtain ⟨t, X, Y, Z, k⟩ := named_of hx hne' ed (by decide) nBD
    exact (no_flat k (hne' 0 1 (by decide)) (i := 10) (j := 11) (k := 12) (i' := 13) (j' := 14) (k' := 15) (g := 6) (by decide) (by decide) (by decide)).elim
  · have ed := hs.edges hF (by unfold Pattern.Sorted; decide)
    obtain ⟨t, X, Y, Z, k⟩ := named_of hx hne' ed (by decide) nBD
    exact (no_flat k (hne' 0 1 (by decide)) (i := 7) (j := 8) (k := 9) (i' := 10) (j' := 11) (k' := 12) (g := 5) (by decide) (by decide) (by decide)).elim
  · have ed := hs.edges hF (by unfold Pattern.Sorted; decide)
    obtain ⟨t, X, Y, Z, k⟩ := named_of hx hne' ed (by decide) nBD
    exact (no_both k (hne' 0 1 (by decide)) (i := 6) (j := 7) (k := 5) (i' := 8) (j' := 9) (by decide) (by decide)).elim
  · have ed := hs.edges hF (by unfold Pattern.Sorted; decide)
    obtain ⟨t, X, Y, Z, k⟩ := named_of hx hne' ed (by decide) nBD
    exact (no_both k (hne' 0 1 (by decide)) (i := 6) (j := 7) (k := 5) (i' := 8) (j' := 9) (by decide) (by decide)).elim
  · have ed := hs.edges hF (by unfold Pattern.Sorted; decide)
    obtain ⟨t, X, Y, Z, k⟩ := named_of hx hne' ed (by decide) nBD
    exact (no5 k).elim
  · have ed := hs.edges hF (by unfold Pattern.Sorted; decide)
    obtain ⟨t, X, Y, Z, k⟩ := named_of hx hne' ed (by decide) nBD
    exact (no6 k).elim
  · exact ⟨φ, hs⟩
  · have ed := hs.edges hF (by unfold Pattern.Sorted; decide)
    obtain ⟨t, X, Y, Z, k⟩ := named_of hx hne' ed (by decide) nBD
    exact (no8 k).elim
  · have ed := hs.edges hF (by unfold Pattern.Sorted; decide)
    -- the mates `C, E` are not at a right angle either
    have nCE : ¬(orthGraph x).Adj (φ 2) (φ 4) := fun k => by
      have e : φ 2 = φ 3 := common_unique hG (hne' 0 4 (by decide)) (ed (0, 2) (by decide)) k.symm (ed (0, 3) (by decide)) (ed (3, 4) (by decide)).symm
      exact hne' 2 3 (by decide) e
    have hne9 : ∀ i j, i < 17 ∧ j < 17 ∧ i ≠ j → φ (swap9 i) ≠ φ (swap9 j) := fun i j hij => hne' _ _ (swap9_ok i hij.1 j hij.2.1 hij.2.2)
    obtain ⟨t, X, Y, Z, k⟩ := named_of (φ := fun i => φ (swap9 i)) (n := 17) (L := Pattern.edges ⟨17, [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13), (14, 15, 16)],
      [(1, 5), (1, 8), (2, 11), (2, 14), (3, 12), (3, 15), (4, 6), (7, 9), (7, 11), (7, 15), (10, 12), (10, 14), (13, 16)]⟩) hx hne9 (fun e he => by
        have key : ∀ e ∈ Pattern.edges ⟨17, [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13), (14, 15, 16)],
            [(1, 5), (1, 8), (2, 11), (2, 14), (3, 12), (3, 15), (4, 6), (7, 9), (7, 11), (7, 15), (10, 12), (10, 14), (13, 16)]⟩,
            (swap9 e.1, swap9 e.2) ∈ Pattern.edges ⟨17, [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13), (14, 15, 16)],
              [(1, 5), (1, 8), (2, 11), (2, 14), (3, 12), (4, 6), (4, 9), (5, 13), (6, 15), (7, 10), (8, 15), (9, 13), (13, 16)]⟩ ∨
            (swap9 e.2, swap9 e.1) ∈ Pattern.edges ⟨17, [(0, 1, 2), (0, 3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13), (14, 15, 16)],
              [(1, 5), (1, 8), (2, 11), (2, 14), (3, 12), (4, 6), (4, 9), (5, 13), (6, 15), (7, 10), (8, 15), (9, 13), (13, 16)]⟩ := by decide +kernel
        rcases key e he with k | k
        · exact ed _ k
        · exact (ed _ k).symm) (by decide) nCE
    exact (no8 k).elim

/-- **The consequences**: exactly 17 rays occur in the six bases (so `u, v` are among them), at least 10 other pairs, the bases through `u` and `v` share
the common perpendicular `A`, there are two gadgets, for `B, E` and for `C, D`, and the overlap is in `[√8/3, 1)`.  This is the third row of the table of 057. -/
theorem row_three (h9 : NinePatterns) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h6 : F.card = 6) (hne : u ≠ v)
    (h : ¬Occurs (orthGraph x) F u v true false) (h' : ¬Occurs (orthGraph x) F u v false true) :
    (rays F u v).card = 17 ∧ (∀ w ∈ rays F u v, ∃ t ∈ F, w ∈ t) ∧ 10 ≤ (extra (orthGraph x) F u v).card ∧
      (∃ A ∈ rays F u v, (∃ t ∈ F, A ∈ t ∧ u ∈ t) ∧ ∃ t ∈ F, A ∈ t ∧ v ∈ t) ∧
      √8 / 3 ≤ overlap (x u) (x v) ∧ overlap (x u) (x v) < 1 ∧
      ∃ φ : ℕ → V, Shows (orthGraph x) F u v seventh φ ∧ (∃ t₁ ∈ F, ∃ t₂ ∈ F, Gadget (orthGraph x) (φ 1) (φ 4) t₁ t₂) ∧
        ∃ t₃ ∈ F, ∃ t₄ ∈ F, Gadget (orthGraph x) (φ 2) (φ 3) t₃ t₄ := by
  classical
  obtain ⟨-, φ, hs⟩ := six_bases h9 hx hF h6 hne h h'
  have hG := noSquare hx
  have ed := hs.edges hF (P := seventh) (by unfold Pattern.Sorted; decide)
  have nm : ∀ i j, i < 17 → j < 17 → φ i = φ j → i = j := hs.inj
  have mem : ∀ i, i < 17 → ∃ s ∈ seventh.triples, i = s.1 ∨ i = s.2.1 ∨ i = s.2.2 := by decide
  have inF : ∀ s ∈ seventh.triples, ({φ s.1, φ s.2.1, φ s.2.2} : Finset V) ∈ F := fun s hs' => (hs.list _).2 ⟨s, hs', fun w => by simp⟩
  have occ : ∀ i, i < 17 → ∃ t ∈ F, φ i ∈ t := fun i hi => by
    obtain ⟨s, hs', k⟩ := mem i hi
    exact ⟨_, inF s hs', by rcases k with rfl | rfl | rfl <;> simp⟩
  have size : ∀ s ∈ seventh.triples, s.1 < 17 ∧ s.2.1 < 17 ∧ s.2.2 < 17 := by decide
  have uv : (∃ i, i < 17 ∧ u = φ i) ∧ ∃ i, i < 17 ∧ v = φ i := by
    rcases hs.ends with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨⟨1, by norm_num, e1⟩, 3, by norm_num, e2⟩
    · exact ⟨⟨3, by norm_num, e1⟩, 1, by norm_num, e2⟩
  have all : ∀ w ∈ rays F u v, ∃ i, i < 17 ∧ w = φ i := by
    intro w hw
    rcases mem_rays.1 hw with rfl | rfl | ⟨t, ht, hwt⟩
    · exact uv.1
    · exact uv.2
    · obtain ⟨s, hs', k⟩ := (hs.list t).1 ht
      obtain ⟨l1, l2, l3⟩ := size s hs'
      rcases (k w).1 hwt with rfl | rfl | rfl
      exacts [⟨_, l1, rfl⟩, ⟨_, l2, rfl⟩, ⟨_, l3, rfl⟩]
  have cnt := count_le (G := orthGraph x) (F := F) (u := u) (v := v) (fun i : Fin 17 => φ i) (fun i j e => Fin.ext (nm i j i.2 j.2 e))
    (fun i => mem_rays.2 (Or.inr (Or.inr (occ i i.2)))) {s(1, 5), s(1, 8), s(2, 11), s(2, 14), s(3, 12), s(3, 15), s(4, 6), s(4, 9), s(7, 10), s(13, 16)} (by
      intro i j hij
      have k : ∀ i j : Fin 17, s(i, j) ∈ ({s(1, 5), s(1, 8), s(2, 11), s(2, 14), s(3, 12), s(3, 15), s(4, 6), s(4, 9), s(7, 10), s(13, 16)} : Finset (Sym2 (Fin 17))) →
          (((i : ℕ), (j : ℕ)) ∈ seventh.edges ∨ ((j : ℕ), (i : ℕ)) ∈ seventh.edges) ∧
          ∀ s ∈ seventh.triples, ¬(((i : ℕ) = s.1 ∨ (i : ℕ) = s.2.1 ∨ (i : ℕ) = s.2.2) ∧ ((j : ℕ) = s.1 ∨ (j : ℕ) = s.2.1 ∨ (j : ℕ) = s.2.2)) := by decide +kernel
      obtain ⟨k1, k2⟩ := k i j hij
      refine ⟨by rcases k1 with k | k; exacts [ed _ k, (ed _ k).symm], fun t ht hh => ?_⟩
      obtain ⟨s, hs', k⟩ := (hs.list t).1 ht
      obtain ⟨l1, l2, l3⟩ := size s hs'
      rw [k, k] at hh
      refine k2 s hs' ⟨?_, ?_⟩
      · rcases hh.1 with e | e | e
        exacts [Or.inl (nm _ _ i.2 l1 e), Or.inr (Or.inl (nm _ _ i.2 l2 e)), Or.inr (Or.inr (nm _ _ i.2 l3 e))]
      · rcases hh.2 with e | e | e
        exacts [Or.inl (nm _ _ j.2 l1 e), Or.inr (Or.inl (nm _ _ j.2 l2 e)), Or.inr (Or.inr (nm _ _ j.2 l3 e))])
  have le17 : (rays F u v).card ≤ 17 := by
    have : rays F u v ⊆ (Finset.range 17).image φ := fun w hw => by
      obtain ⟨i, hi, rfl⟩ := all w hw; exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)
    exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
  have t1 := inF (0, 1, 2) (by decide)
  have t2 := inF (0, 3, 4) (by decide)
  -- the overlap, from the gadget for `B, E`
  have fo : ∀ {r s p q z : ℕ}, (r < 17 ∧ s < 17 ∧ p < 17 ∧ q < 17 ∧ z < 17 ∧ p ≠ q ∧ p ≠ z ∧ q ≠ z ∧ r ≠ p ∧ r ≠ q ∧ r ≠ z ∧ s ≠ p ∧ s ≠ q ∧ s ≠ z) →
      (p, q, z) ∈ seventh.triples → (r, p) ∈ seventh.edges → (s, q) ∈ seventh.edges → Forced (orthGraph x) (φ r) (φ s) {φ p, φ q, φ z} (φ p) (φ q) (φ z) := by
    intro r s p q z ⟨h1, h2, h3, h4, h5, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ ht e1 e2
    have ne : ∀ i j, i < 17 → j < 17 → i ≠ j → φ i ≠ φ j := fun i j hi hj hij e => hij (nm i j hi hj e)
    have r0 : φ r ∉ ({φ p, φ q, φ z} : Finset V) := by simp [ne r p h1 h3 n4, ne r q h1 h4 n5, ne r z h1 h5 n6]
    have s0 : φ s ∉ ({φ p, φ q, φ z} : Finset V) := by simp [ne s p h2 h3 n7, ne s q h2 h4 n8, ne s z h2 h5 n9]
    have c := hF _ (inF _ ht)
    exact ⟨fun w => by simp, ne p q h3 h4 n1, ne p z h3 h5 n2, ne q z h4 h5 n3, r0, s0, ed _ e1, ed _ e2,
      fun k => ne p z h3 h5 n2 (near_unique hG c r0 (by simp) (by simp) (ed _ e1) k), fun k => ne q z h4 h5 n3 (near_unique hG c s0 (by simp) (by simp) (ed _ e2) k)⟩
  have dj : Disjoint ({φ 5, φ 6, φ 7} : Finset V) {φ 8, φ 9, φ 10} := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with e | e | e <;> exact absurd (nm _ _ (by norm_num) (by norm_num) e) (by norm_num)
  have g : Gadget (orthGraph x) (φ 1) (φ 4) {φ 5, φ 6, φ 7} {φ 8, φ 9, φ 10} :=
    ⟨dj, _, _, _, _, _, _, fo (by decide) (by decide) (by decide) (by decide), fo (by decide) (by decide) (by decide) (by decide), ed (7, 10) (by decide)⟩
  have dj' : Disjoint ({φ 11, φ 12, φ 13} : Finset V) {φ 14, φ 15, φ 16} := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with e | e | e <;> exact absurd (nm _ _ (by norm_num) (by norm_num) e) (by norm_num)
  have g' : Gadget (orthGraph x) (φ 2) (φ 3) {φ 11, φ 12, φ 13} {φ 14, φ 15, φ 16} :=
    ⟨dj', _, _, _, _, _, _, fo (by decide) (by decide) (by decide) (by decide), fo (by decide) (by decide) (by decide) (by decide), ed (13, 16) (by decide)⟩
  have o1 := gadget_overlap hx (hF _ (inF (5, 6, 7) (by decide))) (hF _ (inF (8, 9, 10) (by decide))) g
  have ne : ∀ i j, i < 17 → j < 17 → i ≠ j → φ i ≠ φ j := fun i j hi hj hij e => hij (nm i j hi hj e)
  have o2 := mate_overlap hx (hF _ t2) (y := φ 3) (a := φ 4) (b := φ 0) (w := φ 1)
    ⟨ne 3 4 (by norm_num) (by norm_num) (by norm_num), ne 3 0 (by norm_num) (by norm_num) (by norm_num), ne 4 0 (by norm_num) (by norm_num) (by norm_num),
      fun w => by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩ (ed (0, 1) (by decide)).symm
  have o3 : √8 / 3 ≤ overlap (x (φ 1)) (x (φ 3)) := root_bound (overlap_nonneg _ _) (by
    have := overlap_nonneg (x (φ 1)) (x (φ 4)); nlinarith)
  refine ⟨le_antisymm le17 cnt.1, fun w hw => ?_, ?_, ⟨φ 0, mem_rays.2 (Or.inr (Or.inr (occ 0 (by norm_num)))), ?_⟩, ?_, overlap_lt_one hx hne, φ, hs,
    ⟨_, inF (5, 6, 7) (by decide), _, inF (8, 9, 10) (by decide), g⟩, _, inF (11, 12, 13) (by decide), _, inF (14, 15, 16) (by decide), g'⟩
  · obtain ⟨i, hi, rfl⟩ := all w hw; exact occ i hi
  · exact le_trans (by decide +kernel) cnt.2
  · rcases hs.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨_, t1, by simp, by simp⟩, _, t2, by simp, by simp⟩
    · exact ⟨⟨_, t2, by simp, by simp⟩, _, t1, by simp, by simp⟩
  · rcases hs.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact o3
    · rw [overlap_comm]; exact o3

end TypeCosts
