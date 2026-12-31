import RigidFifteen.Copied

/-! # Three-colourings: a search by the kernel, least degree three, transport -/

open TriangleRules
open SevenAndThree (RealRays NoSquare)

namespace RigidFifteen

/-! ### The search -/

/-- Colour the next `n` vertices; `l` lists the colours of the vertices before. -/
def search (L : List (ℕ × ℕ)) : ℕ → List ℕ → Bool
  | 0, _ => true
  | n + 1, l => (List.range 3).any fun k => (L.all fun e => !(max e.1 e.2 == l.length && l.getD (min e.1 e.2) 3 == k)) && search L n (l ++ [k])

theorem search_of {L : List (ℕ × ℕ)} {c : ℕ → ℕ} (h3 : ∀ i, c i < 3) (hc : ∀ e ∈ L, e.1 ≠ e.2 ∧ c e.1 ≠ c e.2) (n : ℕ) : ∀ m, search L n ((List.range m).map c) = true := by
  induction n with
  | zero => intro m; rfl
  | succ n ih =>
    intro m
    rw [search, List.any_eq_true]
    refine ⟨c m, List.mem_range.2 (h3 m), ?_⟩
    rw [Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun e he => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hc e he
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro k
      simp only [Bool.and_eq_true, beq_iff_eq, List.length_map, List.length_range] at k
      obtain ⟨k1, k2⟩ := k
      have lt : min e.1 e.2 < m := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt] at k2
      simp only [Option.map_some, Option.getD_some] at k2
      rcases le_total e.1 e.2 with o | o
      · rw [min_eq_left o] at k2; rw [max_eq_right o] at k1; exact h2 (by rw [k1, k2])
      · rw [min_eq_right o] at k2; rw [max_eq_left o] at k1; exact h2 (by rw [k1, k2])
    · have := ih (m + 1)
      rwa [List.range_succ, List.map_append] at this

/-- **No colouring found: none exists.**  `o` is an order of the vertices, `M` the edges in the new numbers. -/
theorem not_colorable {n : ℕ} {L M : List (ℕ × ℕ)} (o : List ℕ) (hM : (M.all fun e => e.1 != e.2 && decide (o.getD e.1 0 < n) && decide (o.getD e.2 0 < n) && o.getD e.1 0 != o.getD e.2 0 &&
    (L.contains (o.getD e.1 0, o.getD e.2 0) || L.contains (o.getD e.2 0, o.getD e.1 0))) = true) (h : search M n [] = false) : ¬(listGraph n L).Colorable 3 := by
  rintro ⟨C⟩
  let c : ℕ → ℕ := fun i => if hi : o.getD i 0 < n then (C ⟨o.getD i 0, hi⟩).val else 0
  have := search_of (L := M) (c := c) (fun i => by simp only [c]; split_ifs <;> omega) (fun e he => by
    have k := List.all_eq_true.1 hM e he
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.or_eq_true, List.contains_iff_mem] at k
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := k
    refine ⟨h1, ?_⟩
    have a : (listGraph n L).Adj ⟨_, h2⟩ ⟨_, h3⟩ := ⟨fun k => h4 (congrArg Fin.val k), h5⟩
    have := C.valid a
    simp only [c, h2, h3, dite_true]
    exact fun k => this (Fin.ext k)) n 0
  rw [List.range_zero, List.map_nil, h] at this
  exact absurd this (by decide)

/-! ### Transport -/

variable {V W : Type}

theorem Critical.iso {G : SimpleGraph V} {H : SimpleGraph W} (h : Critical G) (e : G ≃g H) : Critical H := by
  refine ⟨fun k => h.1 (colorable_iso e.symm k), fun w => ?_⟩
  refine (h.2 (e.symm w)).of_hom (⟨fun u => ⟨e.symm u.1, fun k => u.2 (e.symm.injective k)⟩, fun {a b} hab => ?_⟩ : H.induce {u | u ≠ w} →g G.induce {u | u ≠ e.symm w})
  exact e.symm.map_rel_iff.2 hab

/-- Colourings of parts. -/
theorem colorable_mono {G : SimpleGraph V} {S T : Set V} (h : S ⊆ T) {n : ℕ} (k : (G.induce T).Colorable n) : (G.induce S).Colorable n :=
  k.of_hom ⟨fun v => ⟨v.1, h v.2⟩, fun {_ _} e => e⟩

/-- **Inclusion-minimal**: every proper part has a proper three-colouring. -/
theorem critical_iff {G : SimpleGraph V} : Critical G ↔ ¬G.Colorable 3 ∧ ∀ S : Set V, S ≠ Set.univ → (G.induce S).Colorable 3 := by
  refine and_congr_right fun _ => ⟨fun h S hS => ?_, fun h v => h _ fun e => ?_⟩
  · obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem S).1 hS
    exact colorable_mono (T := {w | w ≠ v}) (fun w hw (k : w = v) => hv (k ▸ hw)) (h v)
  · have : v ∈ {w | w ≠ v} := e ▸ Set.mem_univ v
    exact this rfl

/-- **"A vertex of smaller degree can be coloured last."** -/
theorem Critical.degree [Finite V] {G : SimpleGraph V} (h : Critical G) (v : V) : 3 ≤ (G.neighborSet v).ncard := by
  classical
  by_contra lt
  obtain ⟨C⟩ := h.2 v
  let c : V → Fin 3 := fun w => if hw : w ≠ v then C ⟨w, hw⟩ else 0
  have hS : (c '' G.neighborSet v).ncard < 3 := lt_of_le_of_lt (Set.ncard_image_le (Set.toFinite _)) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, k ∉ c '' G.neighborSet v := by
    by_contra n
    push Not at n
    rw [Set.eq_univ_of_forall n, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hS
    omega
  refine h.1 ⟨SimpleGraph.Coloring.mk (fun w => if w = v then k else c w) fun {a b} hab => ?_⟩
  by_cases ha : a = v
  · subst ha
    have hb : b ≠ a := hab.ne'
    simp only [ite_true, hb, ite_false]
    exact fun e => hk ⟨b, hab, e.symm⟩
  · by_cases hb : b = v
    · subst hb
      simp only [ite_true, ha, ite_false]
      exact fun e => hk ⟨a, hab.symm, e⟩
    · simp only [ha, hb, ite_false, c, ne_eq, not_false_eq_true, dite_true]
      exact C.valid (v := ⟨a, ha⟩) (w := ⟨b, hb⟩) hab

/-- A part without a proper three-colouring contains an inclusion-minimal one. -/
theorem exists_critical (G : SimpleGraph V) [Finite V] (S : Finset V) (h : ¬(G.induce (S : Set V)).Colorable 3) : ∃ T ⊆ S, Critical (G.induce (T : Set V)) := by
  classical
  obtain ⟨T, hT', min⟩ := Finset.exists_min_image (S.powerset.filter fun T : Finset V => ¬(G.induce (T : Set V)).Colorable 3) Finset.card ⟨S, by simp [h]⟩
  obtain ⟨hT, n⟩ : T ⊆ S ∧ ¬(G.induce (T : Set V)).Colorable 3 := by simpa using hT'
  refine ⟨T, hT, n, fun v => ?_⟩
  by_contra k
  have := min (T.erase v.1) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hT), fun k' => k ?_⟩)
  · have := Finset.card_erase_lt_of_mem v.2; omega
  · refine k'.of_hom (⟨fun u => ⟨u.1.1, by
      rw [Finset.mem_coe, Finset.mem_erase]; exact ⟨fun e => u.2 (Subtype.ext e), u.1.2⟩⟩, fun {a b} hab => hab⟩ : (G.induce (T : Set V)).induce {w | w ≠ v} →g G.induce ((T.erase v.1 : Finset V) : Set V))

/-! ### The two graphs -/

/-- Colours of the graph without `v`: row `v` of the table, one number below 3 for each vertex. -/
theorem deleted {n : ℕ} {L : List (ℕ × ℕ)} (c : List (List ℕ)) (h : (List.range n).all (fun v => L.all fun e => e.1 == v || e.2 == v || (c.getD v []).getD e.1 0 % 3 != (c.getD v []).getD e.2 0 % 3) = true) (v : Fin n) :
    ((listGraph n L).induce {w | w ≠ v}).Colorable 3 := by
  have key : ∀ i j : Fin n, i ≠ v → j ≠ v → (i.val, j.val) ∈ L → (c.getD v []).getD i 0 % 3 ≠ (c.getD v []).getD j 0 % 3 := fun i j hi hj hL => by
    have := List.all_eq_true.1 (List.all_eq_true.1 h v (List.mem_range.2 v.2)) _ hL
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at this
    rcases this with (k | k) | k
    exacts [absurd (Fin.ext k) hi, absurd (Fin.ext k) hj, k]
  refine ⟨SimpleGraph.Coloring.mk (fun w => ⟨(c.getD v []).getD w.1 0 % 3, Nat.mod_lt _ (by norm_num)⟩) fun {a b} hab e => ?_⟩
  have e := Fin.val_eq_of_eq e
  rcases hab.2 with k | k
  exacts [key a.1 b.1 a.2 b.2 k e, key b.1 a.1 b.2 a.2 k e.symm]

def col15 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 1, 2, 2, 2],
    [0, 0, 0, 0, 0, 1, 0, 1, 2, 1, 2, 2, 2, 2, 1],
    [0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 1, 0, 0, 1, 1],
    [0, 0, 1, 0, 1, 2, 1, 0, 1, 2, 0, 0, 2, 1, 2],
    [0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 2, 0, 2, 2, 2],
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 1, 2, 2, 2],
    [0, 0, 0, 0, 0, 1, 0, 1, 2, 1, 2, 2, 2, 2, 1],
    [0, 0, 1, 0, 2, 1, 1, 0, 1, 1, 2, 0, 0, 2, 2],
    [0, 0, 1, 1, 1, 2, 1, 0, 0, 2, 0, 0, 2, 1, 2],
    [0, 0, 0, 1, 1, 1, 2, 1, 2, 0, 0, 2, 0, 2, 1],
    [0, 0, 1, 0, 1, 2, 1, 0, 1, 2, 0, 0, 2, 1, 2],
    [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2],
    [0, 0, 1, 0, 2, 1, 1, 0, 1, 1, 2, 0, 0, 2, 2],
    [0, 0, 0, 1, 0, 1, 2, 2, 2, 2, 0, 2, 1, 0, 1],
    [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0]]

def col13 : List (List ℕ) :=
  [[0, 0, 0, 1, 1, 1, 0, 1, 2, 2, 0, 2, 2],
    [0, 0, 1, 0, 0, 2, 2, 0, 2, 2, 1, 1, 1],
    [0, 0, 0, 1, 1, 1, 0, 1, 2, 0, 2, 2, 2],
    [0, 0, 1, 0, 1, 1, 1, 0, 2, 2, 0, 2, 2],
    [0, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1],
    [0, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2, 2, 1],
    [0, 0, 1, 1, 1, 1, 0, 0, 2, 2, 0, 2, 2],
    [0, 0, 1, 1, 1, 1, 0, 0, 2, 0, 2, 2, 2],
    [0, 0, 1, 2, 1, 1, 1, 0, 0, 2, 0, 2, 2],
    [0, 0, 1, 1, 2, 2, 0, 2, 2, 0, 0, 1, 1],
    [0, 0, 1, 1, 2, 2, 0, 2, 2, 0, 0, 1, 1],
    [0, 0, 1, 1, 1, 1, 2, 0, 2, 2, 0, 0, 2],
    [0, 0, 1, 1, 1, 1, 0, 2, 2, 0, 2, 2, 0]]

theorem critical15 : Critical graph15 := ⟨not_colorable (M := [(0,1), (0,2), (1,2), (1,3), (1,4), (3,4), (3,5), (3,6), (5,6), (2,7), (5,7), (5,8), (7,8), (4,9), (7,9), (1,10), (8,10), (6,11), (9,11), (10,11), (0,12), (5,12), (4,13), (12,13), (2,14), (6,14), (13,14)])
    [0, 13, 5, 1, 9, 14, 6, 11, 2, 4, 7, 12, 8, 3, 10] (by decide +kernel) (by decide +kernel), deleted col15 (by decide +kernel)⟩
theorem critical13 : Critical graph13 := ⟨not_colorable (M := [(0,1), (0,2), (1,2), (2,3), (2,4), (3,4), (0,5), (0,6), (5,6), (3,7), (6,7), (1,8), (7,8), (4,9), (5,9), (8,9), (1,10), (8,10), (4,11), (6,11), (10,11), (3,12), (5,12), (10,12)])
    [0, 2, 8, 1, 3, 5, 11, 4, 9, 10, 7, 6, 12] (by decide +kernel) (by decide +kernel), deleted col13 (by decide +kernel)⟩

theorem tri15 : ∀ a b, graph15.Adj a b → ∀ c, graph15.Adj a c → graph15.Adj b c → ({a, b, c} : Finset (Fin 15)) ∈ bases15 := by decide +kernel
theorem tri13 : ∀ a b, graph13.Adj a b → ∀ c, graph13.Adj a c → graph13.Adj b c → ∃ v ∈ ({a, b, c} : Finset (Fin 13)), v ∈ ({0, 1, 7} : Finset (Fin 13)) := by decide +kernel
theorem back15 : ∀ s ∈ bases15, (∀ a ∈ s, ∀ b ∈ s, a ≠ b → graph15.Adj a b) ∧ s.card = 3 := by
  intro s hs
  simp only [bases15, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> decide +kernel

/-- **Exactly four bases.** -/
theorem bases_exact (s : Finset (Fin 15)) : graph15.IsNClique 3 s ↔ s ∈ bases15 := by
  constructor
  · intro h
    obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 h
    exact tri15 a b h1 c h2 h3
  · intro h
    obtain ⟨h1, h2⟩ := back15 s h
    exact ⟨fun a ha b hb => h1 a ha b hb, h2⟩

/-- **Six labels on none.** -/
theorem loose_exact (v : Fin 15) : v ∈ loose ↔ ¬InBase graph15 v := by
  have k : ∀ v : Fin 15, v ∈ loose ↔ ¬∃ s ∈ bases15, v ∈ s := by
    simp only [bases15, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]; decide +kernel
  rw [k v, not_iff_not]
  constructor
  · rintro ⟨s, hs, vs⟩
    have h := (bases_exact s).2 hs
    have c : (s.erase v).card = 2 := by rw [Finset.card_erase_of_mem vs, h.2]
    obtain ⟨a, b, ab, e⟩ := Finset.card_eq_two.1 c
    have ha : a ∈ s.erase v := by rw [e]; simp
    have hb : b ∈ s.erase v := by rw [e]; simp
    obtain ⟨a1, a2⟩ := Finset.mem_erase.1 ha
    obtain ⟨b1, b2⟩ := Finset.mem_erase.1 hb
    exact ⟨a, b, h.1 vs a2 a1.symm, h.1 vs b2 b1.symm, h.1 a2 b2 ab⟩
  · rintro ⟨a, b, h1, h2, h3⟩
    exact ⟨{v, a, b}, tri15 v a h1 b h2 h3, by simp⟩

theorem meet15 : ∀ s ∈ bases15, ∃ v ∈ s, v ∈ ({13, 14} : Finset (Fin 15)) := by
  intro s hs
  simp only [bases15, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> decide +kernel

/-- **The fifteen have a KS colouring**: 13 and 14 are the ones. -/
theorem ks15 : IsColouring graph15 {13, 14} := ⟨by decide +kernel, fun t ht => meet15 t ((bases_exact t).1 ht)⟩

/-- **The thirteen have one too.** -/
theorem ks13 : IsColouring graph13 {0, 1, 7} := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  exact tri13 a b h1 c h2 h3

end RigidFifteen
