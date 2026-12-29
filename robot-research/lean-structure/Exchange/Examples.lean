import Exchange.Main

/-!
# Controls

* `sharp_29`, `sharp_30`: families of 11 triples on 29 and 30 points with exactly 3 and 5 loose
  ones, so the bound `2n - 5T` cannot be improved by counting alone; `cover_needed`: false if a
  vertex lies in no triple.
* `k4_critical`, `k4_noColouring`: the hypotheses for graphs can be met.
* `uncolourable_needed`: `common_defect_part` is false for a graph with a colouring, also if both
  assignments have a defect.
* `ck_isKS`, `ck_wrongOnlyAt`, `ck_one_gap`: the 31 rays of Conway and Kochen meet the hypotheses
  of `linked_gaps` and of `lemmaH`.  `ks_needed`: `linked_gaps` is false for a colourable set.
-/

open scoped InnerProductSpace symmDiff
open TriangleRules

namespace Exchange.Examples

/-! ### Loose bases -/

/-- Three loose triples and four pairs of triples with a common point. -/
def fam29 : Finset (Finset (Fin 29)) :=
  {{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {9, 10, 11}, {9, 12, 13}, {14, 15, 16}, {14, 17, 18},
    {19, 20, 21}, {19, 22, 23}, {24, 25, 26}, {24, 27, 28}}

/-- Five loose triples and three pairs of triples with a common point. -/
def fam30 : Finset (Finset (Fin 30)) :=
  {{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {9, 10, 11}, {12, 13, 14}, {15, 16, 17}, {15, 18, 19},
    {20, 21, 22}, {20, 23, 24}, {25, 26, 27}, {25, 28, 29}}

set_option maxRecDepth 100000 in
theorem sharp_29 : (∀ t ∈ fam29, t.card = 3) ∧ (∀ v, ∃ t ∈ fam29, v ∈ t) ∧ fam29.card = 11 ∧
    (loose fam29).card = 3 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro t ht
  simp only [fam29, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option maxRecDepth 100000 in
theorem sharp_30 : (∀ t ∈ fam30, t.card = 3) ∧ (∀ v, ∃ t ∈ fam30, v ∈ t) ∧ fam30.card = 11 ∧
    (loose fam30).card = 5 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro t ht
  simp only [fam30, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Without "every vertex lies in a triple": one point, no triple. -/
theorem cover_needed : ¬∀ T : Finset (Finset (Fin 1)), (∀ t ∈ T, t.card = 3) →
    2 * Fintype.card (Fin 1) ≤ 5 * T.card + (loose T).card :=
  fun h => absurd (h ∅ (by simp)) (by decide)

/-! ### Graphs -/

section
open Classical

theorem tri_ex {V : Type} [Fintype V] {G : SimpleGraph V} {a b d : V} (h1 : G.Adj a b)
    (h2 : G.Adj a d) (h3 : G.Adj b d) : ∃ t ∈ G.cliqueFinset 3, ∀ v ∈ t, v = a ∨ v = b ∨ v = d :=
  ⟨_, tri_of_adj h1 h2 h3, by simp⟩

theorem tri_card {V : Type} [Fintype V] {G : SimpleGraph V} {t : Finset V}
    (h : t ∈ G.cliqueFinset 3) : t.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.1 h).card_eq

end

theorem k4_uncol (c : Set (Fin 4)) (hc : ∀ v ∈ c, ∀ w ∈ c, ¬(⊤ : SimpleGraph (Fin 4)).Adj v w) :
    ∃ a b d : Fin 4, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ a ∉ c ∧ b ∉ c ∧ d ∉ c := by
  by_cases h : ∃ v, v ∈ c
  · obtain ⟨v, hv⟩ := h
    have key : ∀ w, w ≠ v → w ∉ c := fun w hw hwc => hc w hwc v hv hw
    have : ∀ v : Fin 4, ∃ a b d : Fin 4, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ a ≠ v ∧ b ≠ v ∧ d ≠ v := by decide
    obtain ⟨a, b, d, h1, h2, h3, h4, h5, h6⟩ := this v
    exact ⟨a, b, d, h1, h2, h3, key a h4, key b h5, key d h6⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, fun e => h ⟨_, e⟩, fun e => h ⟨_, e⟩,
      fun e => h ⟨_, e⟩⟩

/-- The complete graph on four vertices is critical. -/
theorem k4_critical : Critical (⊤ : SimpleGraph (Fin 4)) := by
  classical
  constructor
  · intro c hc
    obtain ⟨a, b, d, h1, h2, h3, h4, h5, h6⟩ := k4_uncol c hc
    obtain ⟨t, ht, h⟩ := tri_ex (G := (⊤ : SimpleGraph (Fin 4))) h1 h2 h3
    refine ⟨t, ht, fun v hv => ?_⟩
    rcases h v hv with rfl | rfl | rfl <;> assumption
  · intro q
    obtain ⟨r, hr⟩ : ∃ r : Fin 4, r ≠ q := exists_ne q
    refine ⟨{r}, fun h => hr (by simpa using h.symm), ?_, ?_⟩
    · rintro v rfl w rfl; simp
    · intro t ht hq
      refine ⟨r, ?_, rfl⟩
      by_contra hrt
      have h3 : t.card = 3 := tri_card ht
      have hsub : t ⊆ (Finset.univ.erase q).erase r := fun v hv =>
        Finset.mem_erase.2 ⟨fun e => hrt (e ▸ hv),
          Finset.mem_erase.2 ⟨fun e => hq (e ▸ hv), Finset.mem_univ _⟩⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hr, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), h3] at this
      simp at this

theorem k4_noColouring : NoColouring (⊤ : SimpleGraph (Fin 4)) := by
  classical
  exact noColouring_iff_graphUncolourable.2 (by convert k4_critical.uncol)

/-- Two edges 01 and 23 without a common vertex. -/
def twoEdges : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (i.1 < 2 ↔ j.1 < 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- For a graph with a colouring the conclusion of `common_defect_part` can fail, also when both
assignments have a defect: `c = {0, 1}`, `d = {2, 3}`. -/
theorem uncolourable_needed :
    let c : Set (Fin 4) := {v | v.1 < 2}
    let d : Set (Fin 4) := {v | ¬v.1 < 2}
    (∃ q, IsDefect twoEdges c q) ∧ (∃ q, IsDefect twoEdges d q) ∧
    ¬((∃ q, IsDefect twoEdges c q ∧ IsDefect twoEdges d q) ∨
      ∃ C : Part twoEdges c d, (∃ q, IsDefect twoEdges c q ∧ Meets q C.verts) ∧
        ∃ r, IsDefect twoEdges d r ∧ Meets r C.verts) := by
  intro c d
  -- there are no triangles
  have no3 : ∀ q : Finset (Fin 4), ¬twoEdges.IsNClique 3 q := by
    intro q hq
    rw [SimpleGraph.is3Clique_iff] at hq
    obtain ⟨a, b, e, h1, h2, h3, -⟩ := hq
    have : ∀ a b e : Fin 4, ¬((a ≠ b ∧ (a.1 < 2 ↔ b.1 < 2)) ∧ (a ≠ e ∧ (a.1 < 2 ↔ e.1 < 2)) ∧
      (b ≠ e ∧ (b.1 < 2 ↔ e.1 < 2))) := by decide
    exact this a b e ⟨h1, h2, h3⟩
  have pr : ∀ a b : Fin 4, a ≠ b → (a.1 < 2 ↔ b.1 < 2) → ∀ e : Set (Fin 4), a ∈ e → b ∈ e →
      IsDefect twoEdges e {a, b} := by
    intro a b hab hs e ha hb
    refine Or.inl ⟨?_, by simp [ha, hb]⟩
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, Finset.card_pair hab⟩
    simp only [Finset.coe_insert, Finset.coe_singleton]
    rintro v (rfl | rfl) w (rfl | rfl) hne
    · exact absurd rfl hne
    · exact ⟨hab, hs⟩
    · exact ⟨hab.symm, hs.symm⟩
    · exact absurd rfl hne
  have sub : ∀ e q, IsDefect twoEdges e q → ∀ v ∈ q, v ∈ e := by
    rintro e q (h | h)
    · exact h.2
    · exact absurd h.1 (no3 q)
  refine ⟨⟨_, pr 0 1 (by decide) (by decide) c (by simp [c]) (by simp [c])⟩,
    ⟨_, pr 2 3 (by decide) (by decide) d (by simp [d]) (by simp [d])⟩, ?_⟩
  rintro (⟨q, h1, h2⟩ | ⟨C, ⟨q, h1, v, hv, hv', eC⟩, r, h2, w, hw, hw', eD⟩)
  · rcases h1 with h | h
    · obtain ⟨v, hv⟩ : q.Nonempty := Finset.card_pos.1 (by rw [h.1.card_eq]; norm_num)
      exact sub d q h2 v hv (h.2 v hv)
    · exact no3 q h.1
  · have hr := SimpleGraph.ConnectedComponent.exact (eC.trans eD.symm)
    have inv : ∀ a b : ↥(c ∆ d), (twoEdges.induce (c ∆ d)).Reachable a b →
        (a.1.1 < 2 ↔ b.1.1 < 2) := by
      rintro a b ⟨p⟩
      induction p with
      | nil => rfl
      | cons h _ ih => exact (show twoEdges.Adj _ _ from h).2.trans ih
    exact sub d r h2 w hw ((inv _ _ hr).1 (sub c q h1 v hv))

/-! ### The 31 rays of Conway and Kochen -/

def rays : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 1), (0, 1, -2), (0, 1, -1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, -1), (0, 2, 1),
   (1, -1, -2), (1, -1, -1), (1, -1, 0), (1, -1, 1), (1, -1, 2), (1, 0, -2), (1, 0, -1), (1, 0, 0),
   (1, 0, 1), (1, 0, 2), (1, 1, -2), (1, 1, -1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, -1),
   (1, 2, 0), (1, 2, 1), (2, -1, -1), (2, -1, 0), (2, -1, 1), (2, 0, -1), (2, 0, 1)]

def z (i : Fin 31) : ℤ × ℤ × ℤ := rays.getD i.1 (0, 0, 0)
def dot (p q : ℤ × ℤ × ℤ) : ℤ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2
def vec (p : ℤ × ℤ × ℤ) : E := !₂[(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]

/-- The system. -/
noncomputable def ck (i : Fin 31) : E := vec (z i)

theorem inner_vec (p q : ℤ × ℤ × ℤ) : ⟪vec p, vec q⟫_ℝ = (dot p q : ℝ) := by
  rw [inner_eq]; simp [vec, dot]

theorem norm_vec (p : ℤ × ℤ × ℤ) : ‖vec p‖ ^ 2 = (dot p p : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_vec]

theorem ck_orth {i j : Fin 31} : ⟪ck i, ck j⟫_ℝ = 0 ↔ dot (z i) (z j) = 0 := by
  unfold ck; rw [inner_vec]; exact_mod_cast Iff.rfl

theorem near_vec {p : ℤ × ℤ × ℤ} {i : Fin 31} : Near (vec p) (ck i) ↔
    dot p p * dot (z i) (z i) < 2 * dot p (z i) ^ 2 := by
  unfold Near ck; rw [norm_vec, norm_vec, inner_vec]; exact_mod_cast Iff.rfl

/-- The 17 bases. -/
def tris : List (Fin 31 × Fin 31 × Fin 31) :=
  [(0, 3, 15), (0, 10, 20), (0, 24, 27), (1, 7, 15), (2, 4, 15), (2, 21, 26), (10, 18, 21),
   (3, 13, 30), (3, 14, 16), (3, 17, 29), (4, 19, 28), (10, 19, 22), (5, 6, 15), (8, 11, 20),
   (11, 14, 25), (9, 12, 20), (9, 16, 23)]

/-- No choice of one ray per listed base, pairwise not orthogonal, extends `one`. -/
def fails : List (Fin 31 × Fin 31 × Fin 31) → List (Fin 31) → Bool
  | [], _ => false
  | (a, b, d) :: ts, one =>
    (one.any (fun i => decide (i ≠ a ∧ dot (z i) (z a) = 0)) || fails ts (a :: one)) &&
    (one.any (fun i => decide (i ≠ b ∧ dot (z i) (z b) = 0)) || fails ts (b :: one)) &&
    (one.any (fun i => decide (i ≠ d ∧ dot (z i) (z d) = 0)) || fails ts (d :: one))

theorem fails_sound {c : Set (Fin 31)}
    (hc : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → dot (z v) (z w) ≠ 0) (ts : List (Fin 31 × Fin 31 × Fin 31)) :
    ∀ one : List (Fin 31), fails ts one = true → (∀ i ∈ one, i ∈ c) →
      ∃ t ∈ ts, t.1 ∉ c ∧ t.2.1 ∉ c ∧ t.2.2 ∉ c := by
  induction ts with
  | nil => intro one h; simp [fails] at h
  | cons t ts ih =>
    obtain ⟨a, b, d⟩ := t
    intro one h h1
    have go : ∀ e, (one.any (fun i => decide (i ≠ e ∧ dot (z i) (z e) = 0)) ||
        fails ts (e :: one)) = true → e ∈ c → ∃ t ∈ ts, t.1 ∉ c ∧ t.2.1 ∉ c ∧ t.2.2 ∉ c := by
      intro e he hec
      rw [Bool.or_eq_true, List.any_eq_true] at he
      rcases he with ⟨i, hi, hie⟩ | he
      · obtain ⟨h3, h4⟩ := of_decide_eq_true hie
        exact absurd h4 (hc i (h1 i hi) e hec h3)
      · exact ih _ he fun i hi => by
          rcases List.mem_cons.1 hi with rfl | hi
          · exact hec
          · exact h1 i hi
    simp only [fails, Bool.and_eq_true] at h
    by_cases ha : a ∈ c
    · obtain ⟨t, ht, h⟩ := go a h.1.1 ha; exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    by_cases hb : b ∈ c
    · obtain ⟨t, ht, h⟩ := go b h.1.2 hb; exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    by_cases hd : d ∈ c
    · obtain ⟨t, ht, h⟩ := go d h.2 hd; exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    exact ⟨_, List.mem_cons_self, ha, hb, hd⟩

set_option maxRecDepth 100000 in
theorem fails_tris : fails tris [] = true := by decide +kernel

theorem dot_self (v : Fin 31) : dot (z v) (z v) ≠ 0 := by revert v; decide +kernel

theorem dot_ne : ∀ v w : Fin 31, v ≠ w →
    dot (z v) (z v) * dot (z w) (z w) ≠ dot (z v) (z w) * dot (z v) (z w) := by decide +kernel

/-- `t` is a list of three different, pairwise orthogonal rays. -/
def good (t : Fin 31 × Fin 31 × Fin 31) : Bool :=
  decide (t.1 ≠ t.2.1) && decide (t.1 ≠ t.2.2) && decide (t.2.1 ≠ t.2.2) &&
  decide (dot (z t.1) (z t.2.1) = 0) && decide (dot (z t.1) (z t.2.2) = 0) &&
  decide (dot (z t.2.1) (z t.2.2) = 0)

theorem tris_good : tris.all good = true := by decide +kernel

/-- The rays of Conway and Kochen are a Kochen-Specker system. -/
theorem ck_isKS : IsKS ck := by
  refine ⟨?_, ?_, ?_⟩
  · intro v h
    exact dot_self v (ck_orth.1 (by rw [h]; simp))
  · intro v w hvw r h
    have e : ⟪ck v, ck v⟫_ℝ * ⟪ck w, ck w⟫_ℝ = ⟪ck v, ck w⟫_ℝ * ⟪ck v, ck w⟫_ℝ := by
      rw [h]; simp only [real_inner_smul_left, real_inner_smul_right]; ring
    unfold ck at e
    rw [inner_vec, inner_vec, inner_vec] at e
    exact dot_ne v w hvw (by exact_mod_cast e)
  · intro c hc
    obtain ⟨⟨a, b, d⟩, ht, h1, h2, h3⟩ := fails_sound (c := c)
      (fun v hv w hw hne h => hc v hv w hw hne (ck_orth.2 h)) tris [] fails_tris
      (fun i hi => absurd hi List.not_mem_nil)
    have hg := List.all_eq_true.1 tris_good _ ht
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hg
    exact ⟨a, b, d, k1, k2, k3, ck_orth.2 k4, ck_orth.2 k5, ck_orth.2 k6, h1, h2, h3⟩

/-- A base of the system, in whole numbers. -/
theorem base_iff {t : Finset (Fin 31)} (h : IsBase ck t) : ∃ a b d, t = {a, b, d} ∧ a ≠ b ∧ a ≠ d ∧
    b ≠ d ∧ dot (z a) (z b) = 0 ∧ dot (z a) (z d) = 0 ∧ dot (z b) (z d) = 0 := by
  obtain ⟨a, b, d, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 h
  exact ⟨a, b, d, rfl, h1.1, h2.1, h3.1, ck_orth.1 h1.2, ck_orth.1 h2.2, ck_orth.1 h3.2⟩

/-- An assignment that is wrong only at the right angle of (1,-1,-2) and (0,2,-1). -/
def ones : Finset (Fin 31) := {0, 1, 2, 6, 8, 12, 13, 14, 17, 18, 19, 23}

theorem ck_wrongOnlyAt : WrongOnlyAt ck (ones : Set (Fin 31)) 8 6 := by
  refine ⟨by decide, ck_orth.2 (by decide +kernel), by simp [ones], by simp [ones], ?_, ?_⟩
  · intro a ha b hb hab ho
    exact (by decide +kernel : ∀ a : Fin 31, a ∈ ones → ∀ b, b ∈ ones → a ≠ b → dot (z a) (z b) = 0 →
      (a = 8 ∧ b = 6) ∨ (a = 6 ∧ b = 8)) a (by simpa using ha) b (by simpa using hb) hab
      (ck_orth.1 ho)
  · intro t ht
    obtain ⟨a, b, d, rfl, h1, h2, h3, h4, h5, h6⟩ := base_iff ht
    rcases (by decide +kernel : ∀ a b : Fin 31, a ≠ b → dot (z a) (z b) = 0 → ∀ d, a ≠ d → b ≠ d →
      dot (z a) (z d) = 0 → dot (z b) (z d) = 0 → a ∈ ones ∨ b ∈ ones ∨ d ∈ ones)
      a b h1 h4 d h2 h3 h5 h6 with h | h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩
    · exact ⟨d, by simp, h⟩

/-- The direction (2,1,0) lies in the gap of the base (0,1,0), (1,0,-1), (1,0,1) and of no other:
the hypotheses of `lemmaH` can be met. -/
theorem ck_one_gap : InGap ck {3, 14, 16} (vec (2, 1, 0)) ∧
    ∀ t, IsBase ck t → InGap ck t (vec (2, 1, 0)) → t = {3, 14, 16} := by
  constructor
  · intro v hv
    rw [near_vec]
    exact (by decide +kernel : ∀ v : Fin 31, v ∈ ({3, 14, 16} : Finset (Fin 31)) →
      ¬dot (2, 1, 0) (2, 1, 0) * dot (z v) (z v) < 2 * dot (2, 1, 0) (z v) ^ 2) v hv
  · intro t ht hg
    obtain ⟨a, b, d, rfl, h1, h2, h3, h4, h5, h6⟩ := base_iff ht
    have ga := hg a (by simp)
    have gb := hg b (by simp)
    have gd := hg d (by simp)
    rw [near_vec] at ga gb gd
    exact (by decide +kernel : ∀ a : Fin 31,
      ¬dot (2, 1, 0) (2, 1, 0) * dot (z a) (z a) < 2 * dot (2, 1, 0) (z a) ^ 2 → ∀ b, a ≠ b →
      dot (z a) (z b) = 0 →
      ¬dot (2, 1, 0) (2, 1, 0) * dot (z b) (z b) < 2 * dot (2, 1, 0) (z b) ^ 2 → ∀ d, a ≠ d →
      b ≠ d → dot (z a) (z d) = 0 → dot (z b) (z d) = 0 →
      ¬dot (2, 1, 0) (2, 1, 0) * dot (z d) (z d) < 2 * dot (2, 1, 0) (z d) ^ 2 →
      ({a, b, d} : Finset (Fin 31)) = {3, 14, 16}) a ga b h1 h4 gb d h2 h3 h5 h6 gd

/-! ### `linked_gaps` needs a system without colouring -/

/-- Two orthogonal rays. -/
noncomputable def two (i : Fin 2) : E := if i = 0 then vec (1, 0, 0) else vec (0, 1, 0)

/-- Two orthogonal rays, both 1: wrong only there, but there is no base for a chain to end in. -/
theorem ks_needed : WrongOnlyAt two Set.univ 0 1 ∧ ∀ t, ¬IsBase two t := by
  have no : ∀ t, ¬IsBase two t := fun t ht => by
    have h1 : t.card = 3 := ht.card_eq
    have h2 := Finset.card_le_univ t
    simp [h1] at h2
  refine ⟨⟨by decide, ?_, trivial, trivial, ?_, fun t ht => absurd ht (no t)⟩, no⟩
  · simp [two, inner_vec, dot]
  · intro a _ b _ hab _
    exact (by decide : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) a b hab

end Exchange.Examples
