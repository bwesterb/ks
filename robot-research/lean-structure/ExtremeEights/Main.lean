import ExtremeEights.Four

/-!
# 056bp35 and 056bp39: main theorems

READ THIS.  `noEight`: no eight bases with 26 contacts in a KS set through 31 rays, from `LowEight`, `EightExtensions` and the results of 056bp29.  `nineThirty`: at most 30 contacts on nine bases, with the cited
results of 056bp30 and 056bp38 and the search `NineExtensions`.  `averages`: the bounds for longer lists; the averaging itself assumes nothing (`Averaging.lean`).
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset

namespace ExtremeEights

variable {V : Type} {x : V → E}

/-! ### 056bp35 -/

/-- **056bp35.** -/
theorem noEight (H1 : EighthFour) (H2 : EightSearch) (H3 : LowEight) (H : EightExtensions) : NoEight 31 := fun V _ x ks c31 e h => by
  classical
  have b := eightBases H1 H2 V x e h
  by_contra lt
  have h26 : (contacts x e).card = 26 := by have := b.1; have := b.2.1; omega
  obtain ⟨-, m, σ, τ, ex⟩ := b.2.2 h26
  have four := fourAfterEight H1 H2 H3 V x e h h26
  have c24 := old_card ex
  rw [old_perm] at c24
  refine ks_none ks (by_search (subset_univ (old e)) ?_ (n := 7) (by rw [card_univ, c24]; omega) fun O dis o1 o7 cov un => ?_)
  · obtain ⟨S, hS, -⟩ := four ∅ (by simp) (by simp); exact ⟨S, hS⟩
  · have := H V x _ m h.rays ex O
    rw [old_perm] at this
    refine this dis o1 o7 cov ?_
    -- with at most four further bases 056bp34 gives a colouring
    by_contra few
    obtain ⟨S, h1, h2⟩ := four (outer (orthGraph x) (old e) O) (by omega) fun B hB => (mem_filter.1 hB).2.1
    refine un ⟨S, h1.1, fun T hT cl => ?_⟩
    by_cases o : T ⊆ old e
    · exact h1.2 T o cl
    · exact h2 T (mem_filter.2 ⟨mem_powersetCard.2 ⟨hT, cl.card_eq⟩, cl, o⟩)

/-- **056bp35, line 13**: with 26 pairs of bases in contact, eight bases have one of the two patterns, or at most 24 different contacts. -/
theorem touching26 (H1 : EighthFour) (H2 : EightSearch) (x : V → E) (e : Fin 8 → Fin 3 → V) (h : Bases x e) (h26 : (touching x e).card = 26) :
    (contacts x e).card ≤ 24 ∨ ∃ (m : Fin 2) (σ : Equiv.Perm (Fin 8)) (τ : Fin 8 → Equiv.Perm (Fin 3)), Exactly x (fun i a => e (σ i) (τ i a)) (pattern m) := by
  have s := marks_touching (x := x) (e := e)
  have c : (univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2).card = 28 := by decide
  rw [c] at s
  exact H2 V x e h ((marks_eight H1 h).2 (by omega))

/-! ### 056bp39: nine bases -/

/-- One colouring for each of the 78 graphs, as a binary number. -/
def colour78 : List ℕ := [84023621, 9962071, 44130563, 35685671, 67240807, 33556727, 41951597, 8536301, 77595494, 69210573, 33555195, 38798453, 16802351, 100663783, 67116365, 17828183, 16794295, 70256839, 129121, 5767629, 2098551, 101187901, 67193258, 9446685, 9441715, 16781535, 70264133, 541143, 18956845, 1657001, 33886326, 37823832, 50348732, 36705076, 4847, 1181035, 33589661, 33571645, 33571517, 67766430, 16777471, 16894, 16786127, 43516025, 68158716, 16777981, 79698226, 9438165, 4264158, 8509602, 33556731, 16789749, 223626, 83906774, 8979132, 17039613, 4195291, 100665020, 50469961, 20972221, 20971965, 10551725, 2490779, 25166203, 8652187, 33818297, 8458617, 85983724, 541165, 37749055, 67191282, 75507110, 33587567, 75526356, 41956430, 6316465, 1783, 1049847]

/-- The bits of `s` have no edge and meet each triangle. -/
def goodColour (m : Fin 78) (s : ℕ) : Bool :=
  (List.finRange 27).all fun i => (List.finRange 27).all fun j => !joined m i j || (!(s.testBit i && s.testBit j) && (s.testBit i || s.testBit j || (List.finRange 27).all fun k => !(joined m i k && joined m j k) || s.testBit k))

set_option maxRecDepth 100000 in
theorem good_all : ∀ m : Fin 78, goodColour m (colour78.getD m 0) = true := by decide +kernel

/-- Each of the 78 graphs has a colouring. -/
theorem graph_colour (hx : RealRays x) {m : Fin 78} {q : Fin 27 → V} (h : IsGraph x m q) [DecidableEq V] : ∃ S, Colours (orthGraph x) (univ.image q) S := by
  let s := colour78.getD m 0
  have ok : ∀ i j, joined m i j = true → ¬(s.testBit i = true ∧ s.testBit j = true) ∧ (s.testBit i = true ∨ s.testBit j = true ∨ ∀ k, joined m i k = true → joined m j k = true → s.testBit k = true) := fun i j ij => by
    have g := good_all m
    unfold goodColour at g
    have g := List.all_eq_true.1 (List.all_eq_true.1 g i (List.mem_finRange i)) j (List.mem_finRange j)
    rw [ij, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, List.all_eq_true] at g
    refine ⟨fun k => ?_, (or_assoc.1 g.2).imp id (Or.imp id fun g k h1 h2 => ?_)⟩
    · have := g.1; rw [show colour78.getD m 0 = s from rfl, k.1, k.2] at this; exact absurd this (by decide)
    · have := g k (List.mem_finRange k); rw [h1, h2] at this; exact this
  have edge : ∀ i j, (orthGraph x).Adj (q i) (q j) → joined m i j = true := fun i j a => (h.angle i j).1 a.2
  refine ⟨{v | ∃ i, q i = v ∧ s.testBit i = true}, ?_, fun T hT cl => ?_⟩
  · rintro _ ⟨i, rfl, hi⟩ _ ⟨j, rfl, hj⟩ a
    exact (ok i j (edge i j a)).1 ⟨hi, hj⟩
  · obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := SimpleGraph.is3Clique_iff.1 cl
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hT (show u ∈ _ by simp)); obtain ⟨j, -, rfl⟩ := mem_image.1 (hT (show v ∈ _ by simp)); obtain ⟨k, -, rfl⟩ := mem_image.1 (hT (show w ∈ _ by simp))
    rcases (ok i j (edge _ _ uv)).2 with g | g | g
    · exact ⟨q i, by simp, i, rfl, g⟩
    · exact ⟨q j, by simp, j, rfl, g⟩
    · exact ⟨q k, by simp, k, rfl, g k (edge _ _ uw) (edge _ _ vw)⟩

/-- **056bp39.** -/
theorem nineThirty (H8 : NoEight 31) (S9 : SharpNine) (G : NineGraphs) (H : NineExtensions) : NineThirty 31 := fun V _ x ks c31 e h => by
  classical
  by_contra lt
  have h31 : (contacts x e).card = 31 := by have := S9 V x e h; omega
  obtain ⟨m, q, g, -⟩ := G V x e h h31 fun k => H8 V x ks c31 _ (h.sub (Fin.succAbove_right_injective (p := k)))
  have c27 : (univ.image q).card = 27 := by rw [card_image_of_injective _ g.inj, card_univ, Fintype.card_fin]
  exact ks_none ks (by_search (subset_univ (univ.image q)) (graph_colour h.rays g) (n := 4) (by rw [card_univ, c27]; omega) fun O dis o1 o4 cov _ => by
    have := H V x m q h.rays g O (by convert dis) o1 o4 (by convert cov)
    convert this)

/-! ### Lists of bases as sublists -/

/-- The contacts of the bases `f i` are the edges of the sublist. -/
theorem contacts_links [Fintype V] {T k : ℕ} {e : Fin T → Fin 3 → V} (h : Bases x e) {f : Fin k → Fin T} {s : Finset (Fin T)} (hs : ∀ j, j ∈ s ↔ ∃ i, f i = j) :
    contacts x (fun i => e (f i)) = links (orthGraph x) (StrongLinks.setOf e) s := by
  ext p
  refine mem_contacts.trans (Iff.trans ⟨?_, ?_⟩ mem_links_iff.symm)
  · rintro ⟨⟨i, j⟩, -, ns, a, b, rfl, z⟩
    exact ⟨_, _, rfl, adj_of h.rays z, f i, (hs _).2 ⟨i, rfl⟩, f j, (hs _).2 ⟨j, rfl⟩, StrongLinks.disjoint_iff.2 ns, mem_setOf.2 ⟨a, rfl⟩, mem_setOf.2 ⟨b, rfl⟩⟩
  · rintro ⟨v, w, rfl, a, i, hi, j, hj, d, vi, wj⟩
    obtain ⟨i, rfl⟩ := (hs _).1 hi; obtain ⟨j, rfl⟩ := (hs _).1 hj
    obtain ⟨a', rfl⟩ := mem_setOf.1 vi; obtain ⟨b', rfl⟩ := mem_setOf.1 wj
    have ij : i ≠ j := by
      rintro rfl; exact disjoint_left.1 d vi vi
    exact mem_contacts.1 (witness_of (e := fun i => e (f i)) ij (StrongLinks.disjoint_iff.1 d) a.2)

open Classical in
/-- **The averaging for bases**: a bound `c` for all sublists of `m` bases, `3 ≤ m ≤ T`, gives formula (1) and the simple bound. -/
theorem averages_of [Fintype V] {T m c : ℕ} {e : Fin T → Fin 3 → V} (h : Bases x e) (hm : 3 ≤ m) (hT : m ≤ T) (bound : ∀ f : Fin m → Fin T, Function.Injective f → (contacts x fun i => e (f i)).card ≤ c) :
    ∑ p ∈ (orthGraph x).edgeFinset, Sym2.lift ⟨weight (StrongLinks.setOf e) m, weight_comm (StrongLinks.setOf e) m⟩ p ≤ c * T.choose m ∧
    ((contacts x e).card : ℚ) + (doubled (orthGraph x) (StrongLinks.setOf e)).card * (((T : ℚ) - m) / (T - 2)) ≤ c * (T * (T - 1)) / (m * (m - 1)) := by
  have sq := SevenAndThree.noSquare h.rays.1 h.rays.2
  have sub : ∀ s : Finset (Fin T), s.card = m → (links (orthGraph x) (StrongLinks.setOf e) s).card ≤ c := fun s hs => by
    rw [← contacts_links h (f := s.orderEmbOfFin hs) (s := s) fun j => ?_]
    · exact bound _ (s.orderEmbOfFin hs).injective
    · rw [← mem_coe, ← range_orderEmbOfFin s hs]; rfl
  have a := averaging sq h.clique h.different sub
  have b := simple_bound sq h.clique hm (by rw [Fintype.card_fin]; exact hT) sub
  rw [Fintype.card_fin] at a b
  rw [← contacts_links h (f := id) (s := univ) fun j => by simp] at b
  exact ⟨a, b⟩

/-- **056bp39, section 1.** -/
theorem averages {n : ℕ} (H : NineThirty n) : Averages n := fun V _ x ks cn T e h hT => by
  obtain ⟨a, b⟩ := averages_of h (m := 9) (c := 30) (by norm_num) hT fun f hf => H V x ks cn _ (h.sub hf)
  have c2 : ((T.choose 2 : ℕ) : ℚ) = T * (T - 1) / 2 := Nat.cast_choose_two ℚ T
  have b' : ((contacts x e).card : ℚ) + (doubled (orthGraph x) (StrongLinks.setOf e)).card * (((T : ℚ) - 9) / (T - 2)) ≤ 5 / 6 * T.choose 2 := by
    rw [c2]; refine (le_of_eq ?_).trans (b.trans (le_of_eq ?_)) <;> push_cast <;> ring
  have pos : (0 : ℚ) ≤ (doubled (orthGraph x) (StrongLinks.setOf e)).card * (((T : ℚ) - 9) / (T - 2)) := by
    have : (9 : ℚ) ≤ T := by exact_mod_cast hT
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (by linarith))
  have le : ((contacts x e).card : ℚ) ≤ 5 / 6 * (T * (T - 1) / 2) := by rw [← c2]; linarith
  have num : ∀ {N : ℕ}, (5 / 6 * ((T : ℚ) * (T - 1) / 2)) < N + 1 → (contacts x e).card ≤ N := fun h => Nat.lt_succ_iff.1 (by exact_mod_cast le.trans_lt h)
  refine ⟨by exact_mod_cast a, b', ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact num (by norm_num)

/-- **056bp39, lines 49 to 51**: a right angle is counted in `E` if both ends are in listed bases, and both in at least two if the two rays are in a common listed base. -/
theorem counted [Fintype V] {T : ℕ} {e : Fin T → Fin 3 → V} (h : Bases x e) {v w : V} (z : ⟪x v, x w⟫_ℝ = 0) :
    s(v, w) ∈ contacts x e ↔ common (StrongLinks.setOf e) v w < times (StrongLinks.setOf e) v ∧ common (StrongLinks.setOf e) v w < times (StrongLinks.setOf e) w := by
  have := contacts_links h (f := id) (s := univ) fun j => by simp
  change contacts x e = _ at this
  rw [this]; exact mem_links_univ (SevenAndThree.noSquare h.rays.1 h.rays.2) h.clique h.different (adj_of h.rays z)

/-- **All together.** -/
theorem all_bounds (H1 : EighthFour) (H2 : EightSearch) (H3 : LowEight) (H4 : EightExtensions) (S9 : SharpNine) (G : NineGraphs) (H : NineExtensions) : NoEight 31 ∧ NineThirty 31 ∧ Averages 31 :=
  have a := noEight H1 H2 H3 H4
  have b := nineThirty a S9 G H
  ⟨a, b, averages b⟩

end ExtremeEights
