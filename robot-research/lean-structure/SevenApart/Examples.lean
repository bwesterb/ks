import SevenApart.Main

/-!
# Controls

* `margin_one_sharp`, `margin_two_sharp`: the rows 1 and 2 are best possible.
* `five_fail`: the hand lemma fails for five triangles (in an abstract graph without a 4-cycle);
  `square_needed`: it fails for two triangles if 4-cycles are allowed.
* `uncolourable_of_isKS`: every finite Kochen-Specker system gives an `Uncolourable` list, the list of all its bases.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)

namespace SevenApart

/-- Vectors with whole coordinates. -/
noncomputable def vec (a b c : ℤ) : E := !₂[(a : ℝ), (b : ℝ), (c : ℝ)]

theorem vec_inner (a b c a' b' c' : ℤ) : ⟪vec a b c, vec a' b' c'⟫_ℝ = ((a * a' + b * b' + c * c' : ℤ) : ℝ) := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem vec_cosSq (a b c a' b' c' : ℤ) : cosSq (vec a b c) (vec a' b' c') =
    ((a * a' + b * b' + c * c' : ℤ) : ℝ) ^ 2 / (((a * a + b * b + c * c : ℤ) : ℝ) * ((a' * a' + b' * b' + c' * c' : ℤ) : ℝ)) := by
  unfold cosSq; rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, vec_inner, vec_inner, vec_inner]

/-- Rays from a table of whole vectors: it is enough that no two have a zero cross product. -/
theorem vec_rays {V : Type} {f g h : V → ℤ} (h0 : ∀ i, f i * f i + g i * g i + h i * h i ≠ 0)
    (hc : ∀ i j, i ≠ j → ¬(f i * g j = f j * g i ∧ f i * h j = f j * h i ∧ g i * h j = g j * h i)) : IsRays fun i => vec (f i) (g i) (h i) := by
  refine ⟨fun i hi => h0 i ?_, fun i j hij r hr => hc i j hij ?_⟩
  · have := vec_inner (f i) (g i) (h i) (f i) (g i) (h i)
    rw [hi, inner_zero_left] at this
    exact_mod_cast this.symm
  · have e : ∀ k, (vec (f j) (g j) (h j)) k = r * (vec (f i) (g i) (h i)) k := fun k => by
      rw [hr]; simp
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    simp [vec] at e0 e1 e2
    refine ⟨?_, ?_, ?_⟩ <;> · have : ∀ m n : ℤ, (m : ℝ) = n → m = n := fun m n h => by exact_mod_cast h
                              apply this; push_cast; simp only [e0, e1, e2]; ring

/-- **Row 1 is best possible**: with the pole (1,1,1) all rays of the standard base have height exactly 1/3. -/
theorem margin_one_sharp : ¬Margin 1 (1 / 3) := by
  intro h
  let f : Fin 3 → ℤ := ![1, 0, 0]
  let g : Fin 3 → ℤ := ![0, 1, 0]
  let k : Fin 3 → ℤ := ![0, 0, 1]
  obtain ⟨c, -, h2, h3⟩ := h (Fin 3) (fun i => vec (f i) (g i) (k i)) (vec 1 1 1) {{0, 1, 2}} (vec_rays (by decide) (by decide))
    (fun h => by have := vec_inner 1 1 1 1 1 1; rw [h, inner_zero_left] at this; norm_num at this) (fun t ht => by
      rw [Finset.mem_singleton] at ht; subst ht
      refine SimpleGraph.is3Clique_iff.2 ⟨0, 1, 2, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, rfl⟩ <;>
        · dsimp only; rw [vec_inner]; norm_num [f, g, k]) (by simp)
  obtain ⟨a, -, ha⟩ := h2 _ (Finset.mem_singleton_self _)
  have := h3 a ha
  rw [vec_cosSq] at this
  fin_cases a <;> norm_num [f, g, k] at this

/-- **Row 2 is best possible**: pole (1,1,0), bases (1,0,0), (0,1,±1) and (0,1,0), (1,0,±1): only the first rays are higher than 1/4,
and they are at a right angle. -/
theorem margin_two_sharp : ¬Margin 2 (1 / 4) := by
  intro h
  let f : Fin 6 → ℤ := ![1, 0, 0, 0, 1, 1]
  let g : Fin 6 → ℤ := ![0, 1, 1, 1, 0, 0]
  let k : Fin 6 → ℤ := ![0, 1, -1, 0, 1, -1]
  obtain ⟨c, h1, h2, h3⟩ := h (Fin 6) (fun i => vec (f i) (g i) (k i)) (vec 1 1 0) {{0, 1, 2}, {3, 4, 5}} (vec_rays (by decide) (by decide))
    (fun h => by have := vec_inner 1 1 0 1 1 0; rw [h, inner_zero_left] at this; norm_num at this) (fun t ht => by
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · refine SimpleGraph.is3Clique_iff.2 ⟨0, 1, 2, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, rfl⟩ <;>
          · dsimp only; rw [vec_inner]; norm_num [f, g, k]
      · refine SimpleGraph.is3Clique_iff.2 ⟨3, 4, 5, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, rfl⟩ <;>
          · dsimp only; rw [vec_inner]; norm_num [f, g, k]) Finset.card_le_two
  have only : ∀ a ∈ c, a = 0 ∨ a = 3 := by
    intro a ha
    have := h3 a ha
    rw [vec_cosSq] at this
    fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; norm_num [f, g, k] at this)
  obtain ⟨a, ha, hac⟩ := h2 {0, 1, 2} (by simp)
  obtain ⟨b, hb, hbc⟩ := h2 {3, 4, 5} (by simp)
  have a0 : a = 0 := (only a hac).resolve_right (by rintro rfl; revert ha; decide)
  have b0 : b = 3 := (only b hbc).resolve_left (by rintro rfl; revert hb; decide)
  subst a0; subst b0
  refine h1 0 hac 3 hbc (by decide) ?_
  dsimp only; rw [vec_inner]; norm_num [f, g, k]

/-- Right angles of the graph with five triangles `2i, 2i+1, 10+i`. -/
def adj5 (a b : ℕ) : Bool :=
  let l : List (ℕ × ℕ) := [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (0, 10), (1, 10), (2, 11), (3, 11), (4, 12), (5, 12), (6, 13), (7, 13),
    (8, 14), (9, 14), (0, 5), (0, 8), (1, 3), (2, 7), (2, 8), (3, 4), (4, 6), (4, 9), (6, 9)]
  l.any fun p => (Nat.beq p.1 a && Nat.beq p.2 b) || (Nat.beq p.1 b && Nat.beq p.2 a)

/-- `adj5` is symmetric, without loops, and two points have at most one common neighbour. -/
theorem adj5_ok : ((List.range 15).all fun a => !adj5 a a && (List.range 15).all fun b => (!adj5 a b || adj5 b a) &&
    (Nat.beq a b || Nat.ble ((List.range 15).countP fun c => adj5 a c && adj5 b c) 1)) = true := by decide +kernel

theorem adj5_spec {a : ℕ} (ha : a < 15) : adj5 a a = false ∧ ∀ b < 15, (adj5 a b = true → adj5 b a = true) ∧
    (a ≠ b → (List.range 15).countP (fun c => adj5 a c && adj5 b c) ≤ 1) := by
  have h := adj5_ok
  rw [List.all_eq_true] at h
  have h := h a (List.mem_range.2 ha)
  rw [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨by simpa using h.1, fun b hb => ?_⟩
  have h2 := h.2 b (List.mem_range.2 hb)
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h2
  refine ⟨fun h' => h2.1.resolve_left (by rw [h']; decide), fun h' => h2.2.resolve_left h'⟩

def G5 : SimpleGraph (Fin 15) where
  Adj a b := adj5 a b = true
  symm := ⟨fun a b h => ((adj5_spec a.2).2 b b.2).1 h⟩
  loopless := ⟨fun a h => by rw [(adj5_spec a.2).1] at h; exact Bool.noConfusion h⟩

set_option maxRecDepth 100000

instance : DecidableRel G5.Adj := fun a b => inferInstanceAs (Decidable (adj5 a b = true))

/-- **Four cannot be replaced by five**: `G5` has no 4-cycle, five triangles, in each two available points (those below 10), and no
independent set of available points meets all five. -/
theorem five_fail : NoSquare G5 ∧ ∃ F : Finset (Finset (Fin 15)), F.card = 5 ∧ (∀ t ∈ F, G5.IsNClique 3 t) ∧
    (∀ t ∈ F, ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ a < 10 ∧ b < 10) ∧
    ¬∃ c : Set (Fin 15), c ⊆ {a | a < 10} ∧ (∀ a ∈ c, ∀ b ∈ c, ¬G5.Adj a b) ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := by
  refine ⟨?_, {{0, 1, 10}, {2, 3, 11}, {4, 5, 12}, {6, 7, 13}, {8, 9, 14}}, by decide, ?_, ?_, ?_⟩
  · intro a b c d hac hbd h1 h2 h3 h4
    have h := ((adj5_spec a.2).2 c c.2).2 (fun h => hac (Fin.ext h))
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), Finset.card_le_one] at h
    refine hbd (Fin.ext (h b ?_ d ?_)) <;> simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true]
    · exact ⟨b.2, h1, G5.symm.symm _ _ h2⟩
    · exact ⟨d.2, G5.symm.symm _ _ h4, h3⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, by change adj5 _ _ = true; decide, by change adj5 _ _ = true; decide,
        by change adj5 _ _ = true; decide, rfl⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simp, 1, by simp, by decide, by decide, by decide⟩
    · exact ⟨2, by simp, 3, by simp, by decide, by decide, by decide⟩
    · exact ⟨4, by simp, 5, by simp, by decide, by decide, by decide⟩
    · exact ⟨6, by simp, 7, by simp, by decide, by decide, by decide⟩
    · exact ⟨8, by simp, 9, by simp, by decide, by decide, by decide⟩
  · rintro ⟨c, c1, c2, c3⟩
    have pick : ∀ p q r : Fin 15, ¬r < 10 → ({p, q, r} : Finset (Fin 15)) ∈
        ({{0, 1, 10}, {2, 3, 11}, {4, 5, 12}, {6, 7, 13}, {8, 9, 14}} : Finset (Finset (Fin 15))) → p ∈ c ∨ q ∈ c := by
      intro p q r hr hm
      obtain ⟨a, ha, hac⟩ := c3 _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact Or.inl hac
      · exact Or.inr hac
      · exact absurd (c1 hac) hr
    have no : ∀ a b : Fin 15, adj5 a b = true → a ∈ c → b ∈ c → False := fun a b h ha hb => c2 a ha b hb h
    have n1 := no 0 5 (by decide)
    have n2 := no 0 8 (by decide)
    have n3 := no 1 3 (by decide)
    have n4 := no 2 7 (by decide)
    have n5 := no 2 8 (by decide)
    have n8 := no 4 9 (by decide)
    have n9 := no 6 9 (by decide)
    have p1 := pick 0 1 10 (by decide) (by simp)
    have p2 := pick 2 3 11 (by decide) (by simp)
    have p3 := pick 4 5 12 (by decide) (by simp)
    have p4 := pick 6 7 13 (by decide) (by simp)
    have p5 := pick 8 9 14 (by decide) (by simp)
    rcases p1 with h | h
    · exact n8 (p3.resolve_right (n1 h)) (p5.resolve_left (n2 h))
    · have h2 := p2.resolve_right (n3 h)
      exact n9 (p4.resolve_right (n4 h2)) (p5.resolve_left (n5 h2))

/-- **4-cycles must be excluded**: in the complete graph on six points no independent set meets two disjoint triangles. -/
theorem square_needed : ∃ F : Finset (Finset (Fin 6)), F.card = 2 ∧ (∀ t ∈ F, (⊤ : SimpleGraph (Fin 6)).IsNClique 3 t) ∧
    ¬∃ c : Set (Fin 6), (∀ a ∈ c, ∀ b ∈ c, ¬(⊤ : SimpleGraph (Fin 6)).Adj a b) ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := by
  refine ⟨{{0, 1, 2}, {3, 4, 5}}, by decide, by decide, ?_⟩
  rintro ⟨c, c2, c3⟩
  obtain ⟨a, ha, hac⟩ := c3 {0, 1, 2} (by decide)
  obtain ⟨b, hb, hbc⟩ := c3 {3, 4, 5} (by decide)
  refine c2 a hac b hbc fun h => ?_
  subst h; clear hac hbc c2 c3; revert a; decide

open Classical in
/-- **The hypothesis `Uncolourable` is met** by the list of all bases of any finite Kochen-Specker system. -/
theorem uncolourable_of_isKS {V : Type} [Fintype V] {x : V → E} (h : IsKS x) :
    IsRays x ∧ (∀ t ∈ bases x, IsBase x t) ∧ Uncolourable x (bases x) := by
  refine ⟨⟨h.ne_zero, h.not_parallel⟩, fun t ht => by simpa [bases] using ht, fun c hc => ?_⟩
  obtain ⟨u, v, w, h1, h2, h3, o1, o2, o3, cu, cv, cw⟩ := h.uncolourable c hc
  refine ⟨{u, v, w}, ?_, ?_⟩
  · simp only [bases, Finset.mem_filter, Finset.mem_univ, true_and]
    exact SimpleGraph.is3Clique_iff.2 ⟨u, v, w, ⟨h1, o1⟩, ⟨h2, o2⟩, ⟨h3, o3⟩, rfl⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl | rfl) <;> assumption

end SevenApart
