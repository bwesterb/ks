import SeventeenActive.Main

/-! # Controls: the second graph exists, and it is a proof in which no ray can be left out

So `OnlyOne16` speaks about something, and the second colouring is needed: sixteen active rays do
occur in a GHZ proof that does not contain the fifteen as a proof. -/

open scoped InnerProductSpace
open TriangleRules FifteenActive

namespace SeventeenActive

theorem exists_frame16 : ∃ e, GFrame e 1 := by
  have ht := theta_gt
  have h1 : (0 : ℝ) ≤ 3 := by norm_num
  have h2 : 0 ≤ 6 * theta := by linarith
  have h3 : 0 ≤ 4 * theta - 6 := by linarith
  refine ⟨![vec (Real.sqrt 3) 0 0, vec 0 (Real.sqrt (6 * theta)) 0, vec 0 0 (Real.sqrt (4 * theta - 6))],
    one_pos, ⟨by norm_num, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  simp only [Matrix.cons_val, inner_vec, Real.mul_self_sqrt h1, Real.mul_self_sqrt h2,
    Real.mul_self_sqrt h3] <;> ring

/-- The contexts of the graph on the rays 0 to 15. -/
def ctx16 : Set (Finset (Fin 16)) := {t | ∃ s ∈ triples16 ∪ pairs16, ∀ w : Fin 16, w ∈ t ↔ w.1 ∈ s}

theorem ctx_orth : ∀ s ∈ triples16 ∪ pairs16, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → bit rowsG i j = true := by
  decide +kernel
theorem ctx_lt : ∀ s ∈ triples16 ∪ pairs16, ∀ i ∈ s, i < 16 := by decide +kernel
theorem pair_third : ∀ s ∈ pairs16, ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ bit rowsG i j = true ∧
    ∃ k ∈ Finset.range 25, bit rowsG k i = true ∧ bit rowsG k j = true ∧ bit rowsG k 21 = true := by
  decide +kernel
theorem triple_card : ∀ s ∈ triples16, s.card = 3 := by decide +kernel
theorem triples_all : ∀ i ∈ Finset.range 16, ∀ j ∈ Finset.range 16, bit rowsG i j = true →
    ∀ k ∈ Finset.range 16, bit rowsG i k = true → bit rowsG j k = true →
    ({i, j, k} : Finset ℕ) ∈ triples16 := by decide +kernel
theorem active16 : ∀ i ∈ Finset.range 16, bit rowsG i 21 = false ∧
    ∃ u ∈ Finset.range 25, bit rowsG i u ≠ bit rowsG 21 u := by decide +kernel
theorem apart16 : ∀ i ∈ Finset.range 16, ∀ j ∈ Finset.range 16, i ≠ j →
    ∃ u ∈ Finset.range 25, bit rowsG i u ≠ bit rowsG j u := by decide +kernel

/-- Choices that meet all contexts not through the ray `w`. -/
def delG : ℕ → Finset ℕ
  | 0 => {2, 5, 7, 9, 11}
  | 2 | 3 => {0, 5, 7, 9, 11}
  | 1 => {2, 5, 6, 9, 11, 15}
  | 4 | 5 => {0, 3, 7, 9, 12}
  | 6 | 7 => {1, 2, 5, 8, 10, 14}
  | 8 => {1, 2, 5, 7, 9, 10}
  | 9 | 13 | 14 => {1, 2, 5, 7, 8, 10}
  | 15 => {1, 2, 5, 6, 9, 11}
  | _ => {0, 3, 5, 7, 9}

theorem delG_fact : ∀ w ∈ Finset.range 16, (∀ i ∈ delG w, i < 16) ∧
    (∀ i ∈ delG w, ∀ j ∈ delG w, i ≠ j → bit rowsG i j = false) ∧
    ∀ s ∈ triples16 ∪ pairs16, w ∉ s → ∃ i ∈ s, i ≠ w ∧ i ∈ delG w := by decide +kernel

/-- No choice meets the twelve contexts. -/
theorem no_choice16 (c : ℕ → Prop)
    (hc : ∀ i ∈ Finset.range 16, ∀ j ∈ Finset.range 16, bit rowsG i j = true → ¬(c i ∧ c j))
    (h : ∀ s ∈ triples16 ∪ pairs16, ∃ i ∈ s, c i) : False := by
  have t : ∀ i j k, ({i, j, k} : Finset ℕ) ∈ triples16 → c i ∨ c j ∨ c k := by
    intro i j k hs
    obtain ⟨m, hm, h1⟩ := h _ (Finset.mem_union_left _ hs)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> tauto
  have q : ∀ i j, ({i, j} : Finset ℕ) ∈ pairs16 → c i ∨ c j := by
    intro i j hs
    obtain ⟨m, hm, h1⟩ := h _ (Finset.mem_union_right _ hs)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> tauto
  have n : ∀ i j, i < 16 → j < 16 → bit rowsG i j = true → ¬(c i ∧ c j) := fun i j hi hj =>
    hc i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj)
  have t0 := t 0 2 4 (by decide)
  have t1 := t 0 6 10 (by decide)
  have t2 := t 3 8 11 (by decide)
  have t3 := t 10 11 12 (by decide)
  have t4 := t 5 12 13 (by decide)
  have t5 := t 9 13 14 (by decide)
  have t6 := t 7 14 15 (by decide)
  have q0 := q 0 1 (by decide)
  have q1 := q 2 3 (by decide)
  have q2 := q 4 5 (by decide)
  have q3 := q 6 7 (by decide)
  have q4 := q 8 9 (by decide)
  have n0 := n 0 1 (by norm_num) (by norm_num) (by decide +kernel)
  have n1 := n 0 2 (by norm_num) (by norm_num) (by decide +kernel)
  have n2 := n 0 4 (by norm_num) (by norm_num) (by decide +kernel)
  have n3 := n 0 6 (by norm_num) (by norm_num) (by decide +kernel)
  have n4 := n 0 10 (by norm_num) (by norm_num) (by decide +kernel)
  have n5 := n 1 15 (by norm_num) (by norm_num) (by decide +kernel)
  have n6 := n 2 3 (by norm_num) (by norm_num) (by decide +kernel)
  have n7 := n 2 4 (by norm_num) (by norm_num) (by decide +kernel)
  have n8 := n 3 8 (by norm_num) (by norm_num) (by decide +kernel)
  have n9 := n 3 11 (by norm_num) (by norm_num) (by decide +kernel)
  have n10 := n 4 5 (by norm_num) (by norm_num) (by decide +kernel)
  have n11 := n 5 12 (by norm_num) (by norm_num) (by decide +kernel)
  have n12 := n 5 13 (by norm_num) (by norm_num) (by decide +kernel)
  have n13 := n 6 7 (by norm_num) (by norm_num) (by decide +kernel)
  have n14 := n 6 10 (by norm_num) (by norm_num) (by decide +kernel)
  have n15 := n 7 14 (by norm_num) (by norm_num) (by decide +kernel)
  have n16 := n 7 15 (by norm_num) (by norm_num) (by decide +kernel)
  have n17 := n 8 9 (by norm_num) (by norm_num) (by decide +kernel)
  have n18 := n 8 11 (by norm_num) (by norm_num) (by decide +kernel)
  have n19 := n 9 13 (by norm_num) (by norm_num) (by decide +kernel)
  have n20 := n 9 14 (by norm_num) (by norm_num) (by decide +kernel)
  have n21 := n 10 11 (by norm_num) (by norm_num) (by decide +kernel)
  have n22 := n 10 12 (by norm_num) (by norm_num) (by decide +kernel)
  have n23 := n 11 12 (by norm_num) (by norm_num) (by decide +kernel)
  have n24 := n 12 13 (by norm_num) (by norm_num) (by decide +kernel)
  have n25 := n 13 14 (by norm_num) (by norm_num) (by decide +kernel)
  have n26 := n 14 15 (by norm_num) (by norm_num) (by decide +kernel)
  clear t q n h hc
  grind

/-- **The second graph is a GHZ proof on sixteen active rays in which no ray can be left out.**  It
meets every condition in `OnlyOne16`. -/
theorem second_graph : ∃ (y : Fin 16 → E) (p : E), IsGHZ y p ctx16 ∧ (∀ w, Active y p w) ∧
    bases y ⊆ ctx16 ∧ (∀ w, ¬IsGHZ (fun u : {u // u ≠ w} => y u.1) p (without ctx16 w)) ∧
    Placement16 (fun i => if h : i < 16 then y ⟨i, h⟩ else 0) p := by
  classical
  obtain ⟨e, hG⟩ := exists_frame16
  have lt : ∀ w : Fin 16, w.1 < 25 := fun w => by omega
  have mr : ∀ w : Fin 16, w.1 ∈ Finset.range 16 := fun w => Finset.mem_range.2 w.2
  have z : ∀ v w : Fin 16, ⟪gr e v, gr e w⟫_ℝ = 0 ↔ bit rowsG v w = true := fun v w =>
    gr_zero hG (lt v) (lt w)
  have sep : ∀ i < 25, ∀ j < 25, (∃ u ∈ Finset.range 25, bit rowsG i u ≠ bit rowsG j u) →
      ∀ r : ℝ, gr e j ≠ r • gr e i := by
    rintro i hi j hj ⟨u, hu, h⟩ r e'
    have hu := Finset.mem_range.1 hu
    have hr : r ≠ 0 := by rintro rfl; exact gr_ne hG hj (by rw [e', zero_smul])
    have d : Dir (gr e j) (gr e i) := ⟨r, hr, e'⟩
    apply h
    rw [Bool.eq_iff_iff, ← gr_zero hG hi hu, ← gr_zero hG hj hu, d.zero_iff]
  have np : ∀ v w : Fin 16, v ≠ w → ∀ r : ℝ, gr e w ≠ r • gr e v := fun v w hvw =>
    sep v (lt v) w (lt w) (apart16 v (mr v) w (mr w) fun h => hvw (Fin.ext h))
  have act : ∀ w : Fin 16, Active (fun w : Fin 16 => gr e w) (gr e 21) w := fun w => by
    obtain ⟨h1, u, hu, h2⟩ := active16 w (mr w)
    refine ⟨fun h => ?_, sep 21 (by norm_num) w (lt w) ⟨u, hu, h2.symm⟩⟩
    rw [gr_zero hG (lt w) (by norm_num), h1] at h; exact absurd h (by decide)
  have orth : ∀ t ∈ ctx16, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ⟪gr e a.1, gr e b.1⟫_ℝ = 0 := by
    rintro t ⟨s, hs, hm⟩ a ha b hb hab
    exact (z a b).2 (ctx_orth s hs a ((hm a).1 ha) b ((hm b).1 hb) fun h => hab (Fin.ext h))
  have pspan : ∀ s ∈ pairs16, gr e 21 ∈ Submodule.span ℝ (gr e '' (s : Set ℕ)) := by
    intro s hs
    obtain ⟨i, hi, j, hj, -, h1, k, hk, h2, h3, h4⟩ := pair_third s hs
    have li := ctx_lt s (Finset.mem_union_right _ hs) i hi
    have lj := ctx_lt s (Finset.mem_union_right _ hs) j hj
    have lk := Finset.mem_range.1 hk
    have g : ∀ {a b}, a < 25 → b < 25 → bit rowsG a b = true → ⟪gr e a, gr e b⟫_ℝ = 0 :=
      fun ha hb => (gr_zero hG ha hb).2
    obtain ⟨r, q, h⟩ := mem_span_pair (gr_ne hG (by omega : i < 25)) (gr_ne hG (by omega : j < 25))
      (gr_ne hG lk) (g (by omega) (by omega) h1) (g lk (by omega) h2) (g lk (by omega) h3)
      (g lk (by norm_num) h4)
    rw [h]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩))
  have im : ∀ (t : Finset (Fin 16)) (s : Finset ℕ), (∀ i ∈ s, i < 16) →
      (∀ w : Fin 16, w ∈ t ↔ w.1 ∈ s) →
      gr e '' (s : Set ℕ) = (fun w : Fin 16 => gr e w) '' (t : Set (Fin 16)) := by
    intro t s hs hm
    ext u; constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hs i hi⟩, (hm _).2 hi, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, (hm w).1 hw, rfl⟩
  have big : ∀ t ∈ bases (fun w : Fin 16 => gr e w), t ∈ ctx16 := by
    rintro t ⟨h3, ho⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
    refine ⟨{a.1, b.1, c.1}, Finset.mem_union_left _ (triples_all a (mr a) b (mr b)
      ((z a b).1 (ho a (by simp) b (by simp) hab)) c (mr c)
      ((z a c).1 (ho a (by simp) c (by simp) hac)) ((z b c).1 (ho b (by simp) c (by simp) hbc))), ?_⟩
    intro w; simp [Fin.ext_iff]
  refine ⟨fun w => gr e w, gr e 21, ⟨gr_ne hG (by norm_num), fun w => gr_ne hG (lt w), np, orth, ?_, ?_⟩,
    act, big, ?_, ?_⟩
  · rintro t ⟨s, hs, hm⟩
    rcases Finset.mem_union.1 hs with h | h
    · refine mem_span_base (x := fun w : Fin 16 => gr e w) (fun w => gr_ne hG (lt w)) ⟨?_,
        orth t ⟨s, hs, hm⟩⟩ _
      rw [← triple_card s h, ← Finset.card_map Fin.valEmbedding]
      congr 1; ext i
      simp only [Finset.mem_map, Fin.valEmbedding_apply]
      exact ⟨fun ⟨w, hw, h⟩ => h ▸ (hm w).1 hw, fun hi => ⟨⟨i, ctx_lt s hs i hi⟩, (hm _).2 hi, rfl⟩⟩
    · rw [← im t s (ctx_lt s hs) hm]; exact pspan s h
  · intro c hc
    by_contra hno
    push Not at hno
    refine no_choice16 (fun i => ∃ h : i < 16, (⟨i, h⟩ : Fin 16) ∈ c) ?_ ?_
    · rintro i hi j hj hij ⟨⟨h1, c1⟩, h2, c2⟩
      by_cases h : i = j
      · subst h
        exact gr_ne hG (by omega) (inner_self_eq_zero.1 ((z ⟨i, h1⟩ ⟨i, h1⟩).2 hij))
      · exact hc _ c1 _ c2 (fun e => h (congrArg Fin.val e)) ((z ⟨i, h1⟩ ⟨j, h2⟩).2 hij)
    · intro s hs
      obtain ⟨a, ha, hac⟩ := hno (Finset.univ.filter fun w : Fin 16 => w.1 ∈ s) ⟨s, hs, by simp⟩
      exact ⟨a, by simpa using ha, a.2, hac⟩
  · intro w hw
    obtain ⟨f1, f2, f3⟩ := delG_fact w (mr w)
    obtain ⟨t', ⟨t, ⟨s, hs, hm⟩, hwt, hm'⟩, hn⟩ := hw.no_choice {u | u.1.1 ∈ delG w} (by
      intro a ha b hb hab h
      have := f2 _ ha _ hb fun h => hab (Subtype.ext (Fin.ext h))
      rw [(z a.1 b.1).1 h] at this; exact absurd this (by decide))
    obtain ⟨i, hi, hiw, hid⟩ := f3 s hs fun h => hwt ((hm w).2 h)
    have hi16 := f1 i hid
    exact hn ⟨⟨i, hi16⟩, fun h => hiw (congrArg Fin.val h)⟩ ((hm' _).2 ((hm _).2 hi)) hid
  · have ev : ∀ i, i < 16 → (if h : i < 16 then (fun w : Fin 16 => gr e w) ⟨i, h⟩ else 0) = gr e i :=
      fun i hi => by rw [dite_eq_left hi]
    have cx : ∀ s ∈ triples16 ∪ pairs16, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪gr e i, gr e j⟫_ℝ = 0 :=
      fun s hs i hi j hj hij => (gr_zero hG (by have := ctx_lt s hs i hi; omega)
        (by have := ctx_lt s hs j hj; omega)).2 (ctx_orth s hs i hi j hj hij)
    refine ⟨gr_ne hG (by norm_num), fun i hi => ?_, fun i hi j hj hij => ?_, fun s hs i hi j hj hij => ?_,
      fun s hs i hi j hj hij => ?_, fun s hs => ?_⟩
    · have hi := Finset.mem_range.1 hi
      simp only [ev i hi]; exact gr_ne hG (by omega)
    · have hi := Finset.mem_range.1 hi
      have hj := Finset.mem_range.1 hj
      simp only [ev i hi, ev j hj]
      exact np ⟨i, hi⟩ ⟨j, hj⟩ fun h => hij (congrArg Fin.val h)
    · have hs := Finset.mem_union_left pairs16 hs
      simp only [ev i (ctx_lt s hs i hi), ev j (ctx_lt s hs j hj)]; exact cx s hs i hi j hj hij
    · have hs := Finset.mem_union_right triples16 hs
      simp only [ev i (ctx_lt s hs i hi), ev j (ctx_lt s hs j hj)]; exact cx s hs i hi j hj hij
    · rw [Set.image_congr (g := gr e) fun i hi =>
        ev i (ctx_lt s (Finset.mem_union_right _ hs) i hi)]
      exact pspan s hs

end SeventeenActive
