import SevenPairs.Runs

/-!
# Fourteen vertices, no triangle, no ring of four, no six independent vertices: exactly three graphs

No condition on the degrees is needed: at least three neighbours each follows from the numbers 3, 6, 8, 11 (`Large`).
-/

open SevenApart

namespace SevenPairs

theorem run3 : closes 3 2 2 99 [] [] (0, 0, 0) cert3 = true := by decide +kernel
theorem run6 : closes 6 3 3 99 [] [] (0, 0, 0) cert6 = true := by decide +kernel
theorem run8 : closes 8 4 2 99 [] [] (0, 0, 0) cert8 = true := by decide +kernel
theorem run11 : closes 11 5 3 99 [] [] (0, 0, 0) cert11 = true := by decide +kernel

/-- Among any `n` vertices of a graph without triangle and ring of four there are `s` independent ones. -/
def Large (n s : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W), NoSquare G → (∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a) →
    n ≤ Fintype.card W → ∃ t : Finset W, t.card = s ∧ ∀ v ∈ t, ∀ w ∈ t, ¬G.Adj v w

/-- Inside a set of vertices. -/
theorem Large.within {n s : ℕ} (h : Large n s) {W : Type} {G : SimpleGraph W} (sq : NoSquare G)
    (tr : ∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a) (A : Finset W) (hA : n ≤ A.card) :
    ∃ t ⊆ A, t.card = s ∧ ∀ v ∈ t, ∀ w ∈ t, ¬G.Adj v w := by
  classical
  obtain ⟨t, h1, h2⟩ := h A (G.comap Subtype.val)
    (fun a b c d hac hbd => sq a b c d (fun e => hac (Subtype.ext e)) fun e => hbd (Subtype.ext e))
    (fun a b c => tr a b c) (by simpa using hA)
  refine ⟨t.map (Function.Embedding.subtype _), fun v hv => ?_, by rw [Finset.card_map, h1], ?_⟩
  · obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hv; exact w.2
  · intro v hv w hw
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨w, hw', rfl⟩ := Finset.mem_map.1 hw
    exact h2 v hv' w hw'

variable {W : Type} [Fintype W] {G : SimpleGraph W}

/-- **Small degrees cannot occur**: if `v` had fewer than `n - k` neighbours, `s` independent vertices among the others and `v` itself
would be `s + 1` independent vertices. -/
theorem low_degree {k s n : ℕ} (h : Large k s) (sq : NoSquare G) (tr : ∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a)
    (hn : Fintype.card W = n) (ind : ∀ t : Finset W, t.card = s + 1 → ∃ v ∈ t, ∃ w ∈ t, G.Adj v w) (v : W) :
    ∃ t : Finset W, t.card = n - k ∧ ∀ w ∈ t, G.Adj v w := by
  classical
  have key : n - k ≤ (Finset.univ.filter fun w => G.Adj v w).card := by
    by_contra hlt
    push Not at hlt
    have hv : v ∉ Finset.univ.filter fun w => G.Adj v w := by simp
    obtain ⟨t, h1, h2, h3⟩ := h.within sq tr (insert v (Finset.univ.filter fun w => G.Adj v w))ᶜ (by
      rw [Finset.card_compl, Finset.card_insert_of_notMem hv, hn]; omega)
    have out : ∀ w ∈ t, w ≠ v ∧ ¬G.Adj v w := fun w hw => by
      have := Finset.mem_compl.1 (h1 hw)
      simpa [not_or] using this
    obtain ⟨a, ha, b, hb, hab⟩ := ind (insert v t) (by rw [Finset.card_insert_of_notMem fun h => (out v h).1 rfl, h2])
    rcases Finset.mem_insert.1 ha with e | ha' <;> rcases Finset.mem_insert.1 hb with e' | hb'
    exacts [G.loopless.irrefl _ (e' ▸ e ▸ hab), (out b hb').2 (e ▸ hab), (out a ha').2 (e' ▸ hab).symm, h3 a ha' b hb' hab]
  obtain ⟨t, h1, h2⟩ := Finset.exists_subset_card_eq key
  exact ⟨t, h2, fun w hw => (Finset.mem_filter.1 (h1 hw)).2⟩

theorem Large.step {k s n : ℕ} (h : Large k s) (hn0 : 0 < n) (hn : n ≤ 99) {c : Stream}
    (hr : closes n (s + 1) (n - k) 99 [] [] (0, 0, 0) c = true) : Large n (s + 1) := by
  intro W _ G sq tr hW
  by_contra hcon
  push Not at hcon
  classical
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset W)) (by simpa using hW)
  let H : SimpleGraph A := G.comap Subtype.val
  have sq' : NoSquare H := fun a b c d hac hbd => sq a b c d (fun e => hac (Subtype.ext e)) fun e => hbd (Subtype.ext e)
  have tr' : ∀ a b c, H.Adj a b → H.Adj b c → ¬H.Adj c a := fun a b c => tr a b c
  have hc : Fintype.card A = n := by simpa using hA
  have ind : ∀ t : Finset A, t.card = s + 1 → ∃ v ∈ t, ∃ w ∈ t, H.Adj v w := fun t ht => by
    obtain ⟨v, hv, w, hw, a⟩ := hcon (t.map (Function.Embedding.subtype _)) (by rw [Finset.card_map, ht])
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨w, hw', rfl⟩ := Finset.mem_map.1 hw
    exact ⟨v, hv', w, hw', a⟩
  have : Nonempty A := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨f, hf⟩ := Pos.start (G := H)
  obtain ⟨t, ht, -⟩ := closes_sound (L := []) ⟨hc, sq', tr', ind, low_degree h sq' tr' hc ind,
    fun v t _ => (Finset.card_le_univ t).trans (by omega)⟩ (by simp) hr hf
  simp at ht

theorem large1 : Large 1 1 := fun W _ G _ _ h => by
  obtain ⟨v⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card W by omega)
  exact ⟨{v}, rfl, by simp⟩
theorem large3 : Large 3 2 := large1.step (by norm_num) (by norm_num) run3
theorem large6 : Large 6 3 := large3.step (by norm_num) (by norm_num) run6
theorem large8 : Large 8 4 := large6.step (by norm_num) (by norm_num) run8
/-- **Eleven vertices have five independent ones** (the ten of the Petersen graph do not). -/
theorem large11 : Large 11 5 := large8.step (by norm_num) (by norm_num) run11

/-- **Three graphs.**  14 vertices, no triangle, no ring of four, among any six vertices two are joined. -/
theorem three_graphs (hn : Fintype.card W = 14) (sq : NoSquare G) (tr : ∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a)
    (ind : ∀ t : Finset W, t.card = 6 → ∃ v ∈ t, ∃ w ∈ t, G.Adj v w) : ∃ t ∈ graphs, Fits G 14 t := by
  classical
  have low := low_degree large11 sq tr hn ind
  have : Nonempty W := Fintype.card_pos_iff.1 (by omega)
  by_cases h : ∀ v, ∀ t : Finset W, (∀ w ∈ t, G.Adj v w) → t.card ≤ 3
  · obtain ⟨f, hf⟩ := Pos.start (G := G)
    exact closes_all ⟨hn, sq, tr, ind, low, h⟩ cubic_parts cubic_run hf
  push Not at h
  obtain ⟨v, t, ht, h4⟩ := h
  obtain ⟨u, hu, u4⟩ := Finset.exists_subset_card_eq (show 4 ≤ t.card by omega)
  let e := (Finset.equivFinOfCardEq u4).symm
  let g : ℕ → W := fun i => e (Fin.ofNat 4 i)
  have ga : ∀ i, G.Adj v (g i) := fun i => ht _ (hu (e _).2)
  have gi : ∀ i < 4, ∀ j < 4, g i = g j → i = j := fun i hi j hj h' => by
    have := congrArg Fin.val (e.injective (Subtype.ext h'))
    simpa [Fin.ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
  let f : ℕ → W := fun i => if i = 0 then v else g (i - 1)
  have f0 : f 0 = v := rfl
  have fs : ∀ i, 0 < i → f i = g (i - 1) := fun i hi => ite_eq_right (by omega)
  have p0 : Pos G 5 0 0 f := ⟨by norm_num, fun i hi j hj h' => by
      rcases Nat.eq_zero_or_pos i with rfl | h1 <;> rcases Nat.eq_zero_or_pos j with rfl | h2
      · rfl
      · rw [f0, fs j h2] at h'; exact absurd h' (ga _).ne
      · rw [f0, fs i h1] at h'; exact absurd h'.symm (ga _).ne
      · rw [fs i h1, fs j h2] at h'; have := gi _ (by omega) _ (by omega) h'; omega,
    fun i j _ h => by simp at h, fun i j _ h => by simp at h⟩
  have a : ∀ i, 0 < i → G.Adj (f 0) (f i) := fun i hi => by rw [fs i hi]; exact ga _
  have p := (((p0.mark_yes (by norm_num) (by norm_num) (a 1 (by norm_num))).mark_yes (by norm_num) (by norm_num) (a 2 (by norm_num))).mark_yes
    (by norm_num) (by norm_num) (a 3 (by norm_num))).mark_yes (by norm_num) (by norm_num) (a 4 (by norm_num))
  exact closes_all ⟨hn, sq, tr, ind, low, fun v t _ => (Finset.card_le_univ t).trans (by omega)⟩ star_parts star_run p

/-- The three graphs do satisfy the conditions, and they are different (15, 16, 14 perfect matchings, `counts`).  Here: symmetric, no loop,
no triangle, no ring of four. -/
theorem graphs_ok : ∀ t ∈ graphs, (∀ a < 14, ∀ b < 14, bit (row t a) b = bit (row t b) a) ∧ (∀ a < 14, bit (row t a) a = false) ∧
    (∀ a < 14, ∀ b < 14, bit (row t a) b = true → meet (row t a) (row t b) = false) ∧
    (∀ a < 14, ∀ b < a, cnt 14 (row t a &&& row t b) ≤ 1) ∧ ∀ a < 14, row t a < 2 ^ 14 := by decide +kernel

end SevenPairs
