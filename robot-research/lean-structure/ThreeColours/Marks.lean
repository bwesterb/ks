import ThreeColours.Spread

/-! Checkers for lists of colourings and for five marks. -/

open TriangleRules

namespace ThreeColours

/-! ### Lists -/

/-- `L` is a list of KS colourings, and every vertex is selected in at most `a / b` of them. -/
def WordsOk (n : ℕ) (g : List ℕ) (L : List ℕ) (a b : ℕ) : Prop :=
  0 < L.length ∧ (∀ i : Fin L.length, okCol n g (L.getD i 0) = true) ∧ ∀ v : Fin n, (Finset.univ.filter fun i : Fin L.length => (L.getD i 0).testBit v = true).card * b ≤ a * L.length

instance (n : ℕ) (g : List ℕ) (L : List ℕ) (a b : ℕ) : Decidable (WordsOk n g L a b) := by unfold WordsOk; infer_instance

theorem WordsOk.spread {n : ℕ} {g L : List ℕ} {a b : ℕ} (h : WordsOk n g L a b) (hb : 0 < b) : Spread (maskGraph n g) (a / b) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine spread_family h0 (fun i => setOf n (L.getD i 0)) (fun i => okCol_iff.1 (h1 i)) fun v => ?_
  have hb' : (0 : ℝ) < b := Nat.cast_pos.2 hb
  rw [div_mul_eq_mul_div, le_div_iff₀ hb']
  simp only [mem_setOf]
  exact_mod_cast h2 v

theorem Spread.iso {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} {q : ℝ} (h : Spread G q) (q0 : 0 ≤ q) (e : G ≃g H) : Spread H q := by
  refine SpreadP.push h q0 (fun c => c.map e.toEquiv.toEmbedding) (fun c hc => ?_) fun w => .inl ⟨e.symm w, fun c hc => ?_⟩
  · constructor
    · intro v hv w hw hvw
      simp only [Finset.mem_map] at hv hw
      obtain ⟨v, hv, rfl⟩ := hv
      obtain ⟨w, hw, rfl⟩ := hw
      exact hc.apart v hv w hw (e.map_rel_iff'.1 hvw)
    · intro t ht
      obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
      have k : ∀ {a b}, H.Adj a b → G.Adj (e.symm a) (e.symm b) := fun h => e.symm.map_rel_iff'.2 h
      obtain ⟨v, hv, hc⟩ := hc.meets _ (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, k hab, k had, k hbd, rfl⟩)
      refine ⟨e v, ?_, by simp only [Finset.mem_map]; exact ⟨v, hc, rfl⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl <;> simp
  · simp only [Finset.mem_map] at hc
    obtain ⟨v, hv, rfl⟩ := hc
    simpa using hv

/-! ### Five marks -/

/-- For all ordered lists of `d` further marks from `lo` on: one of `L0` (no mark selected so far) or `L1` (one mark so far) has at most one mark in all, or the marks are `bad` (in reverse order). -/
def marksOk (n : ℕ) (bad : List ℕ) : ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, L0, L1, p => !L0.isEmpty || !L1.isEmpty || p == bad
  | d + 1, lo, L0, L1, p => (List.range (n - lo)).all fun k =>
      marksOk n bad d (lo + k) (L0.filter fun m => !m.testBit (lo + k)) ((L1.filter fun m => !m.testBit (lo + k)) ++ L0.filter fun m => m.testBit (lo + k)) ((lo + k) :: p)

theorem marksOk_sound {n : ℕ} {bad : List ℕ} : ∀ d lo L0 L1 p, marksOk n bad d lo L0 L1 p = true → ∀ l : List ℕ, l.length = d → l.Pairwise (· ≤ ·) → (∀ v ∈ l, lo ≤ v ∧ v < n) →
    (∃ m ∈ L0, l.countP (fun v => m.testBit v) ≤ 1) ∨ (∃ m ∈ L1, l.countP (fun v => m.testBit v) = 0) ∨ l.reverse ++ p = bad := by
  intro d
  induction d with
  | zero =>
    intro lo L0 L1 p h l hl _ _
    obtain rfl := List.length_eq_zero_iff.1 hl
    simp only [marksOk, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, beq_iff_eq] at h
    rcases h with (⟨m, h⟩ | ⟨m, h⟩) | h
    · exact .inl ⟨m, h, by simp⟩
    · exact .inr (.inl ⟨m, h, by simp⟩)
    · exact .inr (.inr (by simpa using h))
  | succ d ih =>
    intro lo L0 L1 p h l hl hs hb
    obtain ⟨v, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    rw [List.pairwise_cons] at hs
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hb v (by simp)).1
    have hk := (hb (lo + k) (by simp)).2
    simp only [marksOk, List.all_eq_true, List.mem_range] at h
    rcases ih _ _ _ _ (h k (by omega)) l (by simpa using hl) hs.2 (fun w hw => ⟨hs.1 w hw, (hb w (by simp [hw])).2⟩) with ⟨m, hm, hc⟩ | ⟨m, hm, hc⟩ | e
    · rw [List.mem_filter] at hm
      refine .inl ⟨m, hm.1, ?_⟩
      have : m.testBit (lo + k) = false := by simpa using hm.2
      simpa [this] using hc
    · rw [List.mem_append, List.mem_filter, List.mem_filter] at hm
      rcases hm with ⟨hm, h'⟩ | ⟨hm, h'⟩
      · refine .inr (.inl ⟨m, hm, ?_⟩)
        have : m.testBit (lo + k) = false := by simpa using h'
        rw [List.countP_cons_of_neg (by simp [this])]; exact hc
      · refine .inl ⟨m, hm, ?_⟩
        rw [List.countP_cons_of_pos (by exact h'), hc]
    · exact .inr (.inr (by simpa using e))

theorem count_mask {n w : ℕ} {m : Multiset (Fin n)} {l : List ℕ} (h : m.map Fin.val = (l : Multiset ℕ)) : m.countP (· ∈ setOf n w) = l.countP (fun v => w.testBit v) := by
  have : l.countP (fun v => w.testBit v) = Multiset.countP (fun v => w.testBit v = true) (l : Multiset ℕ) := by rw [Multiset.coe_countP]; congr 1; simp
  rw [this, ← h, Multiset.countP_map, Multiset.countP_eq_card_filter]
  congr 1
  exact Multiset.filter_congr fun v _ => mem_setOf

/-- **Five marks in a mask graph**: one of the colourings in `L` has at most one mark, or the marks are `bad`. -/
theorem five_marks {n : ℕ} {g L bad : List ℕ} (hL : ∀ m ∈ L, okCol n g m = true) (h : marksOk n bad.reverse 5 0 L [] [] = true) (m : Multiset (Fin n)) (hm : m.card = 5) :
    (∃ c, IsColouring (maskGraph n g) c ∧ m.countP (· ∈ c) ≤ 1) ∨ m.map Fin.val = (bad : Multiset ℕ) := by
  set l := (m.map Fin.val).sort (· ≤ ·) with hl
  have e : (l : Multiset ℕ) = m.map Fin.val := Multiset.sort_eq _ _
  have hlen : l.length = 5 := by rw [hl, Multiset.length_sort, Multiset.card_map, hm]
  have key := marksOk_sound 5 0 L [] [] h l hlen (Multiset.pairwise_sort _ _) fun v hv => by
    rw [hl, Multiset.mem_sort, Multiset.mem_map] at hv
    obtain ⟨v, _, rfl⟩ := hv
    exact ⟨Nat.zero_le _, v.2⟩
  rcases key with ⟨w, hw, hc⟩ | ⟨w, hw, _⟩ | h'
  · refine .inl ⟨setOf n w, okCol_iff.1 (hL w hw), ?_⟩
    rw [count_mask e.symm]; exact hc
  · simp at hw
  · right
    rw [List.append_nil, List.reverse_inj] at h'
    rw [← e, h']

/-- Every KS colouring selects at least two of the marks `bad`. -/
theorem two_marks {n : ℕ} {g bad : List ℕ} (h : allCol n g (fun m => decide (2 ≤ bad.countP fun v => m.testBit v)) n 0 0 = true) {c : Finset (Fin n)} (hc : IsColouring (maskGraph n g) c)
    {m : Multiset (Fin n)} (hm : m.map Fin.val = (bad : Multiset ℕ)) : 2 ≤ m.countP (· ∈ c) := by
  obtain ⟨w, hw, rfl⟩ := all_colourings h hc
  rw [count_mask hm]; exact of_decide_eq_true hw

end ThreeColours
