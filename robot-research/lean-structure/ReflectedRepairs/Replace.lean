import ReflectedRepairs.Statement
import TwoWinners.Select

/-! # Simultaneous replacements (math-model 046, section 1) -/

open Classical TriangleRules

namespace ReflectedRepairs

open TwoWinners (Winner Separate)

theorem replacement : ReplacementTheorem := by
  intro V α _ _ G T f Av hc tie hG h1 h2
  -- the replacement in the base `t`
  let P : Finset V → V → Prop := fun t y => ∃ x, Winner f t x ∧ (∀ s ∈ T, Winner f s x → s = t) ∧ y ∈ t ∧ y ≠ x ∧ Av y
  let pick : Finset V → V := fun t => if h : ∃ y, P t y then h.choose else (Classical.choice (by
    by_contra hV
    rw [not_nonempty_iff] at hV
    obtain ⟨t, ht, -⟩ := hG ∅ (by simp)
    exact hV.false (hc t ht).1.choose))
  have pick_spec : ∀ t, (∃ y, P t y) → P t (pick t) := fun t h => by
    simp only [pick, dite_eq_left h]; exact h.choose_spec
  let S : Set V := {y | ∃ t ∈ T, (∃ y, P t y) ∧ y = pick t}
  have SAv : ∀ y ∈ S, Av y := by
    rintro y ⟨t, -, h, rfl⟩
    obtain ⟨x, -, -, -, -, h⟩ := pick_spec t h; exact h
  let g : V → Lex (Bool × α) := fun v => toLex (decide (v ∈ S), f v)
  have g_lt : ∀ v w, g v < g w ↔ (v ∉ S ∧ w ∈ S) ∨ ((v ∈ S ↔ w ∈ S) ∧ f v < f w) := by
    intro v w
    simp only [g, Prod.Lex.toLex_lt_toLex, Bool.lt_iff, decide_eq_false_iff_not, decide_eq_true_eq, decide_eq_decide]
  have tie' : ∀ v u, G.Adj v u → g v ≠ g u := by
    intro v u h e
    have := congrArg (fun q => (ofLex q).2) e
    exact tie v u h this
  obtain ⟨D, d1, -, d3⟩ := TwoWinners.greedy_core G (T : Set (Finset V)) g (fun _ => True) tie' fun t ht => by
    obtain ⟨v, hv, hm⟩ := t.exists_max_image g (hc t ht).1
    exact ⟨v, hv, trivial, fun w hw _ hwv => (hm w hw).lt_of_ne (tie' w v ((hc t ht).2 hw hv hwv))⟩
  obtain ⟨B, hB, hm⟩ := hG D d1
  obtain ⟨A, hA, a, b, ⟨a1, -, a2⟩, ⟨b1, -, b2⟩, hab, n1, n2⟩ := d3 B hB hm
  have a2 : ∀ w ∈ A, w ≠ a → g w < g a := fun w hw => a2 w hw trivial
  have b2 : ∀ w ∈ B, w ≠ b → g w < g b := fun w hw => b2 w hw trivial
  -- a winner that is no replacement is an old winner, and it is not replaced
  have old : ∀ A ∈ T, ∀ a ∈ A, (∀ w ∈ A, w ≠ a → g w < g a) → a ∉ S → Winner f A a ∧ ¬Replaced T f Av a := by
    intro A hA a ha hw hS
    have hn : ∀ w ∈ A, w ≠ a → w ∉ S ∧ f w < f a := fun w h1 h2 => by
      rcases (g_lt w a).1 (hw w h1 h2) with h | h
      · exact absurd h.2 hS
      · exact ⟨fun h' => hS (h.1.1 h'), h.2⟩
    have W : Winner f A a := ⟨ha, fun w h1 h2 => (hn w h1 h2).2⟩
    refine ⟨W, ?_⟩
    rintro ⟨t, ht, w1, w2, y, yt, ya, yA⟩
    obtain rfl := w2 A hA W
    have hP : ∃ y, P A y := ⟨y, a, w1, w2, yt, ya, yA⟩
    obtain ⟨x, x1, -, x3, x4, -⟩ := pick_spec A hP
    have : pick A ∈ S := ⟨A, hA, hP, rfl⟩
    by_cases h : pick A = a
    · exact hS (h ▸ this)
    · exact (hn _ x3 h).1 this
  -- no replacement in the pair
  have key : ∀ A ∈ T, ∀ B ∈ T, ∀ a b, a ∈ A → b ∈ B → (∀ w ∈ B, w ≠ b → g w < g b) → G.Adj a b → b ∉ A → a ∉ S := by
    intro A hA B hB a b ha hb hw hab hbA hS
    obtain ⟨k1, k2⟩ := h2 a b (SAv a hS) hab fun t ht hat => by rwa [h1 a (SAv a hS) t ht A hA hat ha]
    exact k2 B hB (old B hB b hb hw fun h => k1 (SAv b h)).1
  have aS := key A hA B hB a b a1 b1 b2 hab n2
  have bS := key B hB A hA b a b1 a1 a2 hab.symm n1
  obtain ⟨wa, ra⟩ := old A hA a a1 a2 aS
  obtain ⟨wb, rb⟩ := old B hB b b1 b2 bS
  refine ⟨A, hA, B, hB, a, b, wa, wb, hab, n1, n2, fun hs =>
    TwoWinners.disjoint_of (fun t ht => (hc t ht).2) hs hA hB a1 b1 hab n1 n2, ?_⟩
  rintro c (rfl | rfl)
  · exact ra
  · exact rb

end ReflectedRepairs
