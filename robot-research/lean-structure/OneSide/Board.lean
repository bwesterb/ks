import OneSide.Count

/-! # Boards: the small side as a finite graph with labels

The active rays outside the forcing component are the points of a graph; the label of a point is the number of its
horizontal neighbour (0: none).  A *board* keeps only what is used: no four-cycle (also through the horizontal rays and
`v`), and for one configuration three consequences of the geometry. -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut FifteenActive SeventeenActive

namespace OneSide

/-- A configuration: the labels are `1, ..., k`; `mates` lists the pairs of labels at a right angle; `fam` lists the
sets of horizontal 1s that are to be tried; `geo`: the three geometric facts are used. -/
structure Cfg where
  k : ℕ
  mates : List (ℕ × ℕ)
  fam : List (List ℕ)
  geo : Bool

/-- Labels at a right angle. -/
def Cfg.mate (c : Cfg) (i j : ℕ) : Prop := (i, j) ∈ c.mates ∨ (j, i) ∈ c.mates

section
variable {W : Type} (G : SimpleGraph W) (l : W → ℕ)

/-- A pair: a right angle completed by a horizontal ray. -/
def IsPair (a b : W) : Prop := G.Adj a b ∧ l a = l b ∧ l a ≠ 0

/-- A triangle with the labels `i`, `j`, `m`. -/
def LabTri (i j m : ℕ) : Prop := ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧ l a = i ∧ l b = j ∧ l c = m

/-- Three pairs `a a'`, `b b'`, `c c'` with `a'`-`b`, `b'`-`c`, `c'`-`a` joined: a cycle in the order of the shares. -/
def Ring3 : Prop := ∃ a a' b b' c c', IsPair G l a a' ∧ IsPair G l b b' ∧ IsPair G l c c' ∧ b ≠ a ∧ c ≠ b ∧ a ≠ c ∧
  G.Adj a' b ∧ G.Adj b' c ∧ G.Adj c' a

/-- The last graph of section 4, on eight points; labels `1, 2` (at a right angle), `i`, `j`. -/
def Last (i j : ℕ) : Prop := ∃ p0 p1 p2 p3 p4 p6 p7 p8 : W,
  G.Adj p0 p3 ∧ G.Adj p0 p7 ∧ G.Adj p3 p7 ∧ G.Adj p1 p4 ∧ G.Adj p1 p8 ∧ G.Adj p4 p8 ∧ G.Adj p1 p7 ∧ G.Adj p2 p6 ∧
  G.Adj p3 p6 ∧ G.Adj p2 p8 ∧ l p0 = 1 ∧ l p4 = 1 ∧ l p2 = 2 ∧ l p6 = 2 ∧ l p1 = i ∧ l p7 = i ∧ l p3 = j ∧ l p8 = j ∧
  p0 ≠ p4

/-- The points of `G` with the labels `l` are a board for `c`. -/
structure IsBoard (c : Cfg) : Prop where
  sq : NoSquare G
  le : ∀ a, l a ≤ c.k
  same : ∀ a b d, a ≠ b → l a = l b → l a ≠ 0 → G.Adj a d → ¬G.Adj b d
  mate : ∀ a b, G.Adj a b → ¬c.mate (l a) (l b)
  geo : c.geo = true → ¬(LabTri G l 1 3 4 ∧ LabTri G l 2 3 4) ∧ ¬Ring3 G l ∧ ¬Last G l 3 4 ∧ ¬Last G l 4 3

/-- The points `I` solve the board for the horizontal 1s `S`. -/
structure Solves (S : List ℕ) (I : Set W) : Prop where
  indep : ∀ a ∈ I, ∀ b ∈ I, ¬G.Adj a b
  free : ∀ a ∈ I, l a ≠ 0 → l a ∉ S
  tri : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj a d → a ∈ I ∨ b ∈ I ∨ d ∈ I
  pair : ∀ a b, IsPair G l a b → l a ∉ S → a ∈ I ∨ b ∈ I

/-- Some set of the family can be solved. -/
def Good (c : Cfg) : Prop := ∃ S ∈ c.fam, ∃ I, Solves G l S I

/-- Each point has three neighbours, the horizontal one included, and lies in a base. -/
structure Full : Prop where
  deg : ∀ a, (∃ b d, b ≠ d ∧ G.Adj a b ∧ G.Adj a d) ∧ (l a = 0 → ∃ b d e, b ≠ d ∧ b ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj a d ∧
    G.Adj a e)
  cov : ∀ a, (∃ b d, G.Adj a b ∧ G.Adj b d ∧ G.Adj a d) ∨ ∃ b, IsPair G l a b

end

/-- **All boards for `c` with at most `N` points are good.** -/
def Boards (c : Cfg) (N : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (l : W → ℕ), Fintype.card W ≤ N → IsBoard G l c → Good G l c

/-- The same for full boards. -/
def FullBoards (c : Cfg) (N : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (l : W → ℕ), Fintype.card W ≤ N → IsBoard G l c → Full G l → Good G l c

/-- Deleting points of a board leaves a board. -/
theorem IsBoard.comap {W W' : Type} {G : SimpleGraph W} {l : W → ℕ} {c : Cfg} (h : IsBoard G l c) {f : W' → W}
    (hf : Function.Injective f) : IsBoard (G.comap f) (l ∘ f) c where
  sq a b d e h1 h2 := h.sq _ _ _ _ (fun k => h1 (hf k)) (fun k => h2 (hf k))
  le a := h.le _
  same a b d h1 := h.same _ _ _ fun k => h1 (hf k)
  mate a b := h.mate _ _
  geo hg := by
    obtain ⟨h1, h2, h3, h4⟩ := h.geo hg
    have lt : ∀ i j m, LabTri (G.comap f) (l ∘ f) i j m → LabTri G l i j m := by
      rintro i j m ⟨a, b, c, h⟩; exact ⟨f a, f b, f c, h⟩
    have la : ∀ i j, Last (G.comap f) (l ∘ f) i j → Last G l i j := by
      rintro i j ⟨a, b, c, d, e, g, h, i, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
        h18, h19⟩
      exact ⟨f a, f b, f c, f d, f e, f g, f h, f i, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
        h16, h17, h18, fun k => h19 (hf k)⟩
    refine ⟨fun h => h1 ⟨lt _ _ _ h.1, lt _ _ _ h.2⟩, ?_, fun h => h3 (la _ _ h), fun h => h4 (la _ _ h)⟩
    rintro ⟨a, a', b, b', d, d', p1, p2, p3, n1, n2, n3, h⟩
    exact h2 ⟨f a, f a', f b, f b', f d, f d', p1, p2, p3, fun k => n1 (hf k), fun k => n2 (hf k), fun k => n3 (hf k), h⟩

/-- **A point with at most two neighbours, or in no base, can be deleted.** -/
theorem boards_of_full {c : Cfg} {N : ℕ} (h : FullBoards c N) : Boards c N := by
  classical
  suffices H : ∀ (n : ℕ) (W : Type) [Fintype W] (G : SimpleGraph W) (l : W → ℕ), Fintype.card W = n → n ≤ N →
      IsBoard G l c → Good G l c from fun W _ G l hc hb => H _ W G l rfl hc hb
  intro n
  induction n with
  | zero =>
    intro W _ G l h0 _ hb
    have := Fintype.card_eq_zero_iff.1 h0
    exact h W G l (by omega) hb ⟨fun a => this.elim a, fun a => this.elim a⟩
  | succ n ih =>
    intro W _ G l hn hN hb
    by_cases hf : Full G l
    · exact h W G l (by omega) hb hf
    -- a point `x` that can be put back
    suffices hx : ∃ x, ∀ S I, Solves (G.comap (Subtype.val : {w // w ≠ x} → W)) (l ∘ Subtype.val) S I →
        ∃ I, Solves G l S I by
      obtain ⟨x, hx⟩ := hx
      obtain ⟨S, hS, I, hI⟩ := ih {w // w ≠ x} (G.comap Subtype.val) (l ∘ Subtype.val) (by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega) (by omega)
        (hb.comap Subtype.val_injective)
      exact ⟨S, hS, hx S I hI⟩
    -- if the contexts of `x` are met without `x`, or `x` can be added
    have put : ∀ x S (I : Set {w // w ≠ x}), Solves (G.comap (Subtype.val : {w // w ≠ x} → W)) (l ∘ Subtype.val) S I →
        ((∀ b d, G.Adj x b → G.Adj b d → G.Adj x d → b ∈ Subtype.val '' I ∨ d ∈ Subtype.val '' I) ∧
          ∀ b, IsPair G l x b → l x ∉ S → b ∈ Subtype.val '' I) ∨
        ((l x ≠ 0 → l x ∉ S) ∧ ∀ b, G.Adj x b → b ∉ Subtype.val '' I) → ∃ I, Solves G l S I := by
      intro x S I hI hc
      have ne : ∀ {a}, a ≠ x → ∀ {J : Set {w // w ≠ x}}, (∃ h : a ≠ x, (⟨a, h⟩ : {w // w ≠ x}) ∈ J) → a ∈ Subtype.val '' J :=
        fun _ _ ⟨h, k⟩ => ⟨_, k, rfl⟩
      have t1 : ∀ a b d, a ≠ x → b ≠ x → d ≠ x → G.Adj a b → G.Adj b d → G.Adj a d →
          a ∈ Subtype.val '' I ∨ b ∈ Subtype.val '' I ∨ d ∈ Subtype.val '' I := by
        intro a b d ha hb' hd h1 h2 h3
        rcases hI.tri ⟨a, ha⟩ ⟨b, hb'⟩ ⟨d, hd⟩ h1 h2 h3 with h | h | h
        exacts [Or.inl ⟨_, h, rfl⟩, Or.inr (Or.inl ⟨_, h, rfl⟩), Or.inr (Or.inr ⟨_, h, rfl⟩)]
      have p1 : ∀ a b, a ≠ x → b ≠ x → IsPair G l a b → l a ∉ S → a ∈ Subtype.val '' I ∨ b ∈ Subtype.val '' I := by
        intro a b ha hb' h1 h2
        rcases hI.pair ⟨a, ha⟩ ⟨b, hb'⟩ h1 h2 with h | h
        exacts [Or.inl ⟨_, h, rfl⟩, Or.inr ⟨_, h, rfl⟩]
      have in1 : ∀ a ∈ Subtype.val '' I, ∀ b ∈ Subtype.val '' I, ¬G.Adj a b := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact hI.indep a ha b hb
      have fr1 : ∀ a ∈ Subtype.val '' I, l a ≠ 0 → l a ∉ S := by rintro _ ⟨a, ha, rfl⟩; exact hI.free a ha
      rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · refine ⟨Subtype.val '' I, in1, fr1, fun a b d h1 h2 h3 => ?_, fun a b h1 h2 => ?_⟩
        · by_cases ha : a = x
          · subst ha; exact Or.inr (c1 b d h1 h2 h3)
          by_cases hb' : b = x
          · subst hb'
            rcases c1 a d h1.symm h3 h2 with h | h
            exacts [Or.inl h, Or.inr (Or.inr h)]
          by_cases hd : d = x
          · subst hd
            rcases c1 a b h3.symm h1 h2.symm with h | h
            exacts [Or.inl h, Or.inr (Or.inl h)]
          exact t1 a b d ha hb' hd h1 h2 h3
        · by_cases ha : a = x
          · subst ha; exact Or.inr (c2 b h1 h2)
          by_cases hb' : b = x
          · subst hb'; exact Or.inl (c2 a ⟨h1.1.symm, h1.2.1.symm, h1.2.1 ▸ h1.2.2⟩ (h1.2.1 ▸ h2))
          exact p1 a b ha hb' h1 h2
      · refine ⟨insert x (Subtype.val '' I), ?_, ?_, fun a b d h1 h2 h3 => ?_, fun a b h1 h2 => ?_⟩
        · rintro a (rfl | ha) b (rfl | hb')
          exacts [G.loopless.irrefl _, fun k => c2 b k hb', fun k => c2 a k.symm ha, in1 a ha b hb']
        · rintro a (rfl | ha)
          exacts [c1, fr1 a ha]
        · by_cases ha : a = x
          · exact Or.inl (Or.inl ha)
          by_cases hb' : b = x
          · exact Or.inr (Or.inl (Or.inl hb'))
          by_cases hd : d = x
          · exact Or.inr (Or.inr (Or.inl hd))
          rcases t1 a b d ha hb' hd h1 h2 h3 with h | h | h
          exacts [Or.inl (Or.inr h), Or.inr (Or.inl (Or.inr h)), Or.inr (Or.inr (Or.inr h))]
        · by_cases ha : a = x
          · exact Or.inl (Or.inl ha)
          by_cases hb' : b = x
          · exact Or.inr (Or.inl hb')
          rcases p1 a b ha hb' h1 h2 with h | h
          exacts [Or.inl (Or.inr h), Or.inr (Or.inr h)]
    -- a point in no base
    by_cases hcov : ∀ a, (∃ b d, G.Adj a b ∧ G.Adj b d ∧ G.Adj a d) ∨ ∃ b, IsPair G l a b
    swap
    · push Not at hcov
      obtain ⟨x, h1, h2⟩ := hcov
      exact ⟨x, fun S I hI => put x S I hI (Or.inl ⟨fun b d a1 a2 a3 => absurd a3 (h1 b d a1 a2),
        fun b hb' => absurd hb' (h2 b)⟩)⟩
    -- a point with few neighbours
    have hdeg : ∃ a, ¬((∃ b d, b ≠ d ∧ G.Adj a b ∧ G.Adj a d) ∧ (l a = 0 → ∃ b d e, b ≠ d ∧ b ≠ e ∧ d ≠ e ∧
        G.Adj a b ∧ G.Adj a d ∧ G.Adj a e)) := by
      by_contra hn
      push Not at hn
      exact hf ⟨fun a => ⟨(hn a).1, (hn a).2⟩, hcov⟩
    obtain ⟨x, hx⟩ := hdeg
    refine ⟨x, fun S I hI => put x S I hI ?_⟩
    rcases hcov x with ⟨b, d, h1, h2, h3⟩ | ⟨b, h1⟩
    · -- a triangle and nothing else
      have two : l x = 0 ∧ ∀ e, G.Adj x e → e = b ∨ e = d := by
        by_contra hn
        refine hx ⟨⟨b, d, h2.ne, h1, h3⟩, fun h0 => ?_⟩
        push Not at hn
        obtain ⟨e, he, n1, n2⟩ := hn h0
        exact ⟨b, d, e, h2.ne, n1.symm, n2.symm, h1, h3, he⟩
      by_cases hm : b ∈ Subtype.val '' I ∨ d ∈ Subtype.val '' I
      · refine Or.inl ⟨fun b' d' a1 a2 a3 => ?_, fun b' hb' => absurd two.1 hb'.2.2⟩
        rcases two.2 b' a1 with rfl | rfl <;> rcases two.2 d' a3 with rfl | rfl
        exacts [absurd a2 (G.loopless.irrefl _), hm, hm.symm, absurd a2 (G.loopless.irrefl _)]
      · push Not at hm
        refine Or.inr ⟨fun h0 => absurd two.1 h0, fun e he => ?_⟩
        rcases two.2 e he with rfl | rfl
        exacts [hm.1, hm.2]
    · -- a pair and nothing else
      have one : ∀ e, G.Adj x e → e = b := by
        by_contra hn
        push Not at hn
        obtain ⟨e, he, n1⟩ := hn
        exact hx ⟨⟨b, e, n1.symm, h1.1, he⟩, fun h0 => absurd h0 h1.2.2⟩
      by_cases hm : b ∈ Subtype.val '' I ∨ l x ∈ S
      · refine Or.inl ⟨fun b' d' a1 a2 a3 => ?_, fun b' hb' hS => ?_⟩
        · rw [one b' a1, one d' a3] at a2; exact absurd a2 (G.loopless.irrefl _)
        · rw [one b' hb'.1]; exact hm.resolve_right hS
      · push Not at hm
        exact Or.inr ⟨fun _ => hm.2, fun e he => by rw [one e he]; exact hm.1⟩

end OneSide
