import OnePair.Checks

/-! # From rays to labelled boards -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut FifteenActive SeventeenActive OneSide

namespace OnePair

/-- A labelled board: `G` the right angles, `l` the labels of the horizontal neighbours (0: none), `m` the mates. -/
structure Brd {W : Type} (G : SimpleGraph W) (l : W → ℕ) (m : ℕ → ℕ → Prop) : Prop where
  sq : NoSquare G
  same : ∀ a b d, a ≠ b → l a = l b → l a ≠ 0 → G.Adj a d → ¬G.Adj b d
  mate : ∀ a b, G.Adj a b → ¬m (l a) (l b)
  sign : ∀ i i' j j' k, k ≠ 0 → m i i' → m j j' → LabTri G l i j' k → ¬LabTri G l i' j k

/-- The points `I` solve the board for the horizontal 1s `S`. -/
structure Solv {W : Type} (G : SimpleGraph W) (l : W → ℕ) (S : Set ℕ) (I : Set W) : Prop where
  indep : ∀ a ∈ I, ∀ b ∈ I, ¬G.Adj a b
  free : ∀ a ∈ I, l a ≠ 0 → l a ∉ S
  tri : ∀ a b d, G.Adj a b → G.Adj b d → G.Adj a d → a ∈ I ∨ b ∈ I ∨ d ∈ I
  pair : ∀ a b, IsPair G l a b → l a ∉ S → a ∈ I ∨ b ∈ I

theorem Brd.comap {W W' : Type} {G : SimpleGraph W} {l : W → ℕ} {m : ℕ → ℕ → Prop} (h : Brd G l m) {f : W' → W}
    (hf : Function.Injective f) : Brd (G.comap f) (l ∘ f) m where
  sq a b d e h1 h2 := h.sq _ _ _ _ (fun k => h1 (hf k)) (fun k => h2 (hf k))
  same a b d h1 := h.same _ _ _ fun k => h1 (hf k)
  mate a b := h.mate _ _
  sign i i' j j' k h0 h1 h2 := by
    rintro ⟨a, b, c, h3⟩ ⟨a', b', c', h4⟩
    exact h.sign i i' j j' k h0 h1 h2 ⟨f a, f b, f c, h3⟩ ⟨f a', f b', f c', h4⟩

/-- **A point with at most two neighbours, or in no base, can be put back** (the proof of `OneSide.boards_of_full`). -/
theorem put_back {W : Type} {G : SimpleGraph W} {l : W → ℕ} (hf : ¬Full G l) : ∃ x, ∀ (S : Set ℕ) I,
    Solv (G.comap (Subtype.val : {w // w ≠ x} → W)) (l ∘ Subtype.val) S I → ∃ I, Solv G l S I := by
  classical
  -- if the contexts of `x` are met without `x`, or `x` can be added
  have put : ∀ x (S : Set ℕ) (I : Set {w // w ≠ x}), Solv (G.comap (Subtype.val : {w // w ≠ x} → W)) (l ∘ Subtype.val) S I →
      ((∀ b d, G.Adj x b → G.Adj b d → G.Adj x d → b ∈ Subtype.val '' I ∨ d ∈ Subtype.val '' I) ∧
        ∀ b, IsPair G l x b → l x ∉ S → b ∈ Subtype.val '' I) ∨
      ((l x ≠ 0 → l x ∉ S) ∧ ∀ b, G.Adj x b → b ∉ Subtype.val '' I) → ∃ I, Solv G l S I := by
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

/-- Every board contains a full one; what solves the full one can be completed. -/
theorem exists_full : ∀ (n : ℕ) (W : Type) [Fintype W] (G : SimpleGraph W) (l : W → ℕ), Fintype.card W = n →
    ∃ (W' : Type) (_ : Fintype W') (f : W' → W), Function.Injective f ∧ Full (G.comap f) (l ∘ f) ∧
      ∀ S I, Solv (G.comap f) (l ∘ f) S I → ∃ I, Solv G l S I := by
  classical
  intro n
  induction n with
  | zero =>
    intro W _ G l h0
    have := Fintype.card_eq_zero_iff.1 h0
    exact ⟨W, inferInstance, id, Function.injective_id, ⟨fun a => this.elim a, fun a => this.elim a⟩, fun S I h => ⟨I, h⟩⟩
  | succ n ih =>
    intro W _ G l hn
    by_cases hf : Full G l
    · exact ⟨W, inferInstance, id, Function.injective_id, hf, fun S I h => ⟨I, h⟩⟩
    obtain ⟨x, hx⟩ := put_back hf
    obtain ⟨W', i, f, f1, f2, f3⟩ := ih {w // w ≠ x} (G.comap Subtype.val) (l ∘ Subtype.val) (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega)
    refine ⟨W', i, Subtype.val ∘ f, Subtype.val_injective.comp f1, f2, fun S I h => ?_⟩
    obtain ⟨J, hJ⟩ := f3 S I h
    exact hx S J hJ

/-! ### The second sign test -/

variable {V : Type} {x : V → E} {v : V}

theorem two_sign {M N r s r' s' a b : ℝ} (H : 0 < M) (K : 0 < N) (o : r * r' * M + s * s' * N = 0)
    (h1 : r' * a * (r' * a * M + s' * b * N) < 0) (h2 : s * b * (r * a * M + s * b * N) < 0) : False := by
  have p1 : (r' * a) ^ 2 * M < -(r' * a * (s' * b)) * N := by
    have e : r' * a * (r' * a * M + s' * b * N) = (r' * a) ^ 2 * M + r' * a * (s' * b) * N := by ring
    linarith
  have p2 : (s * b) ^ 2 * N < -(s * b * (r * a)) * M := by
    have e : s * b * (r * a * M + s * b * N) = (s * b) ^ 2 * N + s * b * (r * a) * M := by ring
    linarith
  have q := mul_lt_mul'' p1 p2 (by positivity) (by positivity)
  have e : r * r' * (s * s') * M = -(s * s') ^ 2 * N := by linear_combination (s * s') * o
  have t : 0 ≤ (s * s') ^ 2 * N * (a * b) ^ 2 * N := by positivity
  have u : 0 ≤ (r' * a) ^ 2 * M * ((s * b) ^ 2 * N) := by positivity
  have w : -(r' * a * (s' * b)) * N * (-(s * b * (r * a)) * M) = -((s * s') ^ 2 * N * (a * b) ^ 2 * N) := by
    linear_combination ((a * b) ^ 2 * N) * e
  linarith

/-- **The sign test with two pairs of mates.**  Triangles with the horizontal neighbours `h, k', w` and `h', k, w` do not
both occur when `h ⟂ h'` and `k ⟂ k'`. -/
theorem sign_test_two (hx : IsRays x) {h h' k k' w : V} (vh : Orth x v h) (vh' : Orth x v h') (vk : Orth x v k)
    (vk' : Orth x v k') (vw : Orth x v w) (hh : Orth x h h') (kk : Orth x k k')
    (h1 : ⟪x h, x k'⟫_ℝ * ⟪x k', x w⟫_ℝ * ⟪x h, x w⟫_ℝ < 0) (h2 : ⟪x h', x k⟫_ℝ * ⟪x k, x w⟫_ℝ * ⟪x h', x w⟫_ℝ < 0) :
    False := by
  obtain ⟨r, s, ek⟩ := mem_span_pair (p := x k) (hx.ne_zero h) (hx.ne_zero h') (hx.ne_zero v) hh vh vh' vk
  obtain ⟨r', s', ek'⟩ := mem_span_pair (p := x k') (hx.ne_zero h) (hx.ne_zero h') (hx.ne_zero v) hh vh vh' vk'
  obtain ⟨a, b, ew⟩ := mem_span_pair (p := x w) (hx.ne_zero h) (hx.ne_zero h') (hx.ne_zero v) hh vh vh' vw
  have H : 0 < ⟪x h, x h⟫_ℝ := real_inner_self_pos.2 (hx.ne_zero h)
  have K : 0 < ⟪x h', x h'⟫_ℝ := real_inner_self_pos.2 (hx.ne_zero h')
  have o1 : ⟪x h, x h'⟫_ℝ = 0 := hh
  have o2 : ⟪x h', x h⟫_ℝ = 0 := orth_symm hh
  have o3 : ⟪x k, x k'⟫_ℝ = 0 := kk
  rw [ek, ek'] at o3
  rw [ek', ew] at h1
  rw [ek, ew] at h2
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, o1, o2, mul_zero, add_zero,
    zero_add] at o3 h1 h2
  set M := ⟪x h, x h⟫_ℝ
  set N := ⟪x h', x h'⟫_ℝ
  exact two_sign (r := r) (s := s) (r' := r') (s' := s') (a := a) (b := b) H K (by linear_combination o3) (by
    have e : r' * M * (a * (r' * M) + b * (s' * N)) * (a * M) = M ^ 2 * (r' * a * (r' * a * M + s' * b * N)) := by ring
    have h1 : M ^ 2 * (r' * a * (r' * a * M + s' * b * N)) < 0 := by rw [← e]; exact h1
    by_contra hn; push Not at hn; exact absurd h1 (not_lt.2 (mul_nonneg (sq_nonneg M) hn))) (by
    have e : s * N * (a * (r * M) + b * (s * N)) * (b * N) = N ^ 2 * (s * b * (r * a * M + s * b * N)) := by ring
    have h2 : N ^ 2 * (s * b * (r * a * M + s * b * N)) < 0 := by rw [← e]; exact h2
    by_contra hn; push Not at hn; exact absurd h2 (not_lt.2 (mul_nonneg (sq_nonneg N) hn)))

end OnePair
