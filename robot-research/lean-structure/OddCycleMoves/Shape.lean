import OddCycleMoves.Count

/-! # The graph of partners and moves (section 1) -/

open scoped Classical
open SimpleGraph Finset

namespace OddCycleMoves

variable {W : Type} [Fintype W] {K : SimpleGraph W}

/-- **The graph of partners and moves.** -/
def moves (K : SimpleGraph W) : SimpleGraph {v // Mark K v} where
  Adj a b := Common K a b
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- With numbers that change by one along every edge a graph is a disjoint union of paths. -/
theorem acyclic_of_index {L : Type} {M : SimpleGraph L} (i : L → ℕ) (inj : Function.Injective i) (h : ∀ a b, M.Adj a b → i a + 1 = i b ∨ i b + 1 = i a) : M.IsAcyclic := by
  intro v C hC
  obtain ⟨w, hw, mx⟩ := exists_max_image C.support.toFinset i ⟨v, by simp⟩
  have hw := List.mem_toFinset.1 hw
  have hD := hC.rotate hw
  have sub : ∀ u ∈ (C.rotate w hw).support, i u ≤ i w := fun u hu => mx u (List.mem_toFinset.2 ((C.mem_support_rotate_iff w hw).1 hu))
  have a1 := (C.rotate w hw).adj_snd hD.not_nil
  have a2 := (C.rotate w hw).adj_penultimate hD.not_nil
  have l1 : i (C.rotate w hw).snd ≤ i w := sub _ (Walk.getVert_mem_support _ 1)
  have l2 : i (C.rotate w hw).penultimate ≤ i w := sub _ (Walk.getVert_mem_support (C.rotate w hw) ((C.rotate w hw).length - 1))
  refine hD.snd_ne_penultimate (inj ?_)
  rcases h _ _ a1 with e | e <;> rcases h _ _ a2 with e' | e' <;> omega

theorem degree_of_index {L : Type} [Fintype L] {M : SimpleGraph L} (i : L → ℕ) (inj : Function.Injective i) (h : ∀ a b, M.Adj a b → i a + 1 = i b ∨ i b + 1 = i a) (v : L) : M.degree v ≤ 2 := by
  rw [← card_neighborFinset_eq_degree, ← card_image_of_injective _ inj]
  refine (card_le_card (t := {i v + 1, i v - 1}) fun k hk => ?_).trans card_le_two
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hk
  simp only [mem_insert, mem_singleton]
  rcases h v w ((mem_neighborFinset _ _ _).1 hw) with e | e <;> omega

variable {n : ℕ} {f : ℕ → W}

/-- **The shape.**  Either every edge of every odd cycle is a move: the partners and moves are the vertices and edges of an odd cycle.  Or they are a disjoint union of paths (no cycle,
degrees at most two), and every component contains the start of a gap of its own. -/
theorem shape (R : Ring K n f) :
    ((∀ v, Mark K v ↔ ∃ i < n, f i = v) ∧ ∀ v w, Common K v w ↔ ∃ i < n, s(f i, f (i + 1)) = s(v, w)) ∨
    ((moves K).IsAcyclic ∧ (∀ v, (moves K).degree v ≤ 2) ∧ Fintype.card (moves K).ConnectedComponent ≤ #(gaps K n f)) := by
  by_cases all : ∀ i < n, Common K (f i) (f (i + 1))
  · left
    refine ⟨fun v => ⟨R.marks v, ?_⟩, fun v w => ⟨R.commons v w, ?_⟩⟩
    · rintro ⟨i, hi, rfl⟩; exact (all i hi).mark
    · rintro ⟨i, hi, e⟩
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [all i hi, (all i hi).symm]
  · right
    push Not at all
    obtain ⟨z, zn, nz⟩ := all
    have pl : ∀ v : {v // Mark K v}, ∃ i < n, f i = v.1 := fun v => R.marks v.1 v.2
    choose p pn pf using pl
    -- the places counted from the edge that is no move
    let i : {v // Mark K v} → ℕ := fun v => if z < p v then p v - (z + 1) else p v + n - (z + 1)
    have inj : Function.Injective i := by
      intro a b e
      have h1 := pn a; have h2 := pn b
      have : p a = p b := by simp only [i] at e; split_ifs at e <;> omega
      exact Subtype.ext (by rw [← pf a, ← pf b, this])
    have next : ∀ a b : {v // Mark K v}, ∀ k < n, k ≠ z → f k = a.1 → f (k + 1) = b.1 → i a + 1 = i b := by
      intro a b k kn kz ea eb
      have pa : p a = k := R.inj _ (pn a) _ kn ((pf a).trans ea.symm)
      have hb := pn b
      rcases Nat.lt_or_ge (k + 1) n with h | h
      · have pb : p b = k + 1 := R.inj _ hb _ h ((pf b).trans eb.symm)
        simp only [i]; rw [pa, pb]; split_ifs <;> omega
      · obtain rfl : n = k + 1 := by omega
        have pb : p b = 0 := R.inj _ hb 0 (by omega) ((pf b).trans (eb.symm.trans R.close))
        simp only [i]; rw [pa, pb]; split_ifs <;> omega
    have step : ∀ a b, (moves K).Adj a b → i a + 1 = i b ∨ i b + 1 = i a := by
      intro a b h
      have h : Common K a.1 b.1 := h
      obtain ⟨k, kn, e⟩ := R.commons _ _ h
      have kz : k ≠ z := by
        rintro rfl
        rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact nz (e1 ▸ e2 ▸ h)
        · exact nz (e1 ▸ e2 ▸ h.symm)
      rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
      exacts [Or.inl (next a b k kn kz e1 e2), Or.inr (next b a k kn kz e1 e2)]
    refine ⟨acyclic_of_index i inj step, degree_of_index i inj step, ?_⟩
    -- the last partner of each path
    have last : ∀ c : (moves K).ConnectedComponent, ∃ v, (moves K).connectedComponentMk v = c ∧ p v ∈ gaps K n f := by
      intro c
      obtain ⟨v, hv, mx⟩ := exists_max_image (univ.filter fun v => (moves K).connectedComponentMk v = c) i (by
        obtain ⟨v, hv⟩ := c.nonempty_supp; exact ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩⟩)
      have hv := (mem_filter.1 hv).2
      refine ⟨v, hv, mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 (pn v), (pf v).symm ▸ v.2⟩, fun h => ?_⟩⟩
      rw [pf v] at h
      have a : (moves K).Adj v ⟨_, h.symm.mark⟩ := h
      have := mx ⟨_, h.symm.mark⟩ (mem_filter.2 ⟨mem_univ _, (ConnectedComponent.sound a.symm.reachable).trans hv⟩)
      have := next v ⟨_, h.symm.mark⟩ (p v) (pn v) (fun e => nz (by rw [← e, pf v]; exact h)) (pf v) rfl
      omega
    choose g hg gg using last
    rw [← card_univ]
    refine card_le_card_of_injOn (fun c => p (g c)) (fun c _ => gg c) fun c _ d _ e => ?_
    have : g c = g d := Subtype.ext (by rw [← pf (g c), ← pf (g d)]; exact congrArg f e)
    rw [← hg c, ← hg d, this]

/-- **The inequality (1) for the paths**: `ℓ + 4 g ≤ |K|`, and the shape.  `U` contains every vertex that has a neighbour. -/
theorem shape_le (g : Girth K) (n2 : ¬Two K) (m : ∃ v, Mark K v) (U : Finset W) (hU : ∀ v w, K.Adj v w → v ∈ U) :
    ((∃ n f, Ring K n f ∧ (∀ v, Mark K v ↔ ∃ i < n, f i = v) ∧ ∀ v w, Common K v w ↔ ∃ i < n, s(f i, f (i + 1)) = s(v, w)) ∧ #{v | Mark K v} ≤ #U) ∨
    ((moves K).IsAcyclic ∧ (∀ v, (moves K).degree v ≤ 2) ∧ #{v | Mark K v} + 4 * Fintype.card (moves K).ConnectedComponent ≤ #U) := by
  obtain ⟨z, mz⟩ := m
  rw [two_iff] at n2
  push Not at n2
  obtain ⟨u, p, hp, odd⟩ := n2
  have hz := mz u p hp odd
  have R := ring_of (hp.rotate hz) (by rw [Walk.length_rotate]; exact odd)
  have le := gaps_le g R (by simpa using mz) U hU
  rcases shape R with h | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨⟨_, _, R, h⟩, by omega⟩
  · exact Or.inr ⟨h1, h2, by omega⟩

/-- **The number of labellings with a given move**: `2 ^ c`, so `2 ^ (c - 1)` up to exchanging the two labels, where `c` is the number of components of `K`. -/
theorem card_only {v w : W} (h : ∃ c, Only K v w c) : Fintype.card {c // Only K v w c} = 2 ^ Fintype.card K.ConnectedComponent := by
  obtain ⟨c₀, h₀⟩ := h
  have const : ∀ c, Only K v w c → ∀ a b, K.Adj a b → (c a ^^ c₀ a) = (c b ^^ c₀ b) := fun c h a b k => by
    have h1 := h a b k; have h2 := h₀ a b k
    have : (c a = c b) ↔ (c₀ a = c₀ b) := h1.trans h2.symm
    revert this; cases c a <;> cases c b <;> cases c₀ a <;> cases c₀ b <;> decide
  have const' : ∀ c, Only K v w c → ∀ a b, K.Reachable a b → (c a ^^ c₀ a) = (c b ^^ c₀ b) := fun c h a b r => by
    obtain ⟨p⟩ := r
    induction p with
    | nil => rfl
    | cons e r ih => exact (const c h _ _ e).trans ih
  have e : (K.ConnectedComponent → Bool) ≃ {c // Only K v w c} := {
    toFun := fun φ => ⟨fun a => c₀ a ^^ φ (K.connectedComponentMk a), fun a b k => by
      show (c₀ a ^^ φ (K.connectedComponentMk a)) = (c₀ b ^^ φ (K.connectedComponentMk b)) ↔ _
      rw [ConnectedComponent.sound k.reachable, ← h₀ a b k]
      cases c₀ a <;> cases c₀ b <;> cases φ (K.connectedComponentMk b) <;> decide⟩
    invFun := fun c C => c.1 C.out ^^ c₀ C.out
    left_inv := fun φ => by
      funext C
      have : K.connectedComponentMk C.out = C := Quot.out_eq C
      simp only [this]; cases c₀ C.out <;> cases φ C <;> rfl
    right_inv := fun c => by
      refine Subtype.ext (funext fun a => ?_)
      have r : K.Reachable (K.connectedComponentMk a).out a := ConnectedComponent.exact (Quot.out_eq _)
      simp only [const' c.1 c.2 _ _ r]
      cases c₀ a <;> cases c.1 a <;> rfl }
  rw [← Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]

end OddCycleMoves
