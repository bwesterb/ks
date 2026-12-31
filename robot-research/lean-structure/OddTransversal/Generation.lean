import OddTransversal.Statement

/-! # Section 1: generation -/

open scoped InnerProductSpace
open TriangleRules SevenStarts PathsGenerate

namespace OddTransversal

section Graph
variable {V : Type*} {G : SimpleGraph V} {T : Set (Finset V)} {S A : Set V}

/-- **The core.**  A set closed under the step that contains a helped set is everything.  Used: cliques (of any size), no colouring, one colouring after deleting one vertex outside. -/
theorem closed_univ (hq : ∀ t ∈ T, G.IsClique t) (hu : ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) → ∃ t ∈ T, ∀ v ∈ t, v ∉ c)
    (hn : ∀ q, ∃ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) ∧ ∀ t ∈ T, q ∉ t → ∃ v ∈ t, v ∈ c) (h : Helped G T S A) {C : Set V} (hC : Closed G C) (hS : S ⊆ C) : C = Set.univ := by
  by_contra ne
  obtain ⟨q, qC⟩ := (Set.ne_univ_iff_exists_notMem C).1 ne
  obtain ⟨c, ic, mc⟩ := hn q
  -- the selection: `c` inside `C`, and outside `C` the members of `A` without a selected neighbour
  obtain ⟨t, tT, miss⟩ := hu ({v | v ∈ C ∧ v ∈ c} ∪ {v | v ∉ C ∧ v ∈ A ∧ ∀ u ∈ C, u ∈ c → ¬G.Adj v u}) (by
    rintro v (⟨vC, vc⟩ | ⟨vC, vA, vn⟩) w (⟨wC, wc⟩ | ⟨wC, wA, wn⟩) vw
    · exact ic v vc w wc vw
    · exact wn v vC vc vw.symm
    · exact vn w wC wc vw
    · exact h.indep v vA w wA vw)
  by_cases tC : ∀ v ∈ t, v ∈ C
  · obtain ⟨v, vt, vc⟩ := mc t tT fun k => qC (tC q k)
    exact miss v vt (Or.inl ⟨tC v vt, vc⟩)
  push Not at tC
  obtain ⟨y, yt, yC⟩ := tC
  -- a base with a member outside `C` has at most one member in `C`
  have one : ∀ a ∈ t, ∀ b ∈ t, a ∈ C → b ∈ C → a = b := fun a ha b hb aC bC => by
    by_contra ab
    exact yC (hC y a b aC bC ab (hq t tT yt ha fun e => yC (e ▸ aC)) (hq t tT yt hb fun e => yC (e ▸ bC)))
  obtain ⟨a, at', aA⟩ : ∃ a ∈ t, a ∈ A := by
    by_contra k
    push Not at k
    obtain ⟨v, vt, w, wt, vw, vS, wS⟩ := h.two t tT k
    exact vw (one v vt w wt (hS vS) (hS wS))
  obtain ⟨b, bt, bS⟩ := h.meets t tT
  have ab : a ≠ b := fun e => h.disj a aA (e ▸ bS)
  have aC : a ∉ C := fun k => ab (one a at' b bt k (hS bS))
  refine miss a at' (Or.inr ⟨aC, aA, fun u uC uc au => ?_⟩)
  have : u = b := by
    by_contra ub
    exact aC (hC a u b uC (hS bS) ub au (hq t tT at' bt ab))
  exact miss b bt (Or.inl ⟨hS bS, this ▸ uc⟩)

/-- **The weakening generates.** -/
theorem generates_of_helped (hT : CriticalList G T) (h : Helped G T S A) : Generates G S :=
  generates_iff.2 fun _ hC hS => closed_univ (fun t ht => (hT.clique t ht).1) hT.uncol hT.needed h hC hS

/-- Meeting every odd cycle means that the rest is bipartite. -/
theorem meets_iff {V : Type} {G : SimpleGraph V} {S : Set V} : MeetsOddCycles G S ↔ (G.induce Sᶜ).Colorable 2 := by
  constructor
  · intro h
    by_contra k
    obtain ⟨k, k1, ko, c, ci, ca⟩ := SharedOnce.odd_ring k
    obtain ⟨i, hi⟩ := h k k1 ko (fun i => (c i).1) (Subtype.val_injective.comp ci) fun i => ca i
    exact (c i).2 hi
  · rintro ⟨f⟩ k k1 ko c - ca
    by_contra n
    push Not at n
    have step : ∀ i, f ⟨c (i + 1), n _⟩ ≠ f ⟨c i, n _⟩ := fun i => (f.valid (v := ⟨c i, n _⟩) (w := ⟨c (i + 1), n _⟩) (ca i)).symm
    have par : ∀ m : ℕ, (f ⟨c (m : ZMod k), n _⟩ = f ⟨c 0, n _⟩ ↔ Even m) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.even_add_one, ← ih]
        have e : ((m + 1 : ℕ) : ZMod k) = (m : ZMod k) + 1 := by push_cast; ring
        simp only [e]
        have := step (m : ZMod k)
        have two : ∀ p q r : Fin 2, p ≠ q → (p = r ↔ ¬q = r) := by decide
        exact two _ _ _ this
    have := (par k).1 (by simp)
    exact (Nat.not_even_iff_odd.2 ko) this

/-- A set with bipartite rest is helped by one side of the rest. -/
theorem helped_of_bipartite (hT : ∀ t ∈ T, G.IsClique t ∧ 3 ≤ t.card) (f : (G.induce Sᶜ).Coloring (Fin 2)) : Helped G T S {v | ∃ h : v ∉ S, f ⟨v, h⟩ = 0} := by
  -- two members of a base outside `S` are on different sides
  have diff : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → ∀ (hv : v ∉ S) (hw : w ∉ S), f ⟨v, hv⟩ ≠ f ⟨w, hw⟩ := fun t ht v hv w hw vw a b =>
    f.valid (v := ⟨v, a⟩) (w := ⟨w, b⟩) ((hT t ht).1 hv hw vw)
  refine ⟨fun t ht => ?_, ?_, fun v ⟨h, _⟩ => h, fun t ht k => ?_⟩
  · by_contra k
    push Not at k
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.1 (hT t ht).2
    have h1 := diff t ht a ha b hb ab (k a ha) (k b hb)
    have h2 := diff t ht a ha c hc ac (k a ha) (k c hc)
    have h3 := diff t ht b hb c hc bc (k b hb) (k c hc)
    omega
  · rintro v ⟨hv, ev⟩ w ⟨hw, ew⟩ vw
    exact f.valid (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) vw (ev.trans ew.symm)
  · have one : ∀ v ∈ t, ∀ w ∈ t, v ∉ S → w ∉ S → v = w := fun v hv w hw a b => by
      by_contra vw
      have h1 := diff t ht v hv w hw vw a b
      have h2 : f ⟨v, a⟩ ≠ 0 := fun e => k v hv ⟨a, e⟩
      have h3 : f ⟨w, b⟩ ≠ 0 := fun e => k w hw ⟨b, e⟩
      omega
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.1 (hT t ht).2
    by_cases sa : a ∈ S
    · by_cases sb : b ∈ S
      · exact ⟨a, ha, b, hb, ab, sa, sb⟩
      · exact ⟨a, ha, c, hc, ac, sa, by by_contra sc; exact bc (one b hb c hc sb sc)⟩
    · exact ⟨b, hb, c, hc, bc, by by_contra sb; exact ab (one a ha b hb sa sb), by by_contra sc; exact ac (one a ha c hc sa sc)⟩

/-- **Any set whose complement is bipartite generates.** -/
theorem generates_of_bipartite (hT : CriticalList G T) (h : (G.induce Sᶜ).Colorable 2) : Generates G S := by
  obtain ⟨f⟩ := h
  exact generates_of_helped hT (helped_of_bipartite hT.clique f)

/-- Two independent sets, not necessarily disjoint, leave a set with bipartite complement. -/
theorem bipartite_of_two {A B : Set V} (hA : ∀ v ∈ A, ∀ w ∈ A, ¬G.Adj v w) (hB : ∀ v ∈ B, ∀ w ∈ B, ¬G.Adj v w) : (G.induce (A ∪ B)ᶜᶜ).Colorable 2 := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v.1 ∈ A then 0 else 1) ?_⟩
  rintro ⟨v, hv⟩ ⟨w, hw⟩ (vw : G.Adj v w)
  rw [compl_compl] at hv hw
  by_cases a : v ∈ A <;> by_cases b : w ∈ A <;> simp only [a, b, if_true, if_false]
  · exact absurd vw (hA v a w b)
  · decide
  · decide
  · exact absurd vw (hB v (hv.resolve_left a) w (hw.resolve_left b))

end Graph

/-! ### Rays -/

section Rays
variable {V : Type} {x : V → E} {S : Set V}

theorem reached_eq : SevenPairs.reached x S = {v | Built (orthGraph x) S v} := by
  ext v
  constructor
  · intro h
    induction h with
    | start v h => exact Built.known h
    | perp v a b _ _ ab h1 h2 i1 i2 => exact Built.step i1 i2 ab h1 h2
  · intro h
    induction h with
    | known h => exact .start _ h
    | step _ _ ab h1 h2 i1 i2 => exact .perp _ _ _ i1 i2 ab h1 h2

theorem reached_univ : SevenPairs.reached x S = Set.univ ↔ Generates (orthGraph x) S := by
  rw [reached_eq]; exact Set.eq_univ_iff_forall

/-- The list of all bases of a ray-critical system. -/
theorem criticalList [Fintype V] (hx : OneCut.RayCritical x) : CriticalList (orthGraph x) {t | (orthGraph x).IsNClique 3 t} where
  clique t ht := ⟨ht.1, ht.2.ge⟩
  uncol c hc := by
    classical
    obtain ⟨t, ht, k⟩ := hx.ks.uncol c hc
    exact ⟨t, SimpleGraph.mem_cliqueFinset_iff.1 ht, k⟩
  needed q := by
    classical
    obtain ⟨c, -, h1, h2⟩ := hx.needed q
    exact ⟨c, h1, fun t ht => h2 t (SimpleGraph.mem_cliqueFinset_iff.2 ht)⟩

end Rays

end OddTransversal
