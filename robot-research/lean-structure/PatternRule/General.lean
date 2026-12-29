import PatternRule.Main
import Exchange.General

/-!
# The pattern rule: general forms

1. `core` (in `Main.lean`): any probability space, any measurable choice of a set of vertices, any
   finite family of functions of that set.
2. `pattern_rule_space`: circles of 45 degrees in any real or complex inner product space, any
   probability measure, any list `T` of finite sets (full or partial bases of any size).  Zero
   vectors are allowed.
3. `star_iff`: weights with (∗) exist exactly when the graph has no colouring.
4. `mistakes_star`: the 0/1 weights of an arbitrary assignment, with any number of mistakes; for one
   mistake this is rule (I) of round 29.
5. `greedy`, `greedy_rule`: the greedy rule.  Its weights depend on the position, not only on the
   pattern, so it is a case of the averaging argument, not of `pattern_rule_graph`.
6. `excluded_hom`: a graph without a position excludes every graph into which it maps.
-/

open MeasureTheory
open scoped Classical

namespace PatternRule

open TriangleRules StarBases

/-! ### 2. Any inner product space -/

section Space
variable {𝕜 H : Type} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace H] [OpensMeasurableSpace H]

theorem pattern_rule_space {V : Type} [Finite V] (μ : Measure H) [IsProbabilityMeasure μ]
    (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → H) (φ : Finset V → Set V → ℝ)
    (hx : ∀ v w, G.Adj v w → inner 𝕜 (x v) (x w) = 0) (hφ : Star G T φ) :
    1 ≤ ∑ t ∈ T, ∫ p in {p | Misses t {v | Exchange.General.NearK 𝕜 p (x v)}},
      φ t ({v | Exchange.General.NearK 𝕜 p (x v)} ∩ outside G t) ∂μ := by
  refine pattern_rule_measure μ G T φ hφ (fun p => {v | Exchange.General.NearK 𝕜 p (x v)}) (fun v => ?_)
    (Filter.Eventually.of_forall fun p v hv w hw h => Exchange.General.nearK_not_orth hv hw (hx v w h))
  change MeasurableSet {p : H | ‖p‖ ^ 2 * ‖x v‖ ^ 2 < 2 * ‖inner 𝕜 p (x v)‖ ^ 2}
  exact (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

end Space

section Graph
variable {V : Type}

/-! ### 3. When (∗) can be met -/

theorem star_iff (G : SimpleGraph V) (T : Finset (Finset V)) :
    (∃ φ, Star G T φ) ↔ GraphUncolourable G T := by
  constructor
  · rintro ⟨φ, h⟩ c hc
    by_contra hn
    push Not at hn
    have := h c hc
    rw [Finset.filter_eq_empty_iff.2 fun t ht hm => ?_, Finset.sum_empty] at this
    · linarith
    · obtain ⟨v, hv, hvc⟩ := hn t ht
      exact hm v hv hvc
  · intro h
    refine ⟨fun _ _ => 1, fun D hD => ?_⟩
    obtain ⟨t, ht, hm⟩ := h D hD
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hm⟩⟩

/-! ### 4. Weights from an assignment with mistakes -/

/-- `x` is in a pair of joined 1s of `c`. -/
def BadEnd (G : SimpleGraph V) (c : Set V) (x : V) : Prop := x ∈ c ∧ ∃ y ∈ c, G.Adj x y

/-- `y` is *live* for the base `t` and the assignment `c`: `y` is 0, it is joined to a 1 of `t`, and
it lies in a listed set without a 1 or is joined to a second 1. -/
def Live (G : SimpleGraph V) (T : Finset (Finset V)) (c : Set V) (t : Finset V) (y : V) : Prop :=
  y ∉ c ∧ ∃ x ∈ t, x ∈ c ∧ G.Adj x y ∧
    ((∃ s ∈ T, y ∈ s ∧ Misses s c) ∨ ∃ x' ∈ c, x' ≠ x ∧ G.Adj x' y)

/-- Weight 1 if `t` meets a mistake of `c` (a joined pair of 1s, or no 1 in `t`) or if the pattern
contains a live ray; otherwise 0. -/
noncomputable def mistakeWeight (G : SimpleGraph V) (T : Finset (Finset V)) (c : Set V)
    (t : Finset V) (Y : Set V) : ℝ :=
  if Misses t c ∨ (∃ x ∈ t, BadEnd G c x) ∨ ∃ y ∈ Y, Live G T c t y then 1 else 0

/-- The 1s of `c` outside `D` that a chain of length at most `n` joins to a mistake of `c`. -/
def reach (G : SimpleGraph V) (T : Finset (Finset V)) (c D : Set V) : ℕ → Set V
  | 0 => {x | x ∈ c ∧ x ∉ D ∧ (BadEnd G c x ∨ ∃ y ∈ D, y ∉ c ∧ G.Adj x y ∧ ∃ s ∈ T, y ∈ s ∧ Misses s c)}
  | n + 1 => {x | x ∈ c ∧ x ∉ D ∧ ∃ y ∈ D, y ∉ c ∧ G.Adj x y ∧ ∃ x' ∈ reach G T c D n, G.Adj x' y}

/-- **The weights of any assignment satisfy (∗)** in a graph without a colouring whose listed sets
are cliques. -/
theorem mistakes_star (G : SimpleGraph V) (T : Finset (Finset V))
    (hT : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → G.Adj v w) (hG : GraphUncolourable G T)
    (c : Set V) : Star G T (mistakeWeight G T c) := by
  intro D hD
  suffices h : ∃ t ∈ T, Misses t D ∧ mistakeWeight G T c t (D ∩ outside G t) = 1 by
    obtain ⟨t, ht, hm, h1⟩ := h
    rw [← h1]
    refine Finset.single_le_sum (f := fun t => mistakeWeight G T c t (D ∩ outside G t))
      (fun s _ => ?_) (Finset.mem_filter.2 ⟨ht, hm⟩)
    unfold mistakeWeight; split_ifs <;> norm_num
  by_contra hcon
  push Not at hcon
  -- the rays to be changed
  let X : Set V := {x | ∃ n, x ∈ reach G T c D n}
  let Y : Set V := {y | y ∈ D ∧ y ∉ c ∧ ((∃ s ∈ T, y ∈ s ∧ Misses s c) ∨ ∃ x ∈ X, G.Adj x y)}
  have hX : ∀ x ∈ X, x ∈ c ∧ x ∉ D := by
    rintro x ⟨n, hn⟩
    cases n with
    | zero => exact ⟨hn.1, hn.2.1⟩
    | succ n => exact ⟨hn.1, hn.2.1⟩
  have close : ∀ y ∈ Y, ∀ x ∈ c, x ∉ D → G.Adj x y → x ∈ X := by
    rintro y ⟨h1, h2, h3⟩ x hx hxD hxy
    rcases h3 with h3 | ⟨x', ⟨n, hn⟩, h4⟩
    · exact ⟨0, hx, hxD, Or.inr ⟨y, h1, h2, hxy, h3⟩⟩
    · exact ⟨n + 1, hx, hxD, y, h1, h2, hxy, x', hn, h4⟩
  obtain ⟨t, ht, hm⟩ := hG ((c \ X) ∪ Y) (by
    rintro v (⟨hv, hvX⟩ | hv) w (⟨hw, hwX⟩ | hw) h
    · by_cases hvD : v ∈ D
      · have hwD : w ∉ D := fun hwD => hD v hvD w hwD h
        exact hwX ⟨0, hw, hwD, Or.inl ⟨hw, v, hv, h.symm⟩⟩
      · exact hvX ⟨0, hv, hvD, Or.inl ⟨hv, w, hw, h⟩⟩
    · by_cases hvD : v ∈ D
      · exact hD v hvD w hw.1 h
      · exact hvX (close w hw v hv hvD h)
    · by_cases hwD : w ∈ D
      · exact hD v hv.1 w hwD h
      · exact hwX (close v hv w hw hwD h.symm)
    · exact hD v hv.1 w hw.1 h)
  -- a listed set without a 1 after the change
  by_cases hmD : Misses t D
  · refine hcon t ht hmD ?_
    unfold mistakeWeight
    rw [ite_eq_left]
    by_cases hc : Misses t c
    · exact Or.inl hc
    · right
      unfold Misses at hc
      push Not at hc
      obtain ⟨x, hxt, hxc⟩ := hc
      by_cases hb : BadEnd G c x
      · exact Or.inl ⟨x, hxt, hb⟩
      · right
        have hxX : x ∈ X := by
          by_contra h
          exact hm x hxt (Or.inl ⟨hxc, h⟩)
        have out : ∀ y ∈ D, G.Adj x y → y ∈ D ∩ outside G t := fun y hy h =>
          ⟨hy, fun h' => hmD y h' hy, x, hxt, h⟩
        have hn := Nat.find_spec hxX
        have hmin := fun m => Nat.find_min hxX (m := m)
        cases hk : Nat.find hxX with
        | zero =>
          rw [hk] at hn
          obtain ⟨y, h1, h2, h3, h4⟩ := hn.2.2.resolve_left hb
          exact ⟨y, out y h1 h3, h2, x, hxt, hxc, h3, Or.inl h4⟩
        | succ n =>
          rw [hk] at hn
          obtain ⟨y, h1, h2, h3, x', h4, h5⟩ := hn.2.2
          refine ⟨y, out y h1 h3, h2, x, hxt, hxc, h3, Or.inr ⟨x', (hX x' ⟨n, h4⟩).1, ?_, h5⟩⟩
          rintro rfl
          exact hmin n (by omega) h4
  · unfold Misses at hmD
    push Not at hmD
    obtain ⟨y, hyt, hyD⟩ := hmD
    by_cases hyc : y ∈ c
    · exact hm y hyt (Or.inl ⟨hyc, fun h => (hX y h).2 hyD⟩)
    · by_cases hc : Misses t c
      · exact hm y hyt (Or.inr ⟨hyD, hyc, Or.inl ⟨t, ht, hyt, hc⟩⟩)
      · unfold Misses at hc
        push Not at hc
        obtain ⟨x, hxt, hxc⟩ := hc
        by_cases hxX : x ∈ X
        · have hxy : G.Adj x y := hT t ht x hxt y hyt (by rintro rfl; exact hyc hxc)
          exact hm y hyt (Or.inr ⟨hyD, hyc, Or.inr ⟨x, hxX, hxy⟩⟩)
        · exact hm x hxt (Or.inl ⟨hxc, hxX⟩)

/-! ### 5. The greedy rule -/

/-- For every key there is an independent set in which every ray left out has a neighbour with at
least the same key. -/
theorem greedy_set [Finite V] (G : SimpleGraph V) (key : V → ℝ) :
    ∃ I : Set V, Indep G I ∧ ∀ a, a ∉ I → ∃ y ∈ I, G.Adj a y ∧ key a ≤ key y := by
  have := Fintype.ofFinite V
  suffices h : ∀ (n : ℕ) (W : Finset V), W.card = n → ∃ I : Set V, I ⊆ W ∧ Indep G I ∧
      ∀ a ∈ W, a ∉ I → ∃ y ∈ I, G.Adj a y ∧ key a ≤ key y by
    obtain ⟨I, -, h1, h2⟩ := h _ Finset.univ rfl
    exact ⟨I, h1, fun a => h2 a (Finset.mem_univ a)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hW
    rcases W.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, fun v hv => hv.elim, fun a ha => by simp at ha⟩
    obtain ⟨m, hm, hmax⟩ := W.exists_max_image key hne
    let W' := W.filter fun a => a ≠ m ∧ ¬G.Adj a m
    obtain ⟨I, h1, h2, h3⟩ := ih W'.card (hW ▸ Finset.card_lt_card
      ⟨Finset.filter_subset _ _, fun h => (Finset.mem_filter.1 (h hm)).2.1 rfl⟩) W' rfl
    have h4 : ∀ v ∈ I, v ∈ W ∧ ¬G.Adj v m := fun v hv =>
      ⟨(Finset.mem_filter.1 (h1 hv)).1, (Finset.mem_filter.1 (h1 hv)).2.2⟩
    refine ⟨insert m I, ?_, ?_, fun a ha haI => ?_⟩
    · rintro v (rfl | hv)
      exacts [hm, (h4 v hv).1]
    · rintro v (rfl | hv) w (rfl | hw)
      exacts [G.loopless.irrefl _, fun h => (h4 w hw).2 h.symm, (h4 v hv).2, h2 v hv w hw]
    · by_cases h : G.Adj a m
      · exact ⟨m, Or.inl rfl, h, hmax a ha⟩
      · obtain ⟨y, hy, h5⟩ := h3 a (Finset.mem_filter.2 ⟨ha, fun e => haI (Or.inl e), h⟩)
          fun h => haI (Or.inr h)
        exact ⟨y, Or.inr hy, h5⟩

/-- **Greedy, at one direction**: for any key some listed set has, at each of its rays, a neighbour
outside with at least the same key. -/
theorem greedy [Finite V] (G : SimpleGraph V) (T : Finset (Finset V)) (hG : GraphUncolourable G T)
    (key : V → ℝ) : ∃ t ∈ T, ∀ a ∈ t, ∃ y, y ∉ t ∧ G.Adj a y ∧ key a ≤ key y := by
  obtain ⟨I, h1, h2⟩ := greedy_set G key
  obtain ⟨t, ht, hm⟩ := hG I h1
  refine ⟨t, ht, fun a ha => ?_⟩
  obtain ⟨y, hy, h3⟩ := h2 a (hm a ha)
  exact ⟨y, fun h => hm y h hy, h3⟩

/-- **The greedy rule, averaged** over any probability space with measurable keys. -/
theorem greedy_rule [Finite V] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : SimpleGraph V) (T : Finset (Finset V))
    (hG : GraphUncolourable G T) (key : V → Ω → ℝ) :
    1 ≤ ∑ t ∈ T, μ {p | ∀ a ∈ t, ∃ y, y ∉ t ∧ G.Adj a y ∧ key a p ≤ key y p} := by
  calc (1 : ENNReal) = μ Set.univ := (measure_univ).symm
    _ ≤ μ (⋃ t ∈ T, {p | ∀ a ∈ t, ∃ y, y ∉ t ∧ G.Adj a y ∧ key a p ≤ key y p}) :=
      measure_mono fun p _ => by
        obtain ⟨t, ht, h⟩ := greedy G T hG (key · p)
        exact Set.mem_iUnion₂.2 ⟨t, ht, h⟩
    _ ≤ _ := measure_biUnion_finset_le _ _

/-! ### 6. Maps between graphs -/

/-- A graph without a position excludes every graph into which it maps, in particular every graph
that contains it; rays of the smaller graph may be identified. -/
theorem excluded_hom {W : Type} {G : SimpleGraph V} {G' : SimpleGraph W} (f : G →g G')
    (h : ¬∃ x : V → E, IsPosition G x) : ¬∃ x : W → E, IsPosition G' x := fun ⟨x, hx⟩ =>
  h ⟨x ∘ f, fun _ => hx.ne_zero _, fun _ _ e => hx.orth _ _ (f.map_adj e)⟩

end Graph

end PatternRule
