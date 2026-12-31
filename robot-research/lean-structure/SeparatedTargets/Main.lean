import SeparatedTargets.Count
import SevenApart.Main

/-! # Main theorems for Kochen-Specker systems with exactly eleven bases (math-model 055e, sections 1 to 3)

All right angles and all bases of the rays `x` count.  No ray is assumed to be needed. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts Classical

namespace SeparatedTargets

variable {V : Type} [Fintype V] {x : V → E} {A B D t : Finset V} {a b u v w f g : V}

/-- The assumptions of the text: a finite set of rays without a colouring, exactly eleven bases, every ray in a base. -/
structure Eleven (x : V → E) : Prop where
  ks : IsKS x
  card : (bases x).card = 11
  covered : Covered (bases x)

theorem listed_of (h : IsKS x) : Listed x (bases x) := by
  refine ⟨⟨h.ne_zero, h.not_parallel⟩, fun t ht => mem_bases.1 ht, fun c hc => ?_⟩
  obtain ⟨p, q, r, h1, h2, h3, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable c (indep_iff.1 hc.indep)
  obtain ⟨z, hz, hzc⟩ := hc.meets {p, q, r} (mem_bases.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨h1, o1⟩, ⟨h2, o2⟩, ⟨h3, o3⟩⟩))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  exacts [n1 hzc, n2 hzc, n3 hzc]

namespace Eleven
variable (h : Eleven x)
include h

theorem listed : Listed x (bases x) := listed_of h.ks

/-- The definition of a source, in the words of the text. -/
theorem source_iff : Source x (bases x) A a v ↔
    A ∈ bases x ∧ a ∈ A ∧ mult (bases x) a = 1 ∧ deg x a = 3 ∧ (orthGraph x).Adj a v ∧ v ∉ A := SeparatedTargets.source_iff h.listed

/-- "Private" and "centre" are all possibilities. -/
theorem private_or_centre (v : V) : mult (bases x) v = 1 ∨ mult (bases x) v = 2 := one_or_two h.listed h.covered h.card.le v

/-- **Section 1.**  `a → v`, source base `A`, any base `B` through the target.  Deleting `A` leaves colourings, and all have `v = 1`; all
neighbours of `v` are private; a different source has a different target; a mate `f` of `v` in `B` is 0 in every colouring after deleting
`A` and `B`; **if `v` is private, `f` has at least four neighbours**; if `v` is a centre, `f` has at least four neighbours *or is itself a
source* (gap in the text); if `v` has at most three neighbours it is a source that points back to `a`; if `v` is a centre it has at least six
neighbours, and no third base meets its two bases. -/
theorem section_one (s : Source x (bases x) A a v) :
    ForcesOne (orthGraph x) ((bases x).erase A) v ∧
    (∀ w, (orthGraph x).Adj v w → mult (bases x) w = 1) ∧
    (∀ B b, Source x (bases x) B b v → a = b) ∧
    (∀ B ∈ bases x, v ∈ B → ∀ f ∈ B, f ≠ v →
      (∀ c, Colours (orthGraph x) (((bases x).erase A).erase B) c → f ∉ c) ∧ (mult (bases x) v = 1 → 4 ≤ deg x f) ∧
      (4 ≤ deg x f ∨ mult (bases x) v = 2 ∧ ∃ g, Source x (bases x) B f g)) ∧
    (deg x v ≤ 3 → ∃ B, Source x (bases x) B v a) ∧
    (mult (bases x) v = 2 → 6 ≤ deg x v ∧ ∀ t ∈ bases x, v ∈ t → ∀ u ∈ t, u ≠ v → ∀ r ∈ bases x, u ∈ r → r = t) := by
  have hL := h.listed
  have hT := h.card.le
  refine ⟨forcesOne hL hT s, fun w hw => ?_, fun B b s' => targets_distinct hL hT s s', fun B hB hv f hf hfv =>
    ⟨fun c hc => mate_never hL s hB hv hf hfv hc, fun h1 => mate_deg hL hT s h1 hB hv hf hfv, mate_deg_or hL hT s hB hv hf hfv⟩, fun h3 => ?_,
    fun h2 => ⟨centre_deg hL hT s h2.ge, (centre_isolated hL hT s h2.ge).2⟩⟩
  · have := target_private hL hT s hw; have := h.private_or_centre w; omega
  · obtain ⟨B, hB, hv⟩ := h.covered v
    exact ⟨B, cubic_points_back hL hT s hB hv h3⟩

/-- **Section 2.**  Two different sources.  Their targets are in no common base.  If the source bases are different: a common neighbour of
the targets is one of the two sources, a mate of the other target, which is a centre (the text: no common neighbour); none at all if both
targets are private.  If moreover the sources are not adjacent: after deleting both source bases the targets are never both 0, and each can
be 1 with the other 0. -/
theorem section_two (s : Source x (bases x) A a v) (s' : Source x (bases x) D b w) (hab : a ≠ b) :
    (∀ t ∈ bases x, ¬(v ∈ t ∧ w ∈ t)) ∧
    (A ≠ D → ∀ u, (orthGraph x).Adj v u → (orthGraph x).Adj w u →
      (u = a ∧ w ∈ A ∧ mult (bases x) w = 2) ∨ (u = b ∧ v ∈ D ∧ mult (bases x) v = 2)) ∧
    (A ≠ D → mult (bases x) v = 1 → mult (bases x) w = 1 → ∀ u, ¬((orthGraph x).Adj v u ∧ (orthGraph x).Adj w u)) ∧
    (¬(orthGraph x).Adj a b → ¬Occurs (orthGraph x) (((bases x).erase A).erase D) v w false false ∧
      Occurs (orthGraph x) (((bases x).erase A).erase D) v w true false ∧ Occurs (orthGraph x) (((bases x).erase A).erase D) v w false true) := by
  have hL := h.listed
  have hT := h.card.le
  have hC := h.covered
  refine ⟨fun t ht k => no_common_base hL hC hT s s' hab ht k.1 k.2, fun hAD u k1 k2 => common_neighbour hL hC hT s s' hAD k1 k2,
    fun hAD h1 h2 u k => ?_, fun hn => two_targets hL hT s s' hab hn⟩
  rcases common_neighbour hL hC hT s s' hAD k.1 k.2 with k | k <;> omega

/-- **Three pairwise nonadjacent sources have targets outside any common plane** (they are then in three different bases, `bases_inj`). -/
theorem three_sources {C : Finset V} {z r : V} (s₁ : Source x (bases x) A a v) (s₂ : Source x (bases x) B b w) (s₃ : Source x (bases x) C z r)
    (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z) (n₁ : ¬(orthGraph x).Adj a b) (n₂ : ¬(orthGraph x).Adj a z) (n₃ : ¬(orthGraph x).Adj b z)
    {n : E} (h0 : n ≠ 0) : ¬(⟪n, x v⟫_ℝ = 0 ∧ ⟪n, x w⟫_ℝ = 0 ∧ ⟪n, x r⟫_ℝ = 0) := by
  rintro ⟨o1, o2, o3⟩
  have irr := (orthGraph x).loopless.irrefl
  have := plane_general h.listed (S := {a, b, z}) (A := fun y => if y = a then A else if y = b then B else C)
    (τ := fun y => if y = a then v else if y = b then w else r) (n := n) (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · simpa using s₁
      · simpa [ab.symm] using s₂
      · simpa [az.symm, bz.symm] using s₃) (by
      intro p hp q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      exacts [irr _, n₁, n₂, fun k => n₁ k.symm, irr _, n₃, fun k => n₂ k.symm, fun k => n₃ k.symm, irr _]) h0 (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · simpa using o1
      · simpa [ab.symm] using o2
      · simpa [az.symm, bz.symm] using o3)
  rw [Finset.card_eq_three.2 ⟨a, b, z, ab, az, bz, rfl⟩, h.card] at this
  omega

/-- **The quantitative form**, `k = 3, 4, 5, 6` pairwise nonadjacent sources: every direction `p` has a target at squared cosine more than
1/3200 (from 027d, a hypothesis), 1/33, 1/20, 37/400 (from the finished library `SevenApart`). -/
theorem quantitative {S : Finset V} {A : V → Finset V} {τ : V → V} (hs : ∀ a ∈ S, Source x (bases x) (A a) a (τ a))
    (hn : ∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) {p : E} (h0 : p ≠ 0) :
    (SevenApart.Margin 8 (1 / 3200) → S.card = 3 → ∃ a ∈ S, 1 / 3200 < ThreeSquares.cosSq p (x (τ a))) ∧
    (S.card = 4 → ∃ a ∈ S, 1 / 33 < ThreeSquares.cosSq p (x (τ a))) ∧ (S.card = 5 → ∃ a ∈ S, 1 / 20 < ThreeSquares.cosSq p (x (τ a))) ∧
    (S.card = 6 → ∃ a ∈ S, 37 / 400 < ThreeSquares.cosSq p (x (τ a))) := by
  have k := h.card
  exact ⟨fun hm e => margin_general hm h.listed hs hn (by omega) h0, fun e => margin_general SevenApart.margin_seven h.listed hs hn (by omega) h0,
    fun e => margin_general SevenApart.margin_six h.listed hs hn (by omega) h0,
    fun e => margin_general SevenApart.margin_five h.listed hs hn (by omega) h0⟩

/-! ### Section 3: at most `N` rays (30 in the text), with 055d as the only hypothesis -/

theorem atMostTwo {N : ℕ} (h55 : ThreeForced N) (hN : Fintype.card V ≤ N) : AtMostTwo x (bases x) :=
  atMostTwo_of h.listed (h55 V x h.ks hN h.card h.covered)

/-- **Section 3, the three inequalities**, with the correction `e` = number of sources that are mates of a centre target. -/
theorem counts {N : ℕ} (h55 : ThreeForced N) (hN : Fintype.card V ≤ N) :
    numSources x (bases x) ≤ numLoose (bases x) + numCentreTargets x (bases x) ∧
    2 * numSources x (bases x) + numCentreTargets x (bases x) ≤
      11 + numDouble x (bases x) + 2 * numMutual x (bases x) + numExceptional x (bases x) ∧
    4 * numSources x (bases x) + 2 * numCentreTargets x (bases x) ≤
      numPrivate (bases x) + numDouble x (bases x) + 2 * numMutual x (bases x) + numExceptional x (bases x) := by
  have h2 := h.atMostTwo h55 hN
  have k := count_two h.listed h.covered h.card.le h2
  rw [h.card] at k
  exact ⟨count_one h.listed h.covered h.card.le, k, count_three h.listed h.covered h.card.le h2⟩

/-- **The inequalities exactly as in the text**, if no source is a mate of a centre target; in particular if no target is a centre. -/
theorem counts_text {N : ℕ} (h55 : ThreeForced N) (hN : Fintype.card V ≤ N)
    (he : numExceptional x (bases x) = 0 ∨ numCentreTargets x (bases x) = 0) :
    (numSources x (bases x) : ℤ) - numCentreTargets x (bases x) ≤ numLoose (bases x) ∧
    2 * (numSources x (bases x) : ℤ) - numDouble x (bases x) + numCentreTargets x (bases x) - 2 * numMutual x (bases x) ≤ 11 ∧
    4 * (numSources x (bases x) : ℤ) + 2 * numCentreTargets x (bases x) - 2 * numMutual x (bases x) - numDouble x (bases x) ≤
      numPrivate (bases x) := by
  obtain ⟨k1, k2, k3⟩ := h.counts h55 hN
  have := he.elim id no_exceptional
  omega

/-- **Section 3, paths**: the graph on the targets consists of paths on at most four vertices. -/
theorem paths {N : ℕ} (h55 : ThreeForced N) (hN : Fintype.card V ≤ N) :
    (targetGraph x (bases x)).IsAcyclic ∧
    (∀ v p q r, (targetGraph x (bases x)).Adj v p → (targetGraph x (bases x)).Adj v q → (targetGraph x (bases x)).Adj v r →
      p = q ∨ p = r ∨ q = r) ∧
    ∀ v w (p : (targetGraph x (bases x)).Walk v w), p.IsPath → p.length ≤ 3 :=
  targets_paths h.listed h.covered h.card.le (h.atMostTwo h55 hN)

/-- A mutual pair is a component of the graph on the targets.  (No hypothesis.) -/
theorem mutual_pair (s : Source x (bases x) A a v) (s' : Source x (bases x) B v a) (hw : IsTarget x (bases x) w) :
    ((orthGraph x).Adj a w → w = v) ∧ ((orthGraph x).Adj v w → w = a) :=
  ⟨mutual_isolated h.listed h.card.le s s' hw, mutual_isolated h.listed h.card.le s' s hw⟩

/-- Alternation on a path of three targets.  (No hypothesis: 055d is not needed here.) -/
theorem alternation {p₁ p₂ p₃ : V} (t₁ : IsTarget x (bases x) p₁) (t₂ : IsTarget x (bases x) p₂) (t₃ : IsTarget x (bases x) p₃)
    (e₁ : (orthGraph x).Adj p₁ p₂) (e₂ : (orthGraph x).Adj p₂ p₃) (n₁₃ : p₁ ≠ p₃) :
    ∃ A D a₁ a₂ a₃, A ≠ D ∧ Source x (bases x) A a₁ p₁ ∧ Source x (bases x) D a₂ p₂ ∧ Source x (bases x) A a₃ p₃ ∧
      (∀ c, Colours (orthGraph x) (((bases x).erase A).erase D) c → (p₁ ∈ c ↔ p₂ ∉ c) ∧ (p₂ ∈ c ↔ p₃ ∉ c)) ∧
      (∃ c, Colours (orthGraph x) (((bases x).erase A).erase D) c ∧ p₁ ∈ c) ∧
      ∃ c, Colours (orthGraph x) (((bases x).erase A).erase D) c ∧ p₂ ∈ c :=
  path_alternates h.listed h.covered h.card.le t₁ t₂ t₃ e₁ e₂ n₁₃

end Eleven

end SeparatedTargets
