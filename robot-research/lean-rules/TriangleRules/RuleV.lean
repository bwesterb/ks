import TriangleRules.FrameGraph

/-!
# Rule V and rule W

`v ≠ w` rays.  Frame: `x v`, `x v × x w`, and the third direction.  All neighbours of `v` lie in
the first coordinate plane, `w` in the second, `v` in the second and third.  So either four
triples avoid `v`, `w` and the neighbours of `v`, or the frame is a triple through `v`, and then
its member `z` on the line of `x v × x w` is a mate of `v` whose vector is orthogonal to `x w`.

Rule V stops there (and with all orthogonal pairs in the graph: `z` is joined to `w`).
Rule W goes on for a graph with pairs left out: `z` and `w` are in a common triple, or (rule 2 for
the orthogonal vectors `x z`, `x w`) four triples avoid `z`, `w` and their neighbours, and no path
`z - a - b - w` of orthogonal pairs exists (square).

Neither rule needs "`v`, `w` not joined".
-/

open scoped InnerProductSpace

namespace TriangleRules

/-! ### Statements -/

open Classical in
/-- **Rule V, listed triples, partial graph `K`** (`ruleVListed`).  `G`: the pairs used to forbid
colourings; `K`: pairs known to be orthogonal; `T`: listed triples. -/
def RuleVListed : Prop :=
  ∀ {V : Type} (G K : SimpleGraph V) (T : Finset (Finset V)) (x : V → E),
    IsEmbedding G x → (∀ v w, K.Adj v w → ⟪x v, x w⟫_ℝ = 0) → Realizes x T →
    GraphUncolourable G T → ∀ v w, v ≠ w →
    4 ≤ {t ∈ T | ∀ u ∈ t, u ≠ v ∧ u ≠ w ∧ ¬K.Adj v u}.card ∨
    ∃ t ∈ T, v ∈ t ∧ ∃ z ∈ t, z ≠ v ∧ ⟪x w, x z⟫_ℝ = 0

open Classical in
/-- **Rule V** (`ruleV`), graph with pairs left out, triples = triangles of `G`: fewer than four
triangles avoid `v`, `w` and the neighbours of `v` ⟹ the vector of `w` is orthogonal to that of a
mate `z` of `v`. -/
def RuleV : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E),
    IsEmbedding G x → GraphUncolourable G (G.cliqueFinset 3) → ∀ v w, v ≠ w →
    4 ≤ {t ∈ G.cliqueFinset 3 | ∀ u ∈ t, u ≠ v ∧ u ≠ w ∧ ¬G.Adj v u}.card ∨
    ∃ z q, G.Adj v z ∧ G.Adj v q ∧ G.Adj z q ∧ ⟪x w, x z⟫_ℝ = 0

open Classical in
/-- **Rule V, full graph** (`ruleVFull`): `G` contains all orthogonal pairs ⟹ `w` is joined to a
mate of `v`. -/
def RuleVFull : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E),
    IsEmbedding G x → (∀ a b, a ≠ b → ⟪x a, x b⟫_ℝ = 0 → G.Adj a b) →
    GraphUncolourable G (G.cliqueFinset 3) → ∀ v w, v ≠ w →
    4 ≤ {t ∈ G.cliqueFinset 3 | ∀ u ∈ t, u ≠ v ∧ u ≠ w ∧ ¬G.Adj v u}.card ∨
    ∃ z q, G.Adj v z ∧ G.Adj v q ∧ G.Adj z q ∧ G.Adj w z

open Classical in
/-- **Rule W, listed triples, partial graph `K`** (`ruleWListed`). -/
def RuleWListed : Prop :=
  ∀ {V : Type} (G K : SimpleGraph V) (T : Finset (Finset V)) (x : V → E),
    IsEmbedding G x → (∀ v w, K.Adj v w → ⟪x v, x w⟫_ℝ = 0) → Realizes x T →
    GraphUncolourable G T → ∀ v w, v ≠ w →
    4 ≤ {t ∈ T | ∀ u ∈ t, u ≠ v ∧ u ≠ w ∧ ¬K.Adj v u}.card ∨
    ∃ t ∈ T, v ∈ t ∧ ∃ z ∈ t, z ≠ v ∧ z ≠ w ∧ ⟪x w, x z⟫_ℝ = 0 ∧
      (¬∃ a b, a ≠ w ∧ b ≠ z ∧ K.Adj z a ∧ K.Adj a b ∧ K.Adj b w) ∧
      ((∃ t' ∈ T, z ∈ t' ∧ w ∈ t') ∨
        4 ≤ {t ∈ T | ∀ u ∈ t, u ≠ z ∧ u ≠ w ∧ ¬K.Adj z u ∧ ¬K.Adj w u}.card)

open Classical in
/-- **Rule W** (`ruleW`), graph with pairs left out, triples = triangles of `G`
(hand proof): (a) four triangles avoid `v`, `w` and the neighbours of `v`, or (b) a mate
`z` of `v` has its vector orthogonal to that of `w`, and `z`, `w` are joined, or there is no path
`z - a - b - w` and four triangles avoid `z`, `w` and their neighbours. -/
def RuleW : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E),
    IsEmbedding G x → GraphUncolourable G (G.cliqueFinset 3) → ∀ v w, v ≠ w →
    4 ≤ {t ∈ G.cliqueFinset 3 | ∀ u ∈ t, u ≠ v ∧ u ≠ w ∧ ¬G.Adj v u}.card ∨
    ∃ z q, G.Adj v z ∧ G.Adj v q ∧ G.Adj z q ∧ ⟪x w, x z⟫_ℝ = 0 ∧
      (G.Adj z w ∨ ((¬∃ a b, G.Adj z a ∧ G.Adj a b ∧ G.Adj b w) ∧
        4 ≤ {t ∈ G.cliqueFinset 3 | ∀ u ∈ t, u ≠ z ∧ u ≠ w ∧ ¬G.Adj z u ∧ ¬G.Adj w u}.card))

/-! ### Proofs -/

theorem ruleWListed : RuleWListed := by
  classical
  intro V G K T x hx hK hT hU v w hvw
  have hq : cross (x v) (x w) ≠ 0 := fun h0 => by
    obtain ⟨r, hr⟩ := parallel_of_cross (hx.ne_zero v) h0
    exact hx.not_parallel v w hvw r hr
  by_cases hex : ∃ t ∈ T, (∃ u ∈ t, ∃ r : ℝ, x u = r • x v) ∧
      ∃ z ∈ t, ∃ r : ℝ, x z = r • cross (x v) (x w)
  · right
    obtain ⟨t, ht, ⟨u, hu, r, hr⟩, ⟨z, hz, s, hs⟩⟩ := hex
    have e : v = u := by by_contra h; exact hx.not_parallel v u h r hr
    subst e
    have wz : ⟪x w, x z⟫_ℝ = 0 := by
      rw [hs, real_inner_smul_right, inner_cross_right, mul_zero]
    have zv : z ≠ v := by
      rintro rfl
      have : ⟪x z, x z⟫_ℝ = 0 := by
        nth_rewrite 2 [hs]
        rw [real_inner_smul_right, inner_cross_left, mul_zero]
      exact hx.ne_zero z (inner_self_eq_zero.1 this)
    have zw : z ≠ w := by
      rintro rfl
      exact hx.ne_zero z (inner_self_eq_zero.1 wz)
    refine ⟨t, ht, hu, z, hz, zv, zw, wz, ?_, ?_⟩
    · rintro ⟨a, b, haw, hbz, za, ab, bw⟩
      rcases no_square (hx.ne_zero z) (hx.ne_zero a) (hK z a za) (hK a b ab) (hK b w bw) wz with
        ⟨r, hr⟩ | ⟨r, hr⟩
      · exact hx.not_parallel z b (Ne.symm hbz) r hr
      · exact hx.not_parallel a w haw r hr
    · by_cases hc : ∃ t' ∈ T, z ∈ t' ∧ w ∈ t'
      · exact Or.inl hc
      · right
        refine (twoPlaneRule x T (x z) (x w) hT (hU.vector hx) (hx.ne_zero z) (hx.ne_zero w)
          (by rw [real_inner_comm]; exact wz) ?_).trans (Finset.card_le_card ?_)
        · rintro ⟨t', ht', ⟨a, ha, r, hr⟩, ⟨b, hb, s, hs⟩⟩
          have e1 : z = a := by by_contra h; exact hx.not_parallel z a h r hr
          have e2 : w = b := by by_contra h; exact hx.not_parallel w b h s hs
          subst e1 e2
          exact hc ⟨t', ht', ha, hb⟩
        · intro t' ht'
          simp only [Finset.mem_filter] at ht' ⊢
          refine ⟨ht'.1, fun u hu' => ?_⟩
          obtain ⟨h1, h2, h3⟩ := ht'.2 u hu'
          refine ⟨?_, ?_, fun ha => h1 (by rw [real_inner_comm]; exact hK z u ha),
            fun ha => h2 (by rw [real_inner_comm]; exact hK w u ha)⟩
          · rintro rfl; exact h3 1 0 (by simp)
          · rintro rfl; exact h3 0 1 (by simp)
  · left
    refine (twoPlaneRule x T (x v) (cross (x v) (x w)) hT (hU.vector hx) (hx.ne_zero v) hq
      (inner_cross_left _ _) hex).trans (Finset.card_le_card ?_)
    intro t ht
    simp only [Finset.mem_filter] at ht ⊢
    refine ⟨ht.1, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3⟩ := ht.2 u hu
    refine ⟨?_, ?_, fun ha => h1 (by rw [real_inner_comm]; exact hK v u ha)⟩
    · rintro rfl; exact h3 1 0 (by simp)
    · rintro rfl; exact h2 (inner_cross_right _ _)

theorem ruleVListed : RuleVListed := by
  classical
  intro V G K T x hx hK hT hU v w hvw
  rcases ruleWListed G K T x hx hK hT hU v w hvw with h | ⟨t, ht, hv, z, hz, zv, -, wz, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨t, ht, hv, z, hz, zv, wz⟩

/-- A third member of a triple. -/
theorem exists_third {V : Type} [DecidableEq V] {t : Finset V} (h : t.card = 3) (r u : V) :
    ∃ w ∈ t, w ≠ r ∧ w ≠ u := by
  by_contra hc
  push Not at hc
  have : t ⊆ {r, u} := fun w hw => by
    by_cases h : w = r
    · simp [h]
    · simp [hc w hw h]
  have := Finset.card_le_card this
  have := Finset.card_le_two (a := r) (b := u)
  omega

theorem ruleW : RuleW := by
  intro V _ G x hx hU v w hvw
  classical
  have key := ruleWListed G G (G.cliqueFinset 3) x hx hx.orth (realizes_triangles hx) hU v w hvw
  rcases key with h | ⟨t, ht, hv, z, hz, zv, zw, wz, hsq, h⟩
  · left; convert h
  · right
    rw [SimpleGraph.mem_cliqueFinset_iff] at ht
    obtain ⟨q, hq, qv, qz⟩ := exists_third ht.card_eq v z
    refine ⟨z, q, ht.isClique hv hz zv.symm, ht.isClique hv hq qv.symm, ht.isClique hz hq qz.symm,
      wz, ?_⟩
    by_cases hzw : G.Adj z w
    · exact Or.inl hzw
    · right
      refine ⟨?_, ?_⟩
      · rintro ⟨a, b, za, ab, bw⟩
        refine hsq ⟨a, b, ?_, ?_, za, ab, bw⟩
        · rintro rfl; exact hzw za
        · rintro rfl; exact hzw bw
      · rcases h with ⟨t', ht', hz', hw'⟩ | h
        · rw [SimpleGraph.mem_cliqueFinset_iff] at ht'
          exact absurd (ht'.isClique hz' hw' zw) hzw
        · convert h

theorem ruleV : RuleV := by
  intro V _ G x hx hU v w hvw
  rcases ruleW G x hx hU v w hvw with h | ⟨z, q, h1, h2, h3, h4, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨z, q, h1, h2, h3, h4⟩

theorem ruleVFull : RuleVFull := by
  intro V _ G x hx hfull hU v w hvw
  rcases ruleV G x hx hU v w hvw with h | ⟨z, q, h1, h2, h3, h4⟩
  · exact Or.inl h
  · refine Or.inr ⟨z, q, h1, h2, h3, hfull w z ?_ h4⟩
    rintro rfl
    exact hx.ne_zero w (inner_self_eq_zero.1 h4)

end TriangleRules
