import Smallest.Reduction

/-!
# `SmallestSystem n`: the object the search looks for, and the rules that hold for it (V19)

`SmallestSystem n V G x`: `G` is the full orthogonality graph of the `n` rays `x`, without
colouring, every ray needed.  `exists_smallestSystem`: such an object exists as soon as a
Kochen-Specker system with `n` rays exists and none with fewer.  Then the properties and rules
the solver uses, each for this one object.  `K` is a partial graph (pairs known so far).
-/

open scoped InnerProductSpace
open Classical

namespace TriangleRules

variable {V : Type}

/-! ### The full graph of a system -/

theorem IsKS.embedding {x : V → E} (h : IsKS x) : IsEmbedding (orthGraph x) x :=
  ⟨h.ne_zero, h.not_parallel, fun _ _ a => a.2⟩

theorem orthGraph_full (x : V → E) : Full (orthGraph x) x := fun _ _ hu ho => ⟨hu.symm, ho⟩

theorem IsKS.uncol [Fintype V] {x : V → E} (h : IsKS x) :
    GraphUncolourable (orthGraph x) ((orthGraph x).cliqueFinset 3) := by
  intro c hc
  obtain ⟨u, v, w, uv, uw, vw, ouv, ouw, ovw, hu, hv, hw⟩ :=
    h.uncolourable c (fun v hv w hw hne ho => hc v hv w hw ⟨hne, ho⟩)
  refine ⟨{u, v, w}, tri_of_adj ⟨uv, ouv⟩ ⟨uw, ouw⟩ ⟨vw, ovw⟩, ?_⟩
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

/-- **Every ray of a smallest system is needed**: the other rays are a smaller set of rays, so
they have a colouring. -/
theorem IsSmallestKS.needed [Fintype V] {x : V → E} (h : IsSmallestKS x) (q : V) :
    Needed (orthGraph x) q := by
  have hlt : Fintype.card {v : V // v ≠ q} < Fintype.card V :=
    Fintype.card_subtype_lt (p := fun v => v ≠ q) (x := q) (fun e => e rfl)
  have hnot : ¬IsKS (fun v : {v : V // v ≠ q} => x v.1) :=
    fun hk => h.least _ hlt ⟨_, inferInstance, _, rfl, hk⟩
  by_contra hN
  apply hnot
  refine ⟨fun v => h.ks.ne_zero v.1,
    fun v w hvw => h.ks.not_parallel v.1 w.1 (fun e => hvw (Subtype.ext e)), ?_⟩
  intro c hc
  by_contra hno
  apply hN
  refine ⟨Subtype.val '' c, ?_, ?_, ?_⟩
  · rintro ⟨⟨v, hv⟩, -, e⟩
    exact hv e
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ ⟨hne, ho⟩
    exact hc v hv w hw (fun e => hne (congrArg Subtype.val e)) ho
  · intro t ht hq
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at ht
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    by_contra hnone
    apply hno
    have hm : ∀ (v : V) (hv : v ≠ q), v ∈ ({a, b, d} : Finset V) → (⟨v, hv⟩ : {v : V // v ≠ q}) ∉ c :=
      fun v hv hvt hvc => hnone ⟨v, hvt, ⟨⟨v, hv⟩, hvc, rfl⟩⟩
    exact ⟨⟨a, fun e => hq.1 e.symm⟩, ⟨b, fun e => hq.2.1 e.symm⟩, ⟨d, fun e => hq.2.2 e.symm⟩,
      fun e => hab.1 (congrArg Subtype.val e), fun e => had.1 (congrArg Subtype.val e),
      fun e => hbd.1 (congrArg Subtype.val e), hab.2, had.2, hbd.2,
      hm a _ (by simp), hm b _ (by simp), hm d _ (by simp)⟩

theorem IsSmallestKS.critical [Fintype V] {x : V → E} (h : IsSmallestKS x) :
    Critical (orthGraph x) := ⟨h.ks.uncol, h.needed⟩

/-! ### The structure -/

/-- **The object of the search**: `n` rays `x` with graph `G`; `G` contains exactly the orthogonal
pairs (`emb`, `full`), has no colouring when its bases are all its triangles, and every ray is
needed (`critical`). -/
structure SmallestSystem (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) (x : V → E) : Prop where
  card : Fintype.card V = n
  emb : IsEmbedding G x
  full : Full G x
  critical : Critical G

theorem IsSmallestKS.system [Fintype V] {x : V → E} (h : IsSmallestKS x) :
    SmallestSystem (Fintype.card V) V (orthGraph x) x :=
  ⟨rfl, h.ks.embedding, orthGraph_full x, h.critical⟩

/-- **The reduction.**  A Kochen-Specker system with `n` rays exists and none with fewer ⟹ a
`SmallestSystem n` exists. -/
theorem exists_smallestSystem {n : ℕ} (h : HasKS n) (hmin : ∀ m, m < n → ¬HasKS m) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x : V → E), SmallestSystem n V G x := by
  obtain ⟨W, inst, y, hc, hy⟩ := h
  subst hc
  exact ⟨W, inst, orthGraph y, y, IsSmallestKS.system ⟨hy, hmin⟩⟩

/-- A Kochen-Specker system with `m` rays ⟹ a `SmallestSystem n` for some `n ≤ m`. -/
theorem exists_smallestSystem_le {m : ℕ} (h : HasKS m) :
    ∃ n, n ≤ m ∧ ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x : V → E),
      SmallestSystem n V G x :=
  ⟨Nat.find ⟨m, h⟩, Nat.find_min' _ h,
    exists_smallestSystem (Nat.find_spec ⟨m, h⟩) (fun _ hk => Nat.find_min ⟨m, h⟩ hk)⟩

/-- **How a search gives a bound**: no `SmallestSystem n` for any `n ≤ N` ⟹ no Kochen-Specker
system with at most `N` rays. -/
theorem no_ks_of_no_smallestSystem {N : ℕ}
    (h : ∀ n, n ≤ N → ¬∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x : V → E),
      SmallestSystem n V G x) : ∀ m, m ≤ N → ¬HasKS m := by
  intro m hm hk
  obtain ⟨n, hn, hs⟩ := exists_smallestSystem_le hk
  exact h n (hn.trans hm) hs

/-- One order at a time: no system below `n`, no `SmallestSystem n` ⟹ no system with `n` rays. -/
theorem no_ks_step {n : ℕ} (hmin : ∀ m, m < n → ¬HasKS m)
    (h : ¬∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x : V → E), SmallestSystem n V G x) :
    ¬HasKS n := fun hk => h (exists_smallestSystem hk hmin)

/-! ### Properties of a `SmallestSystem` -/

namespace SmallestSystem

variable [Fintype V] {n : ℕ} {G : SimpleGraph V} {x : V → E}

/-- Joined ⟺ different and orthogonal. -/
theorem adj_iff (S : SmallestSystem n V G x) {v w : V} :
    G.Adj v w ↔ v ≠ w ∧ ⟪x v, x w⟫_ℝ = 0 :=
  ⟨fun h => ⟨h.ne, S.emb.orth v w h⟩, fun h => S.full v w h.1.symm h.2⟩

/-- The bases (triangles of `G`) are exactly the orthogonal triples of rays. -/
theorem triangle_iff (S : SmallestSystem n V G x) {t : Finset V} :
    t ∈ G.cliqueFinset 3 ↔ ∃ a b d, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ ⟪x a, x b⟫_ℝ = 0 ∧
      ⟪x a, x d⟫_ℝ = 0 ∧ ⟪x b, x d⟫_ℝ = 0 ∧ t = {a, b, d} := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff]
  constructor
  · rintro ⟨a, b, d, hab, had, hbd, rfl⟩
    exact ⟨a, b, d, hab.ne, had.ne, hbd.ne, S.emb.orth _ _ hab, S.emb.orth _ _ had,
      S.emb.orth _ _ hbd, rfl⟩
  · rintro ⟨a, b, d, hab, had, hbd, oab, oad, obd, rfl⟩
    exact ⟨a, b, d, S.adj_iff.2 ⟨hab, oab⟩, S.adj_iff.2 ⟨had, oad⟩, S.adj_iff.2 ⟨hbd, obd⟩, rfl⟩

/-- No colouring. -/
theorem uncol (S : SmallestSystem n V G x) : GraphUncolourable G (G.cliqueFinset 3) :=
  S.critical.uncol

/-- Every ray is needed. -/
theorem needed (S : SmallestSystem n V G x) (q : V) : Needed G q := S.critical.needed q

/-- Every ray is in a base. -/
theorem in_base (S : SmallestSystem n V G x) (q : V) : ∃ a b, G.Adj q a ∧ G.Adj q b ∧ G.Adj a b :=
  S.critical.in_triangle q

/-- Every ray is orthogonal to at least three others. -/
theorem three_le_degree (S : SmallestSystem n V G x) (q : V) : 3 ≤ G.degree q :=
  S.critical.three_le_degree q

/-- A ray in a base `{q, a, b}` is orthogonal to a ray other than `a`, `b`; if that is its only
base, this is a partner. -/
theorem third (S : SmallestSystem n V G x) {q a b : V} (qa : G.Adj q a) (qb : G.Adj q b)
    (ab : G.Adj a b) : ∃ y, G.Adj q y ∧ y ≠ a ∧ y ≠ b := S.critical.third qa qb ab

/-- **The clause for loose rays**: a ray in exactly one base has a partner. -/
theorem loose_partner (S : SmallestSystem n V G x) {q : V} (hq : Loose G q) :
    ∃ y, Partner G q y := by
  obtain ⟨a, b, qa, qb, ab⟩ := S.in_base q
  obtain ⟨y, qy, ya, yb⟩ := S.third qa qb ab
  refine ⟨y, qy, ?_⟩
  rintro ⟨z, qz, yz⟩
  obtain ⟨t0, -, huniq⟩ := hq
  have e1 := huniq {q, a, b} ⟨tri_of_adj qa qb ab, by simp⟩
  have e2 := huniq {q, y, z} ⟨tri_of_adj qy qz yz, by simp⟩
  have hy : y ∈ ({q, a, b} : Finset V) := by rw [e1, ← e2]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with e | e | e
  · exact qy.ne e.symm
  · exact ya e
  · exact yb e

/-- No square: a closed path `p, a, b, q` of joined rays has `p = b` or `a = q`. -/
theorem no_square (S : SmallestSystem n V G x) {p a b q : V} (pa : G.Adj p a) (ab : G.Adj a b)
    (bq : G.Adj b q) (qp : G.Adj q p) : p = b ∨ a = q := by
  by_contra hne
  rw [not_or] at hne
  rcases TriangleRules.no_square (S.emb.ne_zero p) (S.emb.ne_zero a) (S.emb.orth _ _ pa)
    (S.emb.orth _ _ ab) (S.emb.orth _ _ bq) (S.emb.orth _ _ qp) with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact S.emb.not_parallel p b hne.1 r hr
  · exact S.emb.not_parallel a q hne.2 r hr

/-- Two different rays have at most one common neighbour. -/
theorem common_neighbour_unique (S : SmallestSystem n V G x) {p b a q : V} (hpb : p ≠ b)
    (pa : G.Adj p a) (ba : G.Adj b a) (pq : G.Adj p q) (bq : G.Adj b q) : a = q :=
  (S.no_square pa ba.symm bq pq.symm).resolve_left hpb

/-- **Theorem M** (option `-mc`, sets of size 1). -/
theorem theoremM (S : SmallestSystem n V G x) {a p q : V} (ap : G.Adj a p) (aq : G.Adj a q)
    (pq : G.Adj p q)
    (hl : ∀ w z, G.Adj a w → G.Adj a z → G.Adj w z → w ≠ p → Loose G w) :
    ∃ y, Partner G a y := TriangleRules.theoremM S.critical ap aq pq hl

/-! ### The rules, for the full graph `G` and read off a partial graph `K` -/

/-- **Rule 1**: at least four bases without a neighbour of `r`. -/
theorem rule1 (S : SmallestSystem n V G x) (r : V) :
    4 ≤ {t ∈ G.cliqueFinset 3 | ∀ v ∈ t, ¬G.Adj r v}.card :=
  TriangleRules.rule1 G x S.emb S.uncol r

/-- **Rule 1 on a partial graph** `K ≤ G`. -/
theorem rule1K (S : SmallestSystem n V G x) {K : SimpleGraph V} (hK : ∀ v w, K.Adj v w → G.Adj v w)
    (r : V) : 4 ≤ {t ∈ G.cliqueFinset 3 | ∀ v ∈ t, ¬K.Adj r v}.card := by
  refine (S.rule1 r).trans (Finset.card_le_card ?_)
  intro t ht
  simp only [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, fun v hv hk => ht.2 v hv (hK _ _ hk)⟩

/-- **Rule 2**: an added pair `r u` (no common neighbour): four bases without a neighbour of `r`
or `u`. -/
theorem rule2 (S : SmallestSystem n V G x) {r u : V} (ru : G.Adj r u)
    (hno : ¬∃ w, G.Adj r w ∧ G.Adj u w) :
    4 ≤ {t ∈ G.cliqueFinset 3 | ∀ v ∈ t, ¬G.Adj r v ∧ ¬G.Adj u v}.card :=
  TriangleRules.rule2 G x S.emb S.uncol r u ru hno

/-- **Rule 2 on a partial graph** `K ≤ G`. -/
theorem rule2K (S : SmallestSystem n V G x) {K : SimpleGraph V} (hK : ∀ v w, K.Adj v w → G.Adj v w)
    {r u : V} (ru : G.Adj r u) (hno : ¬∃ w, G.Adj r w ∧ G.Adj u w) :
    4 ≤ {t ∈ G.cliqueFinset 3 | ∀ v ∈ t, ¬K.Adj r v ∧ ¬K.Adj u v}.card := by
  refine (S.rule2 ru hno).trans (Finset.card_le_card ?_)
  intro t ht
  simp only [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, fun v hv => ⟨fun hk => (ht.2 v hv).1 (hK _ _ hk), fun hk => (ht.2 v hv).2 (hK _ _ hk)⟩⟩

/-- **Rule V**: `v ≠ w`; four bases avoid `v`, `w` and the neighbours of `v`, or `w` is joined to
a mate `z` of `v`. -/
theorem ruleV (S : SmallestSystem n V G x) {v w : V} (hvw : v ≠ w) :
    4 ≤ {t ∈ G.cliqueFinset 3 | ∀ u ∈ t, u ≠ v ∧ u ≠ w ∧ ¬G.Adj v u}.card ∨
    ∃ z q, G.Adj v z ∧ G.Adj v q ∧ G.Adj z q ∧ G.Adj w z :=
  TriangleRules.ruleVFull G x S.emb (fun a b hab ho => S.full a b hab.symm ho) S.uncol v w hvw

/-- **Rule V on a partial graph** `K ≤ G`: the count uses the pairs of `K`, the conclusion is a
pair of `G` (a clause over the pairs `w z`, `z` a mate of `v`). -/
theorem ruleVK (S : SmallestSystem n V G x) {K : SimpleGraph V} (hK : ∀ v w, K.Adj v w → G.Adj v w)
    {v w : V} (hvw : v ≠ w) :
    4 ≤ {t ∈ G.cliqueFinset 3 | ∀ u ∈ t, u ≠ v ∧ u ≠ w ∧ ¬K.Adj v u}.card ∨
    ∃ z q, G.Adj v z ∧ G.Adj v q ∧ G.Adj z q ∧ G.Adj w z := by
  rcases S.ruleV hvw with h | h
  · refine Or.inl (h.trans (Finset.card_le_card ?_))
    intro t ht
    simp only [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, fun u hu => ⟨(ht.2 u hu).1, (ht.2 u hu).2.1, fun hk => (ht.2 u hu).2.2 (hK _ _ hk)⟩⟩
  · exact Or.inr h

/-- **Rule W** as proved for any graph (for the full graph it says no more than rule V and
rule 2 together). -/
theorem ruleW (S : SmallestSystem n V G x) {v w : V} (hvw : v ≠ w) :
    4 ≤ {t ∈ G.cliqueFinset 3 | ∀ u ∈ t, u ≠ v ∧ u ≠ w ∧ ¬G.Adj v u}.card ∨
    ∃ z q, G.Adj v z ∧ G.Adj v q ∧ G.Adj z q ∧ ⟪x w, x z⟫_ℝ = 0 ∧
      (G.Adj z w ∨ ((¬∃ a b, G.Adj z a ∧ G.Adj a b ∧ G.Adj b w) ∧
        4 ≤ {t ∈ G.cliqueFinset 3 | ∀ u ∈ t, u ≠ z ∧ u ≠ w ∧ ¬G.Adj z u ∧ ¬G.Adj w u}.card)) :=
  TriangleRules.ruleW G x S.emb S.uncol v w hvw

/-- **Rule B** for a base `{p, q, r}`. -/
theorem ruleB (S : SmallestSystem n V G x) {p q r : V} (pq : G.Adj p q) (pr : G.Adj p r)
    (qr : G.Adj q r) :
    (side G p q r = ∅ → 4 ≤ (away G p q r).card) ∧
    ((side G p q r).Subsingleton → 2 ≤ (away G p q r).card) ∧
    ((side G p q r).Subsingleton → (side G q p r).Subsingleton → 3 ≤ (away G p q r).card) :=
  ruleBCount G x S.emb S.full S.uncol p q r pq pr qr

/-- **Rule B on a partial graph** `K ≤ G`. -/
theorem ruleBK (S : SmallestSystem n V G x) {K : SimpleGraph V} (hK : ∀ v w, K.Adj v w → G.Adj v w)
    {p q r : V} (pq : G.Adj p q) (pr : G.Adj p r) (qr : G.Adj q r) :
    (sideK G K p q r = ∅ → 4 ≤ (awayK G K p q r).card) ∧
    ((sideK G K p q r).Subsingleton → 2 ≤ (awayK G K p q r).card) ∧
    ((sideK G K p q r).Subsingleton → (sideK G K q p r).Subsingleton →
      3 ≤ (awayK G K p q r).card) :=
  ruleBPartial G K x S.emb S.full S.uncol hK p q r pq pr qr

end SmallestSystem

end TriangleRules
