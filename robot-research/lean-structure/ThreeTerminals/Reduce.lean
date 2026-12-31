import ThreeTerminals.Small
import ThreeTerminals.Hand

/-! # From rays to graphs: rays in no base are dropped; the sign test -/

open scoped InnerProductSpace
open TriangleRules Cutting Exchange

namespace ThreeTerminals

variable {V : Type} {x : V → E} {m : Fin 3 → V}

/-- The type depends only on the graph of right angles. -/
theorem typ_eq (x : V → E) (m : Fin 3 → V) : typ x m = graphTyp (orthGraph x) m := by
  ext s
  constructor
  · rintro ⟨c, hc, hs⟩
    exact ⟨c, fun a ha b hb h => hc.noRightAngle a ha b hb h.1 h.2, fun t ht => (hc.base t ht fun _ _ => trivial).exists, hs⟩
  · rintro ⟨c, h1, h2, hs⟩
    exact ⟨c, isColouring_of (fun _ _ => trivial) (fun a ha b hb hab e => h1 a ha b hb ⟨hab, e⟩) fun t ht _ => h2 t ht, hs⟩

theorem fullPairs_iff : FullPairs x m ↔ PairFull (typ x m) := Iff.rfl

/-- The type of a relabelled part of a graph that contains all triangles. -/
theorem graphTyp_comap {W U : Type} {G : SimpleGraph W} (f : U ↪ W) (hf : ∀ t, G.IsNClique 3 t → ∀ v ∈ t, v ∈ Set.range f)
    (k : Fin 3 → U) : graphTyp (G.comap f) k = graphTyp G (f ∘ k) := by
  classical
  ext s
  constructor
  · rintro ⟨c, h1, h2, hs⟩
    refine ⟨f '' c, ?_, ?_, fun i => by rw [hs]; exact (f.injective.mem_set_image).symm⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
      exact h1 a ha b hb h
    · intro t ht
      obtain ⟨u, rfl⟩ : ∃ u : Finset U, t = u.map f := by
        have hs : (t : Set W) ⊆ Set.range f := fun v hv => hf t ht v hv
        refine ⟨t.preimage f f.injective.injOn, ?_⟩
        ext v
        simp only [Finset.mem_map, Finset.mem_preimage]
        exact ⟨fun hv => by obtain ⟨a, rfl⟩ := hs hv; exact ⟨a, hv, rfl⟩, fun ⟨a, ha, e⟩ => e ▸ ha⟩
      obtain ⟨a, ha, hc⟩ := h2 u ⟨fun a ha b hb hab => ht.isClique (Finset.mem_coe.2 (Finset.mem_map_of_mem f ha))
        (Finset.mem_coe.2 (Finset.mem_map_of_mem f hb)) (f.injective.ne hab), by rw [← ht.card_eq, Finset.card_map]⟩
      exact ⟨f a, Finset.mem_map_of_mem _ ha, a, hc, rfl⟩
  · rintro ⟨c, h1, h2, hs⟩
    refine ⟨f ⁻¹' c, fun a ha b hb h => h1 _ ha _ hb h, fun t ht => ?_, hs⟩
    obtain ⟨a, ha, hc⟩ := h2 (t.map f) ⟨by
      intro a ha b hb hab
      obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
      obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
      exact ht.isClique ha' hb' fun e => hab (by rw [e]), by rw [Finset.card_map, ht.card_eq]⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨b, hb, hc⟩

/-- If 000 is missing, every mark lies in a base. -/
theorem marks_in_base (h : FullPairs x m) (h0 : s000 ∉ typ x m) (i : Fin 3) : ∃ t, IsBase x t ∧ m i ∈ t := by
  obtain ⟨j, k, hjk, hi, hall⟩ : ∃ j k : Fin 3, j ≠ k ∧ (j ≠ i ∧ k ≠ i) ∧ ∀ l, l ≠ i → l = j ∨ l = k := by revert i; decide
  obtain ⟨s, hs, e1, e2⟩ := h j k hjk false false
  have z : ∀ l, s000 l = false := by decide
  refine in_base h.injective h0 (z i) hs fun l hl => ?_
  rw [z]
  rcases hall l hl with rfl | rfl <;> assumption

/-- **Dropping the rays outside all bases** (section 3): the rest has the same type, the same number of bases, and every ray in a
base. -/
theorem reduce [Fintype V] (hx : IsRays x) (h : FullPairs x m) (h0 : s000 ∉ typ x m) :
    ∃ (n : ℕ) (f : Fin n ↪ V) (k : Fin 3 → Fin n), n ≤ Fintype.card V ∧ m = f ∘ k ∧ IsRays (x ∘ f) ∧
      Covered (orthGraph (x ∘ f)) ∧ typ (x ∘ f) k = typ x m ∧ (bases (x ∘ f)).card = (bases x).card := by
  classical
  let U : Set V := {v | ∃ t, IsBase x t ∧ v ∈ t}
  let e : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  let f : Fin (Fintype.card U) ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have rf : ∀ v, v ∈ U → v ∈ Set.range f := fun v hv => ⟨e.symm ⟨v, hv⟩, by simp [f]⟩
  have fU : ∀ i, f i ∈ U := fun i => (e i).2
  have g : orthGraph (x ∘ f) = (orthGraph x).comap f := by
    ext a b
    simp only [SimpleGraph.comap_adj, orthGraph_adj, Function.comp_apply, f.injective.ne_iff]
  have hf : ∀ t, (orthGraph x).IsNClique 3 t → ∀ v ∈ t, v ∈ Set.range f := fun t ht v hv => rf v ⟨t, ht, hv⟩
  have hk : ∀ i, ∃ a, f a = m i := fun i => rf _ (marks_in_base h h0 i)
  choose k hk using hk
  -- bases on both sides
  have b1 : ∀ t : Finset (Fin (Fintype.card U)), IsBase (x ∘ f) t ↔ IsBase x (t.map f) := by
    intro t
    rw [isBase_iff, isBase_iff, Finset.card_map]
    refine and_congr_right fun _ => ?_
    constructor
    · intro o a ha b hb hab
      obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
      exact o a ha' b hb' fun e => hab (by rw [e])
    · intro o a ha b hb hab
      exact o _ (Finset.mem_map_of_mem _ ha) _ (Finset.mem_map_of_mem _ hb) (f.injective.ne hab)
  have b2 : ∀ t, IsBase x t → ∃ u : Finset (Fin (Fintype.card U)), u.map f = t := by
    intro t ht
    refine ⟨t.preimage f f.injective.injOn, ?_⟩
    ext v
    simp only [Finset.mem_map, Finset.mem_preimage]
    exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hv => by obtain ⟨a, rfl⟩ := hf t ht v hv; exact ⟨a, hv, rfl⟩⟩
  refine ⟨Fintype.card U, f, k, Fintype.card_subtype_le _, funext fun i => (hk i).symm, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun i => hx.ne_zero _, fun i j hij => hx.not_parallel _ _ (f.injective.ne hij)⟩
  · intro v
    obtain ⟨t, ht, hv⟩ := fU v
    obtain ⟨u, rfl⟩ := b2 t ht
    exact ⟨u, (b1 u).2 ht, by simpa using hv⟩
  · rw [typ_eq, typ_eq, g, graphTyp_comap f hf, show f ∘ k = m from funext hk]
  · refine Finset.card_bij (fun t _ => t.map f) (fun t ht => mem_bases.2 ((b1 t).1 (mem_bases.1 ht)))
      (fun t _ u _ e => Finset.map_injective f e) fun t ht => ?_
    obtain ⟨u, rfl⟩ := b2 t (mem_bases.1 ht)
    exact ⟨u, mem_bases.2 ((b1 u).2 (mem_bases.1 ht)), rfl⟩

/-- If every ray lies in a base, there are at most three times as many rays as bases. -/
theorem card_le_bases [Fintype V] (h : Covered (orthGraph x)) : Fintype.card V ≤ 3 * (bases x).card := by
  classical
  have : (Finset.univ : Finset V) ⊆ (bases x).biUnion id := fun v _ => by
    obtain ⟨t, ht, hv⟩ := h v
    exact Finset.mem_biUnion.2 ⟨t, mem_bases.2 ht, hv⟩
  calc Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ ≤ _ := Finset.card_le_card this
    _ ≤ (bases x).card * 3 := Finset.card_biUnion_le_card_mul _ _ _ fun t ht => (isBase_iff.1 (mem_bases.1 ht)).1.le
    _ = _ := mul_comm _ _

/-! ### The sign test holds for rays -/

/-- `⟪u, v⟫ = Σ ⟪u, z⟫⟪v, z⟫ / ⟪z, z⟫` over a base. -/
theorem parseval {a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0)
    (u v : E) : ⟪u, v⟫_ℝ = ⟪u, a⟫_ℝ * ⟪v, a⟫_ℝ / ⟪a, a⟫_ℝ + ⟪u, b⟫_ℝ * ⟪v, b⟫_ℝ / ⟪b, b⟫_ℝ + ⟪u, c⟫_ℝ * ⟪v, c⟫_ℝ / ⟪c, c⟫_ℝ := by
  have A : CosineField.IsAxes ![a, b, c] := by
    constructor
    · intro i; fin_cases i <;> assumption
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | assumption
        | exact BowTies.sym0 ab
        | exact BowTies.sym0 ac
        | exact BowTies.sym0 bc
  have k : ∀ w : E, w ≠ 0 → ⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ / ⟪w, w⟫_ℝ = ⟪u, w⟫_ℝ / ‖w‖ * (⟪v, w⟫_ℝ / ‖w‖) := fun w hw => by
    rw [real_inner_self_eq_norm_sq]; have := norm_ne_zero_iff.2 hw; field_simp
  rw [A.inner u v, Fin.sum_univ_three, k a ha, k b hb, k c hc]
  rfl

theorem sign_neg (p q : ℝ) : (p ≠ 0 ∧ q ≠ 0 ∧ (decide (p < 0) ^^ decide (q < 0)) = true) ↔ p * q < 0 := by
  rw [mul_neg_iff]
  rcases lt_trichotomy p 0 with h | rfl | h
  · rcases lt_trichotomy q 0 with h' | rfl | h'
    · simp [h, h', h.ne, h'.ne, h.not_gt, h'.not_gt]
    · simp
    · simp [h, h', h.ne, h'.ne', h.not_gt, h'.not_gt]
  · simp
  · rcases lt_trichotomy q 0 with h' | rfl | h'
    · simp [h, h', h.ne', h'.ne, h.not_gt, h'.not_gt]
    · simp
    · simp [h, h', h.ne', h'.ne', h.not_gt, h'.not_gt]

theorem sign_pos (p q : ℝ) : (p ≠ 0 ∧ q ≠ 0 ∧ (decide (p < 0) ^^ decide (q < 0)) = false) ↔ 0 < p * q := by
  rw [mul_pos_iff]
  rcases lt_trichotomy p 0 with h | rfl | h
  · rcases lt_trichotomy q 0 with h' | rfl | h'
    · simp [h, h', h.ne, h'.ne, h.not_gt, h'.not_gt]
    · simp
    · simp [h, h', h.ne, h'.ne', h.not_gt, h'.not_gt]
  · simp
  · rcases lt_trichotomy q 0 with h' | rfl | h'
    · simp [h, h', h.ne', h'.ne, h.not_gt, h'.not_gt]
    · simp
    · simp [h, h', h.ne', h'.ne', h.not_gt, h'.not_gt]

theorem sign_one (p : ℝ) : (p ≠ 0 ∧ (!decide (p < 0)) = true) ↔ 0 < p := by
  rcases lt_trichotomy p 0 with h | rfl | h
  · simp [h, h.ne, h.not_gt]
  · simp
  · simp [h, h.ne', h.le]

theorem sign_one' (p : ℝ) : (p ≠ 0 ∧ (!decide (p < 0)) = false) ↔ p < 0 := by
  rcases lt_trichotomy p 0 with h | rfl | h
  · simp [h, h.ne]
  · simp
  · simp [h.not_gt]

theorem signsPossible (hx : IsRays x) : SignsPossible (orthGraph x) := by
  classical
  refine ⟨fun a b => decide (⟪x a, x b⟫_ℝ < 0), fun a b => by simp only [real_inner_comm], ?_⟩
  intro t ht p q hpq hp hq
  obtain ⟨h3, ho⟩ := isBase_iff.1 ht
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 h3
  have P := parseval (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero c) (ho a (by simp) b (by simp) ab) (ho a (by simp) c (by simp) ac)
    (ho b (by simp) c (by simp) bc) (x p) (x q)
  -- every term with its sign
  let T : V → ℝ := fun z => ⟪x p, x z⟫_ℝ * ⟪x q, x z⟫_ℝ / ⟪x z, x z⟫_ℝ
  have posz : ∀ z, 0 < ⟪x z, x z⟫_ℝ := fun z => real_inner_self_pos.2 (hx.ne_zero z)
  have adj : ∀ u ∈ ({p, q} : Finset V), ∀ z ∈ ({a, b, c} : Finset V), (¬(orthGraph x).Adj u z ↔ ⟪x u, x z⟫_ℝ ≠ 0) := by
    intro u hu z hz
    have : u ≠ z := by
      rintro rfl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      exacts [hp hz, hq hz]
    rw [orthGraph_adj]; tauto
  have adj' : ¬(orthGraph x).Adj p q ↔ ⟪x p, x q⟫_ℝ ≠ 0 := by rw [orthGraph_adj]; tauto
  have neg : ∀ z ∈ ({a, b, c} : Finset V), (¬(orthGraph x).Adj p z ∧ ¬(orthGraph x).Adj q z ∧
      (decide (⟪x p, x z⟫_ℝ < 0) ^^ decide (⟪x q, x z⟫_ℝ < 0)) = true ↔ T z < 0) := by
    intro z hz
    rw [adj p (by simp) z hz, adj q (by simp) z hz, div_lt_iff₀ (posz z), zero_mul]
    exact sign_neg _ _
  have pos : ∀ z ∈ ({a, b, c} : Finset V), (¬(orthGraph x).Adj p z ∧ ¬(orthGraph x).Adj q z ∧
      (decide (⟪x p, x z⟫_ℝ < 0) ^^ decide (⟪x q, x z⟫_ℝ < 0)) = false ↔ 0 < T z) := by
    intro z hz
    rw [adj p (by simp) z hz, adj q (by simp) z hz, lt_div_iff₀ (posz z), zero_mul]
    exact sign_pos _ _
  have eT : TermSign (orthGraph x) (fun a b => decide (⟪x a, x b⟫_ℝ < 0)) {a, b, c} p q true ↔
      (∃ z ∈ ({a, b, c} : Finset V), T z < 0) ∨ 0 < ⟪x p, x q⟫_ℝ := by
    refine or_congr (exists_congr fun z => and_congr_right fun hz => neg z hz) ?_
    rw [adj']
    exact sign_one ⟪x p, x q⟫_ℝ
  have eF : TermSign (orthGraph x) (fun a b => decide (⟪x a, x b⟫_ℝ < 0)) {a, b, c} p q false ↔
      (∃ z ∈ ({a, b, c} : Finset V), 0 < T z) ∨ ⟪x p, x q⟫_ℝ < 0 := by
    refine or_congr (exists_congr fun z => and_congr_right fun hz => pos z hz) ?_
    rw [adj']
    exact sign_one' ⟪x p, x q⟫_ℝ
  rw [eT, eF]
  have P : ⟪x p, x q⟫_ℝ = T a + T b + T c := P
  have ex : ∀ R : V → Prop, (∃ z ∈ ({a, b, c} : Finset V), R z) ↔ R a ∨ R b ∨ R c := fun R => by simp
  rw [ex, ex]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨⟨n1, n2, n3⟩, n4⟩ := hn
    rcases h with (h | h | h) | h <;> linarith
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨⟨n1, n2, n3⟩, n4⟩ := hn
    rcases h with (h | h | h) | h <;> linarith

/-- A graph with the edges of a table on different rays gives a placement of the table. -/
theorem Has.fits {n : ℕ} {rows : List ℕ} (hx : IsRays x) (h : Has n rows (orthGraph x)) : ∃ y : Fin n → E, Fits rows y := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨x ∘ f, ⟨fun i => hx.ne_zero _, fun i j hij => hx.not_parallel _ _ (hf.ne hij)⟩, fun i j hb => (h i j hb).2⟩

end ThreeTerminals
