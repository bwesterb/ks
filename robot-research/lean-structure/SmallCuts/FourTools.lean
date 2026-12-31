import SmallCuts.TwoRays
import SmallCuts.ThreeEdges
import ThreeTerminals.Main

/-! # Tools for cuts of four right angles (054c, sections 1, 3, 4) -/

open Classical
open scoped InnerProductSpace
open TriangleRules BowTies OneCut

namespace SmallCuts

variable {V : Type} {x : V → E} {S A B : Set V}

/-- The three pairs of a triple at right angles. -/
theorem isBase_of (h : ∀ {a b : V}, Orth x a b → Orth x b a) {a b c : V} (ab : Orth x a b) (ac : Orth x a c) (bc : Orth x b c) : IsBase x ![a, b, c] := by
  intro i j ij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | assumption | exact h (by assumption)

theorem T3.isBase {a b c : V} (h : T3 (orthGraph x) a b c) : IsBase x ![a, b, c] := isBase_of sym0 h.1.2 h.2.1.2 h.2.2.2

theorem range3 (a b c : V) : Set.range ![a, b, c] = {a, b, c} := by ext w; simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]

theorem mem3 {P : V → Prop} {a b c : V} (ha : P a) (hb : P b) (hc : P c) : ∀ i : Fin 3, P (![a, b, c] i) := by
  intro i; fin_cases i <;> assumption

/-- A colouring meets a triangle. -/
theorem meets3 {c : Set V} (hc : IsColouring x S c) {a b d : V} (h : T3 (orthGraph x) a b d) (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) :
    a ∈ c ∨ b ∈ c ∨ d ∈ c := by
  obtain ⟨i, hi⟩ := hc.meets _ h.isBase (mem3 ha hb hd)
  fin_cases i
  exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]

/-- The two notions of colouring of the earlier libraries agree. -/
theorem col_cutting {Y : Type} {y : Y → E} (hy : IsRays y) {c : Set Y} : IsColouring y Set.univ c ↔ Cutting.IsColouring y Set.univ c := by
  constructor
  · intro h
    refine ThreeTerminals.isColouring_of (fun _ _ => trivial) (fun a ha b hb ab => h.not_orth a ha b hb ab) fun t ht _ => ?_
    obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    rcases meets3 h ⟨ab, ad, bd⟩ trivial trivial trivial with k | k | k
    exacts [⟨a, by simp, k⟩, ⟨b, by simp, k⟩, ⟨d, by simp, k⟩]
  · intro h
    refine ⟨fun _ _ => trivial, fun a ha b hb ab => h.noRightAngle a ha b hb ab, fun T hT _ => ?_⟩
    have := t3_of_base hy hT
    obtain ⟨a, ⟨ha, hc⟩, -⟩ := h.base {T 0, T 1, T 2} (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, this.1, this.2.1, this.2.2, rfl⟩) fun _ _ => trivial
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [⟨0, hc⟩, ⟨1, hc⟩, ⟨2, hc⟩]

section finite
variable [Fintype V]

/-- **Four marks, at most thirteen rays: some three of them can be 0 together.**  From the fourteen rays of 054 (`ThreeTerminals.lower000_rays`). -/
theorem three_of_four (hx : IsRays x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) (hB : B.ncard ≤ 13) {b : Fin 4 → V}
    (hb : ∀ i, b i ∈ B) : ∃ i c, IsColouring x B c ∧ ∀ j, j ≠ i → b j ∉ c := by
  by_contra hno
  push Not at hno
  -- if two are 0 the two others are 1
  have two : ∀ i j : Fin 4, ∃ c, IsColouring x B c ∧ b i ∉ c ∧ b j ∉ c := fun i j => two_zeros hx h20 h23 (by omega) (hb i) (hb j)
  have others : ∀ {c} {i j k : Fin 4}, IsColouring x B c → b i ∉ c → b j ∉ c → k ≠ i → k ≠ j → i ≠ j → b k ∈ c := by
    intro c i j k hc h1 h2 ki kj ij
    obtain ⟨r, hr⟩ : ∃ r : Fin 4, ∀ t, t ≠ r → t = i ∨ t = j ∨ t = k := by
      have : ∀ i j k : Fin 4, k ≠ i → k ≠ j → i ≠ j → ∃ r : Fin 4, ∀ t, t ≠ r → t = i ∨ t = j ∨ t = k := by decide +kernel
      exact this i j k ki kj ij
    obtain ⟨t, ht, htc⟩ := hno r c hc
    rcases hr t ht with rfl | rfl | rfl
    exacts [absurd htc h1, absurd htc h2, htc]
  have hy : IsRays fun w : B => x w := isRays_sub hx
  let m : Fin 3 → B := fun i => ⟨b i.castSucc, hb _⟩
  have mk : ∀ {c}, IsColouring x B c → ∃ s ∈ ThreeTerminals.typ (fun w : B => x w) m, ∀ i, s i = true ↔ b i.castSucc ∈ c := by
    intro c hc
    refine ⟨fun i => decide (b i.castSucc ∈ c), ⟨Subtype.val ⁻¹' c, (col_cutting hy).1 ⟨fun _ _ => trivial, fun v hv w hw hvw => ?_, fun T hT _ => ?_⟩, fun i => ?_⟩, fun i => by simp⟩
    · exact hc.not_orth _ hv _ hw fun e => hvw (Subtype.ext e)
    · exact hc.meets (fun i => (T i).1) hT fun i => (T i).2
    · simp [m]
  have key := ThreeTerminals.lower000_rays (x := fun w : B => x w) (m := m) ⟨hy.ne_zero, hy.not_parallel⟩ ?_ ?_
  · rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at key; omega
  · intro i j ij p q
    have ij' : i.castSucc ≠ j.castSucc := fun e => ij (Fin.castSucc_injective _ e)
    obtain ⟨k, ki, kj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      have : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide
      exact this i j
    have ki' : k.castSucc ≠ i.castSucc := fun e => ki (Fin.castSucc_injective _ e)
    have kj' : k.castSucc ≠ j.castSucc := fun e => kj (Fin.castSucc_injective _ e)
    have l : ∀ i : Fin 3, Fin.last 3 ≠ i.castSucc := fun i => (Fin.castSucc_lt_last i).ne'
    have val : ∀ {c} , IsColouring x B c → (b i.castSucc ∈ c ↔ p = true) → (b j.castSucc ∈ c ↔ q = true) →
        ∃ s ∈ ThreeTerminals.typ (fun w : B => x w) m, s i = p ∧ s j = q := by
      intro c hc h1 h2
      obtain ⟨s, hs, e⟩ := mk hc
      exact ⟨s, hs, Bool.eq_iff_iff.2 ((e i).trans h1), Bool.eq_iff_iff.2 ((e j).trans h2)⟩
    cases p <;> cases q
    · obtain ⟨c, hc, h1, h2⟩ := two i.castSucc j.castSucc
      exact val hc (iff_of_false h1 (by decide)) (iff_of_false h2 (by decide))
    · obtain ⟨c, hc, h1, h2⟩ := two i.castSucc k.castSucc
      exact val hc (iff_of_false h1 (by decide)) (iff_of_true (others hc h1 h2 ij'.symm kj'.symm ki'.symm) rfl)
    · obtain ⟨c, hc, h1, h2⟩ := two j.castSucc k.castSucc
      exact val hc (iff_of_true (others hc h1 h2 ij' ki'.symm kj'.symm) rfl) (iff_of_false h1 (by decide))
    · obtain ⟨c, hc, h1, h2⟩ := two k.castSucc (Fin.last 3)
      exact val hc (iff_of_true (others hc h1 h2 ki'.symm (l i).symm (l k).symm) rfl) (iff_of_true (others hc h1 h2 kj'.symm (l j).symm (l k).symm) rfl)
  · rintro ⟨c, hc, hs⟩
    have h0 : ∀ i, m i ∉ c := fun i h => by
      have h' := (hs i).2 h
      have : ∀ i, ThreeTerminals.s000 i ≠ true := by decide
      exact this i h'
    obtain ⟨t, ht, htc⟩ := hno (Fin.last 3) _ (isColouring_image ((col_cutting hy).2 hc))
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 ht
    exact h0 i ((mem_image' (hb _)).1 htc)

/-- At most nine points: at most four triangles. -/
theorem four_tris {W : Type} {G : SimpleGraph W} (hG : NoSquare G) {D : Finset W} (hD : D.card ≤ 9) : (tris G D).card ≤ 4 := by
  by_contra hn
  obtain ⟨F, h1, h5⟩ := Finset.exists_subset_card_eq (show 5 ≤ (tris G D).card by omega)
  have hF : ∀ t ∈ F, t ⊆ D ∧ Tri G t := fun t ht => mem_tris.1 (h1 ht)
  -- four of the five cover everything, so every point is in two
  have cov : ∀ t ∈ F, (F.erase t).biUnion id = D := by
    intro t ht
    have h4 : (F.erase t).card = 4 := by rw [Finset.card_erase_of_mem ht]; omega
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · obtain ⟨s, hs, has⟩ := Finset.mem_biUnion.1 ha
      exact (hF s (Finset.mem_of_mem_erase hs)).1 has
    · have := hG.cover 3 le_rfl (F.erase t) (fun s hs => (hF s (Finset.mem_of_mem_erase hs)).2) h4
      omega
  obtain ⟨t0, ht0⟩ := Finset.card_pos.1 (show 0 < F.card by omega)
  have two : ∀ v ∈ D, 2 ≤ (F.bipartiteBelow (fun t v => v ∈ t) v).card := by
    intro v hv
    rw [← cov t0 ht0] at hv
    obtain ⟨t1, h1', v1⟩ := Finset.mem_biUnion.1 hv
    have t1F := Finset.mem_of_mem_erase h1'
    have hv' : v ∈ D := (hF t1 t1F).1 v1
    rw [← cov t1 t1F] at hv'
    obtain ⟨t2, h2', v2⟩ := Finset.mem_biUnion.1 hv'
    exact Finset.one_lt_card.2 ⟨t1, Finset.mem_filter.2 ⟨t1F, v1⟩, t2, Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase h2', v2⟩, (Finset.ne_of_mem_erase h2').symm⟩
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := F) (t := D) (fun t v => v ∈ t)
  have l : ∑ t ∈ F, (D.bipartiteAbove (fun t v => v ∈ t) t).card = 15 := by
    rw [Finset.sum_congr rfl fun t ht => show (D.bipartiteAbove (fun t v => v ∈ t) t).card = 3 by
      have : D.bipartiteAbove (fun t v => v ∈ t) t = t := by
        ext v; simp only [Finset.bipartiteAbove, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(hF t ht).1 h, h⟩⟩
      rw [this, (hF t ht).2.2], Finset.sum_const, h5]; rfl
  have r := Finset.card_nsmul_le_sum D (fun v => (F.bipartiteBelow (fun t v => v ∈ t) v).card) 2 two
  have c9 := hG.cover 3 le_rfl (F.erase t0) (fun s hs => (hF s (Finset.mem_of_mem_erase hs)).2) (by rw [Finset.card_erase_of_mem ht0]; omega)
  rw [cov t0 ht0, Finset.card_erase_of_mem ht0] at c9
  rw [l] at h
  rw [smul_eq_mul] at r
  omega

/-- **On at most nine rays three different rays can be 0 together unless they are a base** (054c, section 1, third item, for nine rays). -/
theorem triple_base (hx : IsRays x) (hB : B.ncard ≤ 9) {m : Fin 3 → V} (inj : Function.Injective m) (mB : ∀ i, m i ∈ B)
    (h : ∀ c, IsColouring x B c → ∃ i, m i ∈ c) : IsBase x m := by
  by_contra hno
  have hD : B.toFinset.card ≤ 9 := by rwa [← Set.ncard_eq_toFinset_card']
  have hG := noSquare_orthGraph hx
  obtain ⟨c, c1, c2, c3⟩ := SevenApart.four_triples (G := orthGraph x) hG (tris (orthGraph x) B.toFinset) (fun t ht => (mem_tris.1 ht).2) (four_tris hG hD)
    {v | v ∈ B ∧ ∀ i, v ≠ m i} (by
      intro t ht
      obtain ⟨tB, ht⟩ := mem_tris.1 ht
      have tB' : ∀ v ∈ t, v ∈ B := fun v hv => by simpa using tB hv
      -- two marks in one base: put a 1 on the third ray
      have one : ∀ i j, i ≠ j → m i ∈ t → m j ∉ t := by
        intro i j ij hi hj
        obtain ⟨z, hz, zi, zj⟩ := ht.third hi hj
        obtain ⟨k, hk⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
          have : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide
          exact this i j
        have only : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
          have : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j → ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by decide
          exact this i j k ij hk.1 hk.2
        have zk : z ≠ m k := by
          rintro rfl
          refine hno fun a b ab => ?_
          have mem : ∀ a, m a ∈ t := fun a => by rcases only a with rfl | rfl | rfl <;> assumption
          exact (ht.adj (mem a) (mem b) (inj.ne ab)).2
        obtain ⟨c, hc, zc, kc⟩ := one_then_zero hx hB (tB' z hz) (mB k) zk
        obtain ⟨l, hl⟩ := h c hc
        rcases only l with rfl | rfl | rfl
        · exact hc.not_orth z zc _ hl zi (ht.adj hz hi zi).2
        · exact hc.not_orth z zc _ hl zj (ht.adj hz hj zj).2
        · exact kc hl
      by_cases k : ∃ i, m i ∈ t
      · obtain ⟨i, hi⟩ := k
        obtain ⟨a, b, ha, hb, h1, ai, bi, -⟩ := others ht hi
        have free : ∀ a ∈ t, a ≠ m i → a ∈ B ∧ ∀ j, a ≠ m j := fun a ha hai => ⟨tB' a ha, fun j e => by
          by_cases ij : i = j
          · exact hai (e.trans (by rw [ij]))
          · exact one i j ij hi (e ▸ ha)⟩
        exact ⟨a, ha, b, hb, h1.1.ne, free a ha ai, free b hb bi⟩
      · push Not at k
        obtain ⟨a, b, d, ab, -, -, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
        have free : ∀ u ∈ ({a, b, d} : Finset V), u ∈ B ∧ ∀ j, u ≠ m j := fun u hu => ⟨tB' u hu, fun j e => k j (e ▸ hu)⟩
        exact ⟨a, by simp, b, by simp, ab.ne, free a (by simp), free b (by simp)⟩)
  obtain ⟨i, hi⟩ := h c (isColouring_of (fun a ha => (c1 ha).1) (fun a ha b hb o => c2 a ha b hb ((adj_iff hx).2 o)) fun a ha b hb d hd ab ad bd => by
    obtain ⟨v, hv, hvc⟩ := c3 {a, b, d} (mem_tris.2 ⟨fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simpa, SimpleGraph.is3Clique_iff.2 ⟨a, b, d, (adj_iff hx).2 ab, (adj_iff hx).2 ad, (adj_iff hx).2 bd, rfl⟩⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [Or.inl hvc, Or.inr (Or.inl hvc), Or.inr (Or.inr hvc)])
  exact (c1 hi).2 i rfl

/-- **A base each of whose rays has at most one outside neighbour is a private base.** -/
theorem private_of (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (h23 : ForcedOne.OneNeeds 23) (hn : Fintype.card V ≤ 31)
    {a b c a' b' c' : V} (h : T3 (orthGraph x) a b c) (ha : ∀ w, Orth x a w → w = b ∨ w = c ∨ w = a') (hb : ∀ w, Orth x b w → w = a ∨ w = c ∨ w = b')
    (hc : ∀ w, Orth x c w → w = a ∨ w = b ∨ w = c') : PrivateBase x {a, b, c} := by
  have c3 : ({a, b, c} : Set V).ncard = 3 := Set.ncard_eq_three.2 ⟨a, b, c, h.1.ne, h.2.1.ne, h.2.2.ne, rfl⟩
  have cut : (across x {a, b, c}).ncard ≤ 3 := by
    have sub : across x {a, b, c} ⊆ {(a, a'), (b, b'), (c, c')} := by
      rintro ⟨u, w⟩ ⟨hu, hw, o⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu hw ⊢
      rcases hu with rfl | rfl | rfl
      · exact Or.inl (Prod.ext rfl (((ha w o).resolve_left hw.2.1).resolve_left hw.2.2))
      · exact Or.inr (Or.inl (Prod.ext rfl (((hb w o).resolve_left hw.1).resolve_left hw.2.2)))
      · exact Or.inr (Or.inr (Prod.ext rfl (((hc w o).resolve_left hw.1).resolve_left hw.2.1)))
    exact (Set.ncard_le_ncard sub (Set.toFinite _)).trans (Set.ncard_insert_le _ _ |>.trans (Nat.succ_le_succ (Set.ncard_insert_le _ _ |>.trans (by simp))))
  -- there are more than six rays
  obtain ⟨q, hq⟩ : ∃ q, q ∉ ({a, b, c} : Set V) := by
    obtain ⟨y, h1, h2, h3⟩ : ∃ y, Orth x a y ∧ y ≠ b ∧ y ≠ c := by
      by_contra k
      push Not at k
      have : nbrs x a ⊆ {b, c} := fun w o => by
        by_cases e : w = b
        exacts [Or.inl e, Or.inr (k w o e)]
      have h2 := Set.ncard_le_ncard this (Set.toFinite _)
      have h3 := degree_ge hx a
      rw [Set.ncard_pair h.2.2.ne] at h2; omega
    exact ⟨y, by rintro (rfl | rfl | rfl); exacts [not_orth_self hx.ks.isRays _ h1, h2 rfl, h3 rfl]⟩
  have big : 4 ≤ ({a, b, c} : Set V)ᶜ.ncard := by
    by_contra k
    have h1 := Set.ncard_add_ncard_compl ({a, b, c} : Set V)
    rw [c3, Nat.card_eq_fintype_card] at h1
    -- a system has at least 19 rays: 00 is possible below
    obtain ⟨c, hc⟩ : ∃ c, IsColouring x Set.univ c := by
      by_contra k'
      have : AllOne x Set.univ a := fun c hc => (k' ⟨c, hc⟩).elim
      have := this.card hx.ks.isRays h23 trivial
      rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this
      omega
    exact (isKS_iff.1 hx.ks).2 ⟨c, hc⟩
  obtain ⟨-, T, hT, k⟩ := three_edges hx h20 h23 hn (S := {a, b, c}) ⟨a, by simp⟩ ⟨q, hq⟩ cut
  rcases hT with rfl | rfl
  · rcases k with ⟨v, e⟩ | k
    · rw [e, Set.ncard_singleton] at c3; omega
    · exact k
  · rcases k with ⟨v, e⟩ | k
    · rw [e, Set.ncard_singleton] at big; omega
    · have := (k.card hx.ks.isRays h23).1; omega

/-- A ray `z` whose neighbours in the piece `A` are two rays at a right angle can be added to every colouring of `A` without `z`. -/
theorem extend_ray (hx : IsRays x) {z y₁ y₂ : V} (hz : z ∈ A) (h : ∀ w ∈ A, Orth x z w → w = y₁ ∨ w = y₂) {c : Set V}
    (hc : IsColouring x (A \ {z}) c) : ∃ d, IsColouring x A d ∧ ∀ w, w ≠ z → (w ∈ d ↔ w ∈ c) := by
  have cz : z ∉ c := fun k => (hc.subset k).2 rfl
  have old : ∀ {a b d}, a ∈ A → b ∈ A → d ∈ A → a ≠ z → b ≠ z → d ≠ z → Orth x a b → Orth x a d → Orth x b d → a ∈ c ∨ b ∈ c ∨ d ∈ c :=
    fun ha hb hd h1 h2 h3 ab ad bd => meets3 hc ⟨(adj_iff hx).2 ab, (adj_iff hx).2 ad, (adj_iff hx).2 bd⟩ ⟨ha, h1⟩ ⟨hb, h2⟩ ⟨hd, h3⟩
  by_cases k : y₁ ∈ c ∨ y₂ ∈ c
  · have two : ∀ {a b}, a ∈ A → b ∈ A → Orth x z a → Orth x z b → Orth x a b → a ∈ c ∨ b ∈ c := by
      intro a b ha hb za zb ab
      rcases h a ha za with rfl | rfl <;> rcases h b hb zb with rfl | rfl
      exacts [(not_orth_self hx _ ab).elim, k, k.symm, (not_orth_self hx _ ab).elim]
    refine ⟨c, isColouring_of (fun a ha => (hc.subset ha).1) (fun a ha b hb o => hc.not_orth a ha b hb (hx.ne_of_orth o) o) fun a ha b hb d hd ab ad bd => ?_,
      fun _ _ => Iff.rfl⟩
    by_cases h1 : a = z
    · subst h1; exact Or.inr (two hb hd ab ad bd)
    by_cases h2 : b = z
    · subst h2
      rcases two ha hd (sym0 ab) bd ad with k | k
      exacts [Or.inl k, Or.inr (Or.inr k)]
    by_cases h3 : d = z
    · subst h3
      rcases two ha hb (sym0 ad) (sym0 bd) ab with k | k
      exacts [Or.inl k, Or.inr (Or.inl k)]
    exact old ha hb hd h1 h2 h3 ab ad bd
  · push Not at k
    have nz : ∀ w ∈ c, ¬Orth x z w := fun w hw o => by
      rcases h w (hc.subset hw).1 o with rfl | rfl
      exacts [k.1 hw, k.2 hw]
    refine ⟨insert z c, isColouring_of ?_ ?_ fun a ha b hb d hd ab ad bd => ?_, fun w hw => ⟨fun k => k.resolve_left hw, Or.inr⟩⟩
    · rintro w (rfl | hw)
      exacts [hz, (hc.subset hw).1]
    · rintro v (rfl | hv) w (rfl | hw) o
      exacts [not_orth_self hx _ o, nz w hw o, nz v hv (sym0 o), hc.not_orth v hv w hw (hx.ne_of_orth o) o]
    · by_cases h1 : a = z
      · exact Or.inl (Or.inl h1)
      by_cases h2 : b = z
      · exact Or.inr (Or.inl (Or.inl h2))
      by_cases h3 : d = z
      · exact Or.inr (Or.inr (Or.inl h3))
      rcases old ha hb hd h1 h2 h3 ab ad bd with k | k | k
      exacts [Or.inl (Or.inr k), Or.inr (Or.inl (Or.inr k)), Or.inr (Or.inr (Or.inr k))]

end finite

/-! ### Four edges as a list -/

/-- Four values: at most two different ones; or all different; or one occurs once and the others are at most two. -/
theorem four_values {W : Type} (g : Fin 4 → W) : (∃ k l, ∀ j, g j = g k ∨ g j = g l) ∨ Function.Injective g ∨
    ∃ i k l, (∀ j, j ≠ i → g j ≠ g i) ∧ ∀ j, j ≠ i → g j = g k ∨ g j = g l := by
  obtain ⟨e⟩ : Nonempty (Set.range g ↪ Fin 4) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    have := Fintype.card_range_le g
    simpa using this
  let h : Fin 4 → Fin 4 := fun i => e ⟨g i, i, rfl⟩
  have hh : ∀ i j, g i = g j ↔ h i = h j := fun i j => by simp [h, Subtype.ext_iff]
  have key : ∀ h : Fin 4 → Fin 4, (∃ k l, ∀ j, h j = h k ∨ h j = h l) ∨ (∀ i j, h i = h j → i = j) ∨
      ∃ i k l, (∀ j, j ≠ i → h j ≠ h i) ∧ ∀ j, j ≠ i → h j = h k ∨ h j = h l := by decide +kernel
  have := key h
  simp only [← hh, ne_eq] at this
  exact this

/-- A list for a set of four. -/
theorem four_list {W : Type} {s : Set W} (h : s.ncard = 4) : ∃ f : Fin 4 → W, Function.Injective f ∧ s = Set.range f := by
  have hf : s.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have := hf.to_subtype
  have e : s ≃ Fin 4 := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, h])
  exact ⟨fun i => (e.symm i).1, fun i j k => e.symm.injective (Subtype.ext k), by
    ext w; exact ⟨fun hw => ⟨e ⟨w, hw⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e.symm i).2⟩⟩

end SmallCuts
