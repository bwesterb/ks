import NineTriples.Patterns
import TwoFullTriples.Final
import NineRequired.Main

/-! # Nine bases on 26 rays that keep one ray at 0

Main theorems for 056ao (sections 1, 3, 4, 5, at order 26), 056ao2 (sections 1, 2) and 056ao3 (sections 1 end, 2, 3, 4).  Everything is unconditional except
what is stated from `TwoFullTriples.SearchEmpty 1` (056am). -/

open scoped InnerProductSpace
open TriangleRules

namespace NineTriples

set_option maxRecDepth 100000

/-! ### Two placements and no other -/

lemma root_quinticR {v : ℝ} (h : caseR.IsRoot v) : quinticR v = 0 := by
  have := h.root; simp only [caseR, Quint.val] at this; push_cast at this; unfold quinticR; linarith
lemma root_quinticS {v : ℝ} (h : caseS.IsRoot v) : quinticS v = 0 := by
  have := h.root; simp only [caseS, Quint.val] at this; push_cast at this; unfold quinticS; linarith

/-- The two roots, and `h = √v` in the intervals of the table of 056ao, section 4. -/
theorem roots : (∃! v : ℝ, 0 < v ∧ quinticR v = 0) ∧ (∃! v : ℝ, 0 < v ∧ quinticS v = 0) ∧
    (∀ v : ℝ, 0 < v → quinticR v = 0 → 0.972542627 < √v ∧ √v < 0.972542629) ∧ ∀ v : ℝ, 0 < v → quinticS v = 0 → 0.917470958 < √v ∧ √v < 0.917470960 := by
  obtain ⟨v, hv⟩ := rootR
  obtain ⟨w, hw⟩ := rootS
  have a := root_quinticR hv; have b := root_quinticS hw
  have l1 := hv.lower; have l2 := hv.upper; have l3 := hw.lower; have l4 := hw.upper
  simp only [caseR, caseS, lowR, lowS, Quint.N] at l1 l2 l3 l4
  push_cast at l1 l2 l3 l4
  refine ⟨⟨v, ⟨hv.pos, a⟩, fun u hu => rootR_unique hu.1 hv.pos hu.2 a⟩, ⟨w, ⟨hw.pos, b⟩, fun u hu => rootS_unique hu.1 hw.pos hu.2 b⟩, fun u u0 hu => ?_, fun u u0 hu => ?_⟩
  · rw [rootR_unique u0 hv.pos hu a]
    exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num at l1 ⊢; linarith), (Real.sqrt_lt' (by norm_num)).2 (by norm_num at l2 ⊢; linarith)⟩
  · rw [rootS_unique u0 hw.pos hu b]
    exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num at l3 ⊢; linarith), (Real.sqrt_lt' (by norm_num)).2 (by norm_num at l4 ⊢; linarith)⟩

lemma IsExact.isEmbedding {V : Type} {G : SimpleGraph V} {x : V → E} (h : IsExact G x) : IsEmbedding G x :=
  ⟨h.ne_zero, h.not_parallel, fun v w a => (h.orth v w).2 a⟩

/-- A bound for a squared cosine, by an integer computation: `m cos² > n`, or `<` for `s = -1`. -/
lemma Case.cos_bound {C : Case} {v : ℝ} (hC : C.Good) (h : C.IsRoot v) (i j : Fin 26) (m n s : ℤ)
    (k : Quint.isPos C.l (Quint.scale s (Quint.add (Quint.scale m (Quint.mul C.r (C.ip i j) (C.ip i j)))
      (Quint.scale (-n) (Quint.mul C.r (C.ip i i) (C.ip j j))))) = true) : 0 < s * (m * cosSq (C.ray v i) (C.ray v j) - n) := by
  have p := Quint.val_pos h.lower h.upper k
  simp only [Quint.val_scale, Quint.val_add, Quint.val_mul h.root, Case.ip_spec hC h] at p
  have x := Case.exact hC h
  have p1 := real_inner_self_pos.2 (x.ne_zero i); have p2 := real_inner_self_pos.2 (x.ne_zero j)
  have d0 : (0 : ℝ) < C.d := by exact_mod_cast hC.1
  have e : (C.d : ℝ) ^ 2 * (⟪C.ray v i, C.ray v i⟫_ℝ * ⟪C.ray v j, C.ray v j⟫_ℝ) * (s * (m * cosSq (C.ray v i) (C.ray v j) - n)) =
      s * (m * (C.d * ⟪C.ray v i, C.ray v j⟫_ℝ * (C.d * ⟪C.ray v i, C.ray v j⟫_ℝ)) + (-n : ℤ) *
        (C.d * ⟪C.ray v i, C.ray v i⟫_ℝ * (C.d * ⟪C.ray v j, C.ray v j⟫_ℝ))) := by
    have := p1.ne'; have := p2.ne'
    simp only [cosSq]; push_cast; field_simp; ring
  rw [← e] at p
  exact pos_of_mul_pos_right p (by positivity)

/-- The squared cosines of `X` and `D` of 056ao, section 4. -/
theorem cos_XD : (∀ v, caseR.IsRoot v → 0.39190 < cosSq (caseR.ray v X) (caseR.ray v 12) ∧ cosSq (caseR.ray v X) (caseR.ray v 12) < 0.39191) ∧
    ∀ v, caseS.IsRoot v → 0.39310 < cosSq (caseS.ray v X) (caseS.ray v 12) ∧ cosSq (caseS.ray v X) (caseS.ray v 12) < 0.39311 := by
  refine ⟨fun v h => ?_, fun v h => ?_⟩
  · have a := Case.cos_bound goodR h X 12 100000 39190 1 (by decide +kernel)
    have b := Case.cos_bound goodR h X 12 100000 39191 (-1) (by decide +kernel)
    push_cast at a b
    constructor <;> linarith
  · have a := Case.cos_bound goodS h X 12 100000 39310 1 (by decide +kernel)
    have b := Case.cos_bound goodS h X 12 100000 39311 (-1) (by decide +kernel)
    push_cast at a b
    constructor <;> linarith

/-- Numbers that every symmetry of a graph keeps. -/
def weight : ℕ → Fin 26 → ℕ
  | 0, _ => 1
  | k + 1, v => ∑ u, if G26.Adj v u then weight k u ^ 2 else 0

lemma weight_perm (σ : Equiv.Perm (Fin 26)) (h : ∀ v w, G26.Adj (σ v) (σ w) ↔ G26.Adj v w) (k : ℕ) (v : Fin 26) : weight k (σ v) = weight k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [weight, weight, ← Equiv.sum_comp σ]; exact Finset.sum_congr rfl fun u _ => by simp only [h, ih]

/-- **056ao, sections 3 and 4, and 056ao2, section 2: the graph has exactly two placements**, up to orthogonal transformations and rescaling; both have
no further right angle, and even without labels they are different. -/
theorem two_placements : ∃ x y : Fin 26 → E, IsExact G26 x ∧ IsExact G26 y ∧ (∀ σ : Equiv.Perm (Fin 26), ¬Congruent x fun v => y (σ v)) ∧
    ∀ z, IsEmbedding G26 z → IsExact G26 z ∧ (Congruent z x ∨ Congruent z y) := by
  obtain ⟨v, hv⟩ := rootR
  obtain ⟨w, hw⟩ := rootS
  have ex := Case.exact goodR hv; have ey := Case.exact goodS hw
  have dif : ∀ σ : Equiv.Perm (Fin 26), ¬Congruent (caseR.ray v) fun u => caseS.ray w (σ u) := by
    intro σ h
    have au : ∀ a b, G26.Adj (σ a) (σ b) ↔ G26.Adj a b := fun a b => by rw [← ey.orth, ← ex.orth]; exact (h.orth a b).symm
    have k : (∀ u, weight 3 u = weight 3 12 → u = 12) ∧ ∀ u, weight 3 u = weight 3 X → u = X := by decide +kernel
    have c := h.cosSq X 12
    rw [k.1 _ (weight_perm σ au 3 12), k.2 _ (weight_perm σ au 3 X)] at c
    have a := (cos_XD.1 v hv).2; have b := (cos_XD.2 w hw).1
    rw [c] at a
    norm_num at a b; linarith
  refine ⟨_, _, ex, ey, dif, fun z hz => ?_⟩
  have h := at_most_two ex.isEmbedding ey.isEmbedding hz (dif 1)
  refine ⟨⟨hz.ne_zero, hz.not_parallel, fun a b => ?_⟩, h⟩
  rcases h with h | h
  · rw [h.orth, ex.orth]
  · rw [h.orth, ey.orth]

/-! ### Nine bases keep the ray at 0 -/

/-- The nine bases as sets. -/
def nine : Finset (Finset (Fin 26)) := (bases.map fun t => {t.1, t.2.1, t.2.2}).toFinset

/-- **056ao, sections 1 and 5.**  In every placement the nine bases are different, miss `X`, cover the 25 other rays, are all the bases there are, and force `X` to 0; three
consist of rays that are not perpendicular to `X`; none of the nine can be left out; and every other ray can be 1 and can be 0. -/
theorem nine_bases {x : Fin 26 → E} (hx : IsEmbedding G26 x) : nine.card = 9 ∧ (∀ t ∈ nine, Exchange.IsBase x t ∧ X ∉ t) ∧
    (∀ v, v ≠ X → ∃ t ∈ nine, v ∈ t) ∧ (∀ t, Exchange.IsBase x t → t ∈ nine) ∧ Cutting.Forces x nine X ∧ Cutting.AlwaysZero x Set.univ X ∧
    (∀ F ⊆ nine, Cutting.Forces x F X → F = nine) ∧
    ∀ v, v ≠ X → ¬Cutting.AlwaysZero x Set.univ v ∧ ∃ c, Cutting.IsColouring x Set.univ c ∧ v ∉ c := by
  classical
  have ex : IsExact G26 x := by obtain ⟨_, _, -, -, -, h⟩ := two_placements; exact (h x hx).1
  have og : ∀ {a b}, (TriangleRules.orthGraph x).Adj a b ↔ G26.Adj a b := fun {a b} => by
    rw [← ex.orth]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (by simpa [TriangleRules.orthGraph] using h : ¬a = b ∧ ⟪x a, x b⟫_ℝ = 0).2
    · have : a ≠ b := fun e => ex.ne_zero b (by rw [e] at h; exact inner_self_eq_zero.1 h)
      simpa [TriangleRules.orthGraph] using And.intro this h
  have mem : ∀ t, t ∈ nine ↔ ∃ b ∈ bases, ({b.1, b.2.1, b.2.2} : Finset (Fin 26)) = t := fun t => by simp [nine]
  have T := triangles
  have isB : ∀ t ∈ nine, Exchange.IsBase x t := fun t ht => by
    obtain ⟨b, hb, rfl⟩ := (mem t).1 ht
    have := T.2.1 b hb
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, og.2 this.1, og.2 this.2.1, og.2 this.2.2.1, rfl⟩
  have all : ∀ t, Exchange.IsBase x t → t ∈ nine := fun t ht => by
    obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    obtain ⟨s, hs, k⟩ := T.1 a b c (og.1 h1) (og.1 h2) (og.1 h3)
    have cs : ({s.1, s.2.1, s.2.2} : Finset (Fin 26)).card = 3 := (isB _ ((mem _).2 ⟨s, hs, rfl⟩)).card_eq
    refine (mem _).2 ⟨s, hs, (Finset.eq_of_subset_of_card_le ?_ (by rw [cs, ht.card_eq])).symm⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl
    exacts [k.1, k.2.1, k.2.2]
  have ind : ∀ c : Set (Fin 26), Cutting.NoRightAngle x c ↔ ∀ v ∈ c, ∀ w ∈ c, ¬G26.Adj v w := fun c =>
    ⟨fun h v hv w hw a => h v hv w hw a.ne ((ex.orth v w).2 a), fun h v hv w hw _ e => h v hv w hw ((ex.orth v w).1 e)⟩
  have hit : ∀ (c : Set (Fin 26)) (b : Fin 26 × Fin 26 × Fin 26), (b.1 ∈ c ∨ b.2.1 ∈ c ∨ b.2.2 ∈ c) ↔ ∃ a ∈ ({b.1, b.2.1, b.2.2} : Finset (Fin 26)), a ∈ c :=
    fun c b => by simp
  have forces : Cutting.Forces x nine X := by
    intro c h1 h2
    by_contra hn
    push Not at hn
    exact never_one ⟨(ind c).1 h1, fun b hb => (hit c b).2 (hn _ ((mem _).2 ⟨b, hb, rfl⟩))⟩ h2
  have col : ∀ c, IsCol c → Cutting.IsColouring x Set.univ c := fun c h => by
    refine ⟨Set.subset_univ _, (ind c).2 h.1, fun t ht _ => ?_⟩
    obtain ⟨b, hb, rfl⟩ := (mem t).1 (all t ht)
    obtain ⟨a, a1, a2⟩ := (hit c b).1 (h.2 b hb)
    refine ⟨a, ⟨a1, a2⟩, fun a' h' => ?_⟩
    by_contra ne
    exact h.1 _ h'.2 _ a2 (og.1 (ht.isClique h'.1 a1 ne))
  refine ⟨by decide +kernel, fun t ht => ⟨isB t ht, ?_⟩, fun v hv => ?_, all, forces, fun c hc hX => ?_, fun F hF hf => ?_, fun v hv => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨b, hb, rfl⟩ := (mem t).1 ht
    have := (T.2.1 b hb).2.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
  · obtain ⟨b, hb, h⟩ := covered v hv
    exact ⟨_, (mem _).2 ⟨b, hb, rfl⟩, by simpa using h⟩
  · obtain ⟨t, ht, h⟩ := forces c hc.noRightAngle hX
    obtain ⟨a, ha, -⟩ := hc.base t (isB t ht) fun _ _ => Set.mem_univ _
    exact h a ha.1 ha.2
  · refine Finset.Subset.antisymm hF fun t ht => ?_
    by_contra hn
    obtain ⟨b, hb, rfl⟩ := (mem t).1 ht
    obtain ⟨c, c1, c2, c3⟩ := base_needed b hb
    obtain ⟨t', ht', h⟩ := hf c ((ind c).2 c2) c1
    obtain ⟨b', hb', rfl⟩ := (mem t').1 (hF ht')
    obtain ⟨a, a1, a2⟩ := (hit c b').1 (c3 b' hb' fun e => hn (by rw [← e]; exact ht'))
    exact h a a1 a2
  · obtain ⟨c, c1, c2⟩ := (others_free v hv).1
    exact h c (col c c1) c2
  · obtain ⟨c, c1, c2⟩ := (others_free v hv).2
    exact ⟨c, col c c1, c2⟩

/-- The kinds of the bases with respect to `X`: three have no ray perpendicular to `X`, six have exactly one. -/
theorem base_kinds {x : Fin 26 → E} (hx : IsEmbedding G26 x) :
    (∀ t ∈ bases.take 3, ⟪x X, x t.1⟫_ℝ ≠ 0 ∧ ⟪x X, x t.2.1⟫_ℝ ≠ 0 ∧ ⟪x X, x t.2.2⟫_ℝ ≠ 0) ∧
    ∀ t ∈ bases.drop 3, ⟪x X, x t.1⟫_ℝ ≠ 0 ∧ ⟪x X, x t.2.1⟫_ℝ ≠ 0 ∧ ⟪x X, x t.2.2⟫_ℝ = 0 := by
  have ex : IsExact G26 x := by obtain ⟨_, _, -, -, -, h⟩ := two_placements; exact (h x hx).1
  simpa only [ne_eq, ex.orth] using kinds

/-! ### What is least -/

/-- **Nine is attained and is the least number** (027c, a finished library): some ray is forced to 0 by nine bases that miss it, and never by fewer. -/
theorem nine_least : (∃ (x : Fin 26 → E) (v : Fin 26) (F : Finset (Finset (Fin 26))), Cutting.IsRays x ∧ (∀ t ∈ F, Exchange.IsBase x t ∧ v ∉ t) ∧
    Cutting.Forces x F v ∧ F.card = 9) ∧ Cutting.BasePrice 9 := by
  obtain ⟨x, -, ex, -⟩ := two_placements
  have h := nine_bases ex.isEmbedding
  exact ⟨⟨x, X, nine, ⟨ex.ne_zero, ex.not_parallel⟩, h.2.1, h.2.2.2.2.1, h.1⟩, NineRequired.basePrice_nine⟩

open Classical in
/-- **Three full bases are needed at nine** (056am), from the search `SearchEmpty 1` of that text, and three are enough. -/
theorem three_full_least (hs : TwoFullTriples.SearchEmpty 1) :
    (∀ {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)}, Cutting.IsRays x → (∀ t ∈ F, Exchange.IsBase x t) → F.card ≤ 9 → Cutting.Forces x F v →
      3 ≤ (F.filter (OneFullTriple.IsFull x v)).card) ∧
    ∀ x : Fin 26 → E, IsEmbedding G26 x → (nine.filter (OneFullTriple.IsFull x X)).card = 3 := by
  refine ⟨fun h1 h2 h3 h4 => TwoFullTriples.three_full hs h1 h2 h3 h4, fun x hx => ?_⟩
  have h := nine_bases hx
  have lo := TwoFullTriples.three_full hs ⟨hx.ne_zero, hx.not_parallel⟩ (fun t ht => (h.2.1 t ht).1) h.1.le h.2.2.2.2.1
  refine le_antisymm ?_ lo
  have k := (base_kinds hx).2
  have sub : nine.filter (OneFullTriple.IsFull x X) ⊆ ((bases.take 3).map fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin 26))).toFinset := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨b, hb, e⟩ := List.mem_map.1 (List.mem_toFinset.1 h1)
    rw [← List.take_append_drop 3 bases, List.mem_append] at hb
    rcases hb with hb | hb
    · exact List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, e⟩)
    · exact absurd (k b hb).2.2 (h2 b.2.2 (by rw [← e]; simp)).2
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans (by simp [bases]))

end NineTriples
