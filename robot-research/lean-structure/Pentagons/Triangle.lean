import Pentagons.Local

/-! # Pentagons through a triangle: section 1 -/

open Classical Finset OddHoles

namespace Pentagons
variable {V : Type} {G : SimpleGraph V}

/-! ### Pentagons -/

/-- A named cycle of length five. -/
structure Cyc (G : SimpleGraph V) (a b c d e : V) : Prop where
  nd : [a, b, c, d, e].Nodup
  ab : G.Adj a b
  bc : G.Adj b c
  cd : G.Adj c d
  de : G.Adj d e
  ea : G.Adj e a

lemma Cyc.rot {a b c d e : V} (h : Cyc G a b c d e) : Cyc G b c d e a :=
  ⟨by have := h.nd; rwa [← List.nodup_rotate (n := 1)] at this, h.bc, h.cd, h.de, h.ea, h.ab⟩

lemma Cyc.rev {a b c d e : V} (h : Cyc G a b c d e) : Cyc G b a e d c :=
  ⟨by have := h.nd; rwa [← List.nodup_reverse, ← List.nodup_rotate (n := 3)] at this, h.ab.symm, h.ea.symm, h.de.symm, h.cd.symm, h.bc.symm⟩

lemma Cyc.ne {a b c d e : V} (h : Cyc G a b c d e) : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  have := h.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at this
  tauto

/-- No chord. -/
lemma Cyc.chord (h4 : NoFourCycle G) {a b c d e : V} (h : Cyc G a b c d e) : ¬G.Adj a c := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := h.ne
  exact fun k => n9 (h4 a d n3 _ _ k h.cd.symm h.ea.symm h.de)

lemma set_rot {a b c d e : V} : ({a, b, c, d, e} : Finset V) = {b, c, d, e, a} := by
  ext; simp only [mem_insert, mem_singleton]; tauto

lemma set_rev {a b c d e : V} : ({a, b, c, d, e} : Finset V) = {b, a, e, d, c} := by
  ext; simp only [mem_insert, mem_singleton]; tauto

lemma pent_iff {P : Finset V} : IsPentagon G P ↔ ∃ a b c d e, Cyc G a b c d e ∧ P = {a, b, c, d, e} :=
  ⟨fun ⟨a, b, c, d, e, h, h1, h2, h3, h5, h6, h7⟩ => ⟨a, b, c, d, e, ⟨h, h1, h2, h3, h5, h6⟩, h7⟩,
   fun ⟨a, b, c, d, e, ⟨h, h1, h2, h3, h5, h6⟩, h7⟩ => ⟨a, b, c, d, e, h, h1, h2, h3, h5, h6, h7⟩⟩

/-- A pentagon started at a given vertex. -/
lemma pent_start {P : Finset V} (hP : IsPentagon G P) {x : V} (hx : x ∈ P) :
    ∃ y b c d, Cyc G x y b c d ∧ P = {x, y, b, c, d} := by
  obtain ⟨a, b, c, d, e, h, rfl⟩ := pent_iff.1 hP
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, h, rfl⟩
  · exact ⟨_, _, _, _, h.rot, set_rot⟩
  · exact ⟨_, _, _, _, h.rot.rot, set_rot.trans set_rot⟩
  · exact ⟨_, _, _, _, h.rot.rot.rot, (set_rot.trans set_rot).trans set_rot⟩
  · exact ⟨_, _, _, _, h.rot.rot.rot.rot, ((set_rot.trans set_rot).trans set_rot).trans set_rot⟩

/-- A pentagon started at a given edge. -/
lemma pent_edge (h4 : NoFourCycle G) {P : Finset V} (hP : IsPentagon G P) {x y : V} (hx : x ∈ P) (hy : y ∈ P) (hxy : G.Adj x y) :
    ∃ b c d, Cyc G x y b c d ∧ P = {x, y, b, c, d} := by
  obtain ⟨b, c, d, e, h, rfl⟩ := pent_start hP hx
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hxy.ne
  · exact ⟨_, _, _, h, rfl⟩
  · exact absurd hxy (h.chord h4)
  · exact absurd hxy.symm (h.rot.rot.rot.chord h4)
  · exact ⟨_, _, _, h.rot.rot.rot.rot.rev, (((set_rot.trans set_rot).trans set_rot).trans set_rot).trans set_rev⟩

/-! ### Vertices around a triangle -/

section
variable [Fintype V] {B : Finset V}

lemma third (hB : B ∈ triangles G) {x y : V} (hx : x ∈ B) (hy : y ∈ B) (h : x ≠ y) :
    ∃ z, G.Adj x z ∧ G.Adj y z ∧ B = {x, y, z} := by
  obtain ⟨a, b, h1, h2, h3, rfl⟩ := tri_at hB hx
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact absurd rfl h
  · exact ⟨b, h2, h3, rfl⟩
  · exact ⟨a, h1, h3.symm, by ext; simp; tauto⟩

/-- A vertex outside `B` has at most one neighbour in `B`. -/
lemma one_nbr (h4 : NoFourCycle G) (hB : B ∈ triangles G) {x y u : V} (hx : x ∈ B) (hy : y ∈ B) (hu : u ∉ B)
    (h1 : G.Adj u x) (h2 : G.Adj u y) : x = y := by
  by_contra h
  obtain ⟨z, k1, k2, rfl⟩ := third hB hx hy h
  exact hu (by rw [h4 x y h _ _ h1.symm h2.symm k1 k2]; simp)

lemma mem_near {z : V} : z ∈ near G B ↔ z ∉ B ∧ ∃ x ∈ B, G.Adj z x := by simp [near]
lemma mem_far {z : V} : z ∈ far G B ↔ z ∉ B ∧ ∀ x ∈ B, ¬G.Adj z x := by simp [far]
lemma mem_second {x z : V} : z ∈ second G x ↔ z ≠ x ∧ ¬G.Adj x z ∧ ∃ u, G.Adj x u ∧ G.Adj u z := by simp [second]

lemma card_nbr_out (hB : B ∈ triangles G) {x : V} (hx : x ∈ B) : (G.neighborFinset x \ B).card + 2 = G.degree x := by
  have h : G.neighborFinset x ∩ B = B.erase x := by
    ext u; simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_erase]
    exact ⟨fun h => ⟨h.1.ne', h.2⟩, fun h => ⟨tri_adj hB hx h.2 h.1.symm, h.2⟩⟩
  have h1 := card_sdiff_add_card_inter (G.neighborFinset x) B
  rwa [h, card_erase_of_mem hx, tri_card hB, SimpleGraph.card_neighborFinset_eq_degree] at h1

/-- `|P| = D - 6`. -/
lemma card_near (h4 : NoFourCycle G) (hB : B ∈ triangles G) : (near G B).card + 6 = ∑ x ∈ B, G.degree x := by
  have h : near G B = B.biUnion fun x => G.neighborFinset x \ B := by
    ext u; simp only [mem_near, mem_biUnion, mem_sdiff, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨a, x, b, c⟩ => ⟨x, b, c.symm, a⟩, fun ⟨x, b, c, a⟩ => ⟨a, x, b, c.symm⟩⟩
  rw [h, card_biUnion, ← sum_congr rfl fun x hx => card_nbr_out hB hx, sum_add_distrib, sum_const, tri_card hB, smul_eq_mul]
  intro x hx y hy hxy
  rw [Function.onFun, disjoint_left]; intro u h1 h2
  simp only [mem_sdiff, SimpleGraph.mem_neighborFinset] at h1 h2
  exact hxy (one_nbr h4 hB hx hy h1.2 h1.1.symm h2.1.symm)

/-- `|I| = n + 3 - D`. -/
lemma card_far (h4 : NoFourCycle G) (hB : B ∈ triangles G) : (far G B).card + ∑ x ∈ B, G.degree x = Fintype.card V + 3 := by
  have h : (univ : Finset V) = B ∪ (near G B ∪ far G B) := by
    ext z; simp only [mem_univ, mem_union, mem_near, mem_far, true_iff]
    by_cases h : z ∈ B
    · exact .inl h
    · by_cases k : ∃ x ∈ B, G.Adj z x
      · exact .inr (.inl ⟨h, k⟩)
      · push Not at k; exact .inr (.inr ⟨h, k⟩)
  have d1 : Disjoint (near G B) (far G B) := by
    rw [disjoint_left]; intro z h1 h2
    obtain ⟨-, x, hx, h⟩ := mem_near.1 h1
    exact (mem_far.1 h2).2 x hx h
  have d2 : Disjoint B (near G B ∪ far G B) := by
    rw [disjoint_left]; intro z h1 h2
    rcases mem_union.1 h2 with h | h
    · exact (mem_near.1 h).1 h1
    · exact (mem_far.1 h).1 h1
  have h1 := congrArg card h
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, tri_card hB, card_univ] at h1
  have := card_near h4 hB
  omega

/-- The vertices at distance two from `x ∈ B`: those in `I`, and those of `P` that do not hang on `x`. -/
lemma card_second (hB : B ∈ triangles G) {x : V} (hx : x ∈ B) :
    ss G x + G.degree x = (second G x ∩ far G B).card + (near G B).card + 2 := by
  have h : second G x = (second G x ∩ far G B) ∪ (near G B \ (G.neighborFinset x \ B)) := by
    ext z
    simp only [mem_union, mem_inter, mem_sdiff, SimpleGraph.mem_neighborFinset, mem_near, mem_far, mem_second]
    constructor
    · rintro h
      have hz : z ∉ B := fun hz => h.2.1 (tri_adj hB hx hz h.1.symm)
      by_cases k : ∃ x ∈ B, G.Adj z x
      · exact .inr ⟨⟨hz, k⟩, fun k => h.2.1 k.1⟩
      · push Not at k; exact .inl ⟨h, hz, k⟩
    · rintro (h | ⟨⟨h1, y, h2, h3⟩, h5⟩)
      · exact h.1
      · have hxz : ¬G.Adj x z := fun h => h5 ⟨h, h1⟩
        exact ⟨fun h => h1 (h ▸ hx), hxz, y, tri_adj hB hx h2 fun h => hxz (h ▸ h3.symm), h3.symm⟩
  have hd : Disjoint (second G x ∩ far G B) (near G B \ (G.neighborFinset x \ B)) := by
    rw [disjoint_left]; intro z h1 h2
    obtain ⟨-, y, hy, h⟩ := mem_near.1 (mem_sdiff.1 h2).1
    exact (mem_far.1 (mem_inter.1 h1).2).2 y hy h
  have hs : G.neighborFinset x \ B ⊆ near G B := fun u hu => by
    simp only [mem_sdiff, SimpleGraph.mem_neighborFinset] at hu
    exact mem_near.2 ⟨hu.2, x, hx, hu.1.symm⟩
  have h1 := congrArg card h
  rw [card_union_of_disjoint hd, card_sdiff_of_subset hs] at h1
  have h2 := card_nbr_out hB hx
  have h3 := card_le_card hs
  rw [ss]; omega

/-- For `z` in `I`: `k(z)` is the number of members of `B` at distance two. -/
lemma kk_eq (h4 : NoFourCycle G) (hB : B ∈ triangles G) {z : V} (hz : z ∈ far G B) : kk G B z = {x ∈ B | z ∈ second G x}.card := by
  rw [mem_far] at hz
  have key : ∀ u ∈ ({u ∈ near G B | G.Adj z u} : Finset V), ∃ x ∈ B, G.Adj u x := fun u hu => (mem_near.1 (mem_filter.1 hu).1).2
  choose! f hf using key
  refine card_nbij f (fun u hu => ?_) (fun u hu v hv huv => ?_) fun x hx => ?_
  · have h := hf u hu
    rw [coe_filter, Set.mem_ofPred_eq] at hu ⊢
    exact ⟨h.1, mem_second.2 ⟨fun k => hz.1 (k ▸ h.1), fun k => hz.2 _ h.1 k.symm, u, h.2.symm, hu.2.symm⟩⟩
  · have h1 := hf u hu
    have h2 := hf v hv
    rw [coe_filter, Set.mem_ofPred_eq] at hu hv
    rw [← huv] at h2
    exact h4 z (f u) (fun k => hz.1 (k ▸ h1.1)) _ _ hu.2 h1.2.symm hv.2 h2.2.symm
  · rw [coe_filter, Set.mem_ofPred_eq, mem_second] at hx
    obtain ⟨hx, h1, h2, u, h3, h5⟩ := hx
    have hu : u ∉ B := fun k => hz.2 u k h5.symm
    have hm : u ∈ ({u ∈ near G B | G.Adj z u} : Finset V) := mem_filter.2 ⟨mem_near.2 ⟨hu, x, hx, h3.symm⟩, h5.symm⟩
    exact ⟨u, hm, one_nbr h4 hB (hf u hm).1 hx hu (hf u hm).2 h3.symm⟩

lemma kk_le (h4 : NoFourCycle G) (hB : B ∈ triangles G) {z : V} (hz : z ∈ far G B) : kk G B z ≤ 3 := by
  rw [kk_eq h4 hB hz, ← tri_card hB]; exact card_filter_le _ _

/-- **`K(B) = ∑ s - 2D + 12`.** -/
theorem sum_kk (h4 : NoFourCycle G) (hB : B ∈ triangles G) :
    ∑ z ∈ far G B, kk G B z + 2 * ∑ x ∈ B, G.degree x = ∑ x ∈ B, ss G x + 12 := by
  have h1 : ∑ z ∈ far G B, kk G B z = ∑ x ∈ B, (second G x ∩ far G B).card := by
    rw [sum_congr rfl fun z hz => kk_eq h4 hB hz]
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_filter, inter_comm, filter_mem_eq_inter]
  have h2 := sum_congr rfl fun x hx => card_second hB hx
  simp only [sum_add_distrib, sum_const, tri_card hB, smul_eq_mul] at h2
  have := card_near h4 hB
  omega

/-- The pentagon with the vertex `z` opposite to the edge `q`. -/
noncomputable def pentOf (G : SimpleGraph V) (q : Σ _ : V, Finset V) : Finset V :=
  insert q.1 (q.2 ∪ ({u | G.Adj u q.1 ∧ ∃ x ∈ q.2, G.Adj u x} : Finset V))

lemma pentOf_eq (h4 : NoFourCycle G) {x y z u v : V} (zx : z ≠ x) (zy : z ≠ y) (hu1 : G.Adj x u) (hu2 : G.Adj u z) (hv1 : G.Adj y v)
    (hv2 : G.Adj v z) : pentOf G ⟨z, {x, y}⟩ = {x, y, v, z, u} := by
  ext w
  simp only [pentOf, mem_insert, mem_union, mem_singleton, mem_filter, mem_univ, true_and, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro (rfl | (rfl | rfl) | ⟨h1, h2 | h2⟩)
    · tauto
    · tauto
    · tauto
    · right; right; right; right
      exact h4 z x zx _ _ h1.symm h2.symm hu2.symm hu1
    · right; right; left
      exact h4 z y zy _ _ h1.symm h2.symm hv2.symm hv1
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · tauto
    · tauto
    · exact .inr (.inr ⟨hv2, .inr hv1.symm⟩)
    · tauto
    · exact .inr (.inr ⟨hu2, .inl hu1.symm⟩)

/-- **`C(B) = ∑ binom(k(z), 2)`** over the vertices without a neighbour in `B`. -/
theorem through_eq (h4 : NoFourCycle G) (hB : B ∈ triangles G) : through G B = ∑ z ∈ far G B, (kk G B z).choose 2 := by
  have h1 : ∑ z ∈ far G B, (kk G B z).choose 2 =
      ((far G B).sigma fun z => powersetCard 2 {x ∈ B | z ∈ second G x}).card := by
    rw [card_sigma]
    exact sum_congr rfl fun z hz => by rw [card_powersetCard, kk_eq h4 hB hz]
  rw [h1, through]
  symm
  -- the form of the image
  have form : ∀ q ∈ (far G B).sigma fun z => powersetCard 2 {x ∈ B | z ∈ second G x}, ∃ x y u v, q.2 = {x, y} ∧ x ∈ B ∧ y ∈ B ∧
      u ∉ B ∧ v ∉ B ∧ [x, y, v, q.1, u].Nodup ∧ G.Adj x y ∧ G.Adj y v ∧ G.Adj v q.1 ∧ G.Adj q.1 u ∧ G.Adj u x ∧ pentOf G q = {x, y, v, q.1, u} := by
    rintro ⟨z, q⟩ hq
    obtain ⟨hz, hq⟩ := mem_sigma.1 hq
    obtain ⟨hs, hc⟩ := mem_powersetCard.1 hq
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hc
    have hx := hs (mem_insert_self _ _)
    have hy := hs (mem_insert_of_mem (mem_singleton_self y))
    simp only [mem_filter, mem_second] at hx hy
    obtain ⟨xB, zx, nx, u, hu1, hu2⟩ := hx
    obtain ⟨yB, zy, ny, v, hv1, hv2⟩ := hy
    simp only [mem_far] at hz
    have uB : u ∉ B := fun k => hz.2 u k hu2.symm
    have vB : v ∉ B := fun k => hz.2 v k hv2.symm
    have hne : ∀ {a b : V}, a ∈ B → b ∉ B → a ≠ b := fun h1 h2 h => h2 (h ▸ h1)
    refine ⟨x, y, u, v, rfl, xB, yB, uB, vB, ?_, tri_adj hB xB yB hxy, hv1, hv2, hu2.symm, hu1.symm, pentOf_eq h4 zx zy hu1 hu2 hv1 hv2⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨hxy, hne xB vB, hne xB hz.1, hne xB uB⟩, ⟨hne yB vB, hne yB hz.1, hne yB uB⟩, ⟨hv2.ne, ?_⟩, hu2.ne'⟩
      rintro rfl
      exact hxy (one_nbr h4 hB xB yB uB hu1.symm hv1.symm)
  have back : ∀ q ∈ (far G B).sigma fun z => powersetCard 2 {x ∈ B | z ∈ second G x}, pentOf G q ∩ B = q.2 ∧ pentOf G q ∩ far G B = {q.1} := by
    intro q hq
    have hz := (mem_far.1 (mem_sigma.1 hq).1)
    obtain ⟨x, y, u, v, h1, xB, yB, uB, vB, -, -, k1, k2, k3, k5, h2⟩ := form q hq
    rw [h2, h1]
    constructor
    · ext w; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, h⟩
        · tauto
        · tauto
        · exact absurd h vB
        · exact absurd h hz.1
        · exact absurd h uB
      · rintro (rfl | rfl) <;> tauto
    · ext w; simp only [mem_inter, mem_insert, mem_singleton, mem_far]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, h⟩
        · exact absurd xB h.1
        · exact absurd yB h.1
        · exact absurd k1.symm (h.2 _ yB)
        · rfl
        · exact absurd k5 (h.2 _ xB)
      · rintro rfl; exact ⟨by tauto, hz⟩
  refine card_nbij (pentOf G) (fun q hq => ?_) (fun q hq q' hq' h => ?_) fun P hP => ?_
  · obtain ⟨x, y, u, v, h1, xB, yB, uB, vB, hn, k0, k1, k2, k3, k5, h2⟩ := form q hq
    rw [mem_coe, mem_filter, pentagons, mem_filter]
    refine ⟨⟨mem_univ _, x, y, v, q.1, u, hn, k0, k1, k2, k3, k5, h2⟩, ?_⟩
    rw [(back q hq).1, (mem_powersetCard.1 (mem_sigma.1 hq).2).2]
  · obtain ⟨a1, a2⟩ := back q hq
    obtain ⟨b1, b2⟩ := back q' hq'
    rw [h] at a1 a2
    have e1 : q.1 = q'.1 := singleton_injective (a2.symm.trans b2)
    exact Sigma.ext e1 (heq_of_eq (a1.symm.trans b1))
  · rw [mem_coe, mem_filter, pentagons, mem_filter] at hP
    obtain ⟨⟨-, hP⟩, h2⟩ := hP
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < (P ∩ B).card by omega)
    rw [mem_inter] at hx hy
    have axy := tri_adj hB hx.2 hy.2 hxy
    obtain ⟨v, z, u, hc, hPe⟩ := pent_edge h4 hP hx.1 hy.1 axy
    obtain ⟨-, -, k1, k2, k3, k5⟩ := id hc
    obtain ⟨w, w1, w2, hBe⟩ := third hB hx.2 hy.2 hxy
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := hc.ne
    have mem : ∀ {t}, t ∈ B → t = x ∨ t = y ∨ t = w := fun h => by rw [hBe] at h; simpa using h
    have uB : u ∉ B := fun h => by
      rcases mem h with h | h | h
      · exact n4 h.symm
      · exact n7 h.symm
      · exact n9 (h4 z y (Ne.symm n6) _ _ k2.symm k1 k3 (h ▸ w2))
    have vB : v ∉ B := fun h => by
      rcases mem h with h | h | h
      · exact n2 h.symm
      · exact n5 h.symm
      · exact n9 (h4 x z n3 _ _ (h ▸ w1) k2.symm k5.symm k3)
    have zy : ¬G.Adj z y := fun h => n7 (h4 x z n3 _ _ axy h k5.symm k3)
    have zx : ¬G.Adj z x := fun h => n6 (h4 x v n2 _ _ axy k1.symm h.symm k2)
    have zw : z ≠ w := fun h => zx (h ▸ w1.symm)
    have zB : z ∈ far G B := mem_far.2 ⟨fun h => by
      rcases mem h with h | h | h
      · exact n3 h.symm
      · exact n6 h.symm
      · exact zw h, fun t ht h => by
      rcases mem ht with rfl | rfl | rfl
      · exact zx h
      · exact zy h
      · exact uB (h4 x z n3 _ _ w1 h k5.symm k3 ▸ ht)⟩
    have hq : (⟨z, {x, y}⟩ : Σ _ : V, Finset V) ∈ (far G B).sigma fun z => powersetCard 2 {x ∈ B | z ∈ second G x} := by
      refine mem_sigma.2 ⟨zB, mem_powersetCard.2 ⟨fun t ht => ?_, card_pair hxy⟩⟩
      simp only [mem_insert, mem_singleton] at ht
      rw [mem_far] at zB
      rcases ht with rfl | rfl
      · exact mem_filter.2 ⟨hx.2, mem_second.2 ⟨Ne.symm n3, fun h => zB.2 _ hx.2 h.symm, u, k5.symm, k3.symm⟩⟩
      · exact mem_filter.2 ⟨hy.2, mem_second.2 ⟨Ne.symm n6, fun h => zB.2 _ hy.2 h.symm, v, k1, k2⟩⟩
    exact ⟨_, hq, (pentOf_eq h4 (Ne.symm n3) (Ne.symm n6) k5.symm k3.symm k1 k2).trans hPe.symm⟩

/-- **Formula (2)**: `C(B) = 9 - n + ∑ (s - d) + #{k = 0} + #{k = 3}`. -/
theorem through_formula (h4 : NoFourCycle G) (hB : B ∈ triangles G) :
    (through G B : ℤ) = 9 - Fintype.card V + ∑ x ∈ B, ((ss G x : ℤ) - G.degree x) + {z ∈ far G B | kk G B z = 0}.card +
      {z ∈ far G B | kk G B z = 3}.card := by
  have h : ∀ z ∈ far G B, (((kk G B z).choose 2 : ℕ) : ℤ) = kk G B z - 1 + (if kk G B z = 0 then 1 else 0) + if kk G B z = 3 then 1 else 0 := by
    intro z hz
    have := kk_le h4 hB hz
    interval_cases kk G B z <;> rfl
  have h1 := sum_congr rfl h
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_filter] at h1
  have h2 : (through G B : ℤ) = ∑ z ∈ far G B, (((kk G B z).choose 2 : ℕ) : ℤ) := by rw [through_eq h4 hB]; push_cast; rfl
  have h3 := sum_kk h4 hB
  have h5 := card_far h4 hB
  zify at h3 h5
  rw [h2, h1, sum_sub_distrib]
  linarith

/-- **The two linear bounds**: `C(B) ≥ K - |I|` and `C(B) ≥ 2K - 3|I|`. -/
theorem through_lower (h4 : NoFourCycle G) (hB : B ∈ triangles G) :
    ∑ z ∈ far G B, kk G B z ≤ through G B + (far G B).card ∧ 2 * ∑ z ∈ far G B, kk G B z ≤ through G B + 3 * (far G B).card := by
  rw [through_eq h4 hB, mul_sum, mul_comm 3, card_eq_sum_ones, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  constructor <;> refine sum_le_sum fun z hz => ?_ <;> have := kk_le h4 hB hz <;> interval_cases kk G B z <;> decide

end
end Pentagons
