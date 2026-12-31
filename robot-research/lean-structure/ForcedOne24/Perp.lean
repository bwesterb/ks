import ForcedOne24.Pairs

/-! # Two perpendicular forced zeros need 23 rays (math-model 057zzf, sections 2 and 4) -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide LowMates ClosedNeighbourhood
open FifteenActive (Enumeration)
open SeventeenActive (OnlyOne16)

namespace ForcedOne24

variable {V : Type} {x : V → E} {u v w z : V} {A c : Set V} {t : Finset V}

/-! ### One more ray -/

/-- The rays `x` and one more vector `q`. -/
def more (q : E) (x : V → E) : Option V → E := fun o => o.elim q x

theorem more_rays (hx : IsRays x) {q : E} (h0 : q ≠ 0) (h : ∀ z, ∀ r : ℝ, x z ≠ r • q) : IsRays (more q x) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | z); exacts [h0, hx.ne_zero z]
  · rintro (_ | z) (_ | z') hne r e
    · exact hne rfl
    · exact h z' r e
    · have e : q = r • x z := e
      have hr : r ≠ 0 := by rintro rfl; exact h0 (by rw [e, zero_smul])
      exact h z r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ hr, one_smul])
    · exact hx.not_parallel z z' (fun e => hne (by rw [e])) r e

theorem base_map {q : E} (ht : Exchange.IsBase x t) : Exchange.IsBase (more q x) (t.map Function.Embedding.some) := by
  classical
  obtain ⟨a, b, d, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  refine SimpleGraph.is3Clique_iff.2 ⟨some a, some b, some d, ⟨by simpa using h1.1, h1.2⟩, ⟨by simpa using h2.1, h2.2⟩, ⟨by simpa using h3.1, h3.2⟩, by simp⟩

/-- A base of the larger set without the new vector comes from a base. -/
theorem base_back {q : E} {s : Finset (Option V)} (hs : Exchange.IsBase (more q x) s) (h : none ∉ s) :
    ∃ t, Exchange.IsBase x t ∧ s = t.map Function.Embedding.some := by
  classical
  obtain ⟨a, b, d, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 hs
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 (Ne.symm h.1)
  obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 (Ne.symm h.2.1)
  obtain ⟨d, rfl⟩ := Option.ne_none_iff_exists'.1 (Ne.symm h.2.2)
  exact ⟨{a, b, d}, SimpleGraph.is3Clique_iff.2 ⟨a, b, d, ⟨by simpa using h1.1, h1.2⟩, ⟨by simpa using h2.1, h2.2⟩, ⟨by simpa using h3.1, h3.2⟩, rfl⟩, by simp⟩

/-! ### Both zero -/

/-- `v` and `w` are 0 in every colouring. -/
def BothZero (x : V → E) (v w : V) : Prop := ∀ c, IsColouring x Set.univ c → v ∉ c ∧ w ∉ c

theorem BothZero.symm (h : BothZero x v w) : BothZero x w v := fun c hc => (h c hc).symm

/-- The required bases after adding the common perpendicular `none`: the old ones and `none, v, w`. -/
def withFrame (q : E) (x : V → E) (v w : V) : Set (Finset (Option V)) :=
  {s | Exchange.IsBase (more q x) s ∧ (none ∉ s ∨ some v ∈ s ∧ some w ∈ s)}

theorem frame_one {q : E} (hx : IsRays x) (h : BothZero x v w) (hq : IsRays (more q x)) (qv : Orth (more q x) none (some v))
    (qw : Orth (more q x) none (some w)) (vw : Orth x v w) : ∀ c, Colours (more q x) (withFrame q x v w) c → none ∈ c := by
  classical
  intro c hc
  have k := h (some ⁻¹' c) (col_fin hx (fun _ _ => trivial) (fun a ha b hb o => hc.1 _ ha _ hb o) fun t ht _ => by
    obtain ⟨a, ha, hac⟩ := hc.2 _ ⟨base_map ht, Or.inl (by simp)⟩
    obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 ha
    exact ⟨a, ha', hac⟩)
  obtain ⟨a, ha, hac⟩ := hc.2 {none, some v, some w} ⟨isBase_triple hq qv qw vw, Or.inr (by simp)⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  exacts [hac, absurd hac k.1, absurd hac k.2]

theorem always_of_colours {F : Set (Finset V)} (hx : IsRays x) (hF : ∀ t ∈ F, Exchange.IsBase x t) (h : ∀ c, Colours x F c → u ∈ c) :
    ForcedOne.AlwaysOne x u := fun _ hc => h _ (colours_of_col hx hF hc)

/-- **The common perpendicular is new**, and it is 1 in every colouring of the larger set. -/
theorem exists_new (h23 : ForcedOne.OneNeeds 23) [Fintype V] (hx : IsRays x) (vw : Orth x v w) (h : BothZero x v w) (hn : Fintype.card V ≤ 22) :
    (∀ z, ¬(Orth x v z ∧ Orth x w z)) ∧ ∃ q : E, IsRays (more q x) ∧ Orth (more q x) none (some v) ∧ Orth (more q x) none (some w) := by
  have new : ∀ z, ¬(Orth x v z ∧ Orth x w z) := by
    rintro z ⟨vz, wz⟩
    have := h23 V x z hx fun c hc => by
      rcases col_hit hc trivial trivial trivial vw vz wz with k | k | k
      exacts [absurd k (h c hc).1, absurd k (h c hc).2, k]
    omega
  refine ⟨new, ?_⟩
  obtain ⟨q, q0, qv, qw⟩ := exists_perp2 (hx.ne_zero v) (hx.not_parallel v w (hx.ne_of_orth vw))
  refine ⟨q, more_rays hx q0 fun z r e => new z ⟨?_, ?_⟩, qv, qw⟩
  · exact orth_symm (show ⟪x z, x v⟫_ℝ = 0 by rw [e, real_inner_smul_left, qv, mul_zero])
  · exact orth_symm (show ⟪x z, x w⟫_ℝ = 0 by rw [e, real_inner_smul_left, qw, mul_zero])

theorem at_least_22 (h23 : ForcedOne.OneNeeds 23) [Fintype V] (hx : IsRays x) (vw : Orth x v w) (h : BothZero x v w) : 22 ≤ Fintype.card V := by
  by_contra hlt
  obtain ⟨-, q, hq, qv, qw⟩ := exists_new h23 hx vw h (by omega)
  have := h23 _ _ none hq (always_of_colours hq (fun t ht => ht.1) (frame_one hx h hq qv qw vw))
  rw [Fintype.card_option] at this
  omega

/-! ### The second bases -/

/-- The neighbours of `v` except `w`. -/
def beside (x : V → E) (v w : V) : Set V := {z | Orth x v z ∧ z ≠ w}

/-- The rays other than `v`, `w`. -/
def others (v w : V) : Set V := {z | z ≠ v ∧ z ≠ w}

theorem beside_sub (hx : IsRays x) : beside x v w ⊆ others v w := fun _ h => ⟨hor_ne hx h.1, h.2⟩

theorem beside_card (h19 : OneDegree 19) [Fintype V] (hx : IsRays x) (vw : Orth x v w) (h : BothZero x v w) (hn : Fintype.card V ≤ 22) {q : E}
    (hq : IsRays (more q x)) (qv : Orth (more q x) none (some v)) (qw : Orth (more q x) none (some w)) :
    (beside x v w).ncard ≤ 2 ∧ (horizontal (more q x) (some v)).ncard = (beside x v w).ncard + 2 := by
  have one := always_of_colours hq (fun t ht => ht.1) (frame_one hx h hq qv qw vw)
  have k := h19 _ _ none (some v) hq one qv
  have e : horizontal (more q x) (some v) = some '' beside x v w ∪ {none, some w} := by
    ext o
    constructor
    · intro ho
      rcases o with _ | z
      · exact Or.inr (Or.inl rfl)
      · by_cases e : z = w
        · exact Or.inr (Or.inr (by rw [e]; rfl))
        · exact Or.inl ⟨z, ⟨ho, e⟩, rfl⟩
    · rintro (⟨z, hz, rfl⟩ | rfl | rfl)
      exacts [hz.1, orth_symm qv, vw]
  have e2 : (horizontal (more q x) (some v)).ncard = (beside x v w).ncard + 2 := by
    rw [e, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), Set.ncard_image_of_injective _ (Option.some_injective V), Set.ncard_pair (by simp)]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ (k | k)
    exacts [by simp at k, hz.2 (Option.some.inj k)]
  rw [Fintype.card_option] at k
  exact ⟨by omega, e2⟩

/-- A colouring of the other rays that misses the neighbours of `v` cannot meet all bases at `w`. -/
theorem no_select (hx : IsRays x) (h : BothZero x v w) (hc : IsColouring x (others v w) c) (h0 : ∀ z ∈ beside x v w, z ∉ c)
    (h1 : ∀ t, Exchange.IsBase x t → w ∈ t → v ∉ t → ∃ a ∈ t, a ∈ c) : False := by
  refine (h (insert v c) (col_fin hx (fun _ _ => trivial) ?_ fun t ht _ => ?_)).1 (Or.inl rfl)
  · have h0' : ∀ z ∈ c, ¬Orth x v z := fun z hz o => h0 z ⟨o, (hc.subset hz).2⟩ hz
    rintro a (rfl | ha) b (rfl | hb) o
    exacts [orth_irr hx _ o, h0' b hb o, h0' a ha (orth_symm o), col_indep hx hc ha hb o]
  · by_cases hv : v ∈ t
    · exact ⟨v, hv, Or.inl rfl⟩
    by_cases hw : w ∈ t
    · obtain ⟨a, ha, k⟩ := h1 t ht hw hv; exact ⟨a, ha, Or.inr k⟩
    · obtain ⟨a, ha, k⟩ := hit_fin hc ht fun a ha => ⟨fun e => hv (e ▸ ha), fun e => hw (e ▸ ha)⟩
      exact ⟨a, ha, Or.inr k⟩

/-- The two other rays of a base at `v` that does not contain `w`. -/
theorem base_beside (_hx : IsRays x) (new : ∀ z, ¬(Orth x v z ∧ Orth x w z)) (vw : Orth x v w) (ht : Exchange.IsBase x t) (hv : v ∈ t) :
    ∃ a b, a ∈ beside x v w ∧ b ∈ beside x v w ∧ Orth x a b ∧ ∀ z, z ∈ t ↔ z = v ∨ z = a ∨ z = b := by
  obtain ⟨a, b, va, vb, ab, -, -, all⟩ := base_at ht hv
  refine ⟨a, b, ⟨va, ?_⟩, ⟨vb, ?_⟩, ab, all⟩
  · rintro rfl; exact new b ⟨vb, ab⟩
  · rintro rfl; exact new a ⟨va, orth_symm ab⟩

theorem beside_eq [Finite V] (hx : IsRays x) (h2 : (beside x v w).ncard ≤ 2) {a b : V} (ha : a ∈ beside x v w) (hb : b ∈ beside x v w)
    (ab : Orth x a b) : beside x v w = {a, b} :=
  (Set.eq_of_subset_of_ncard_le (by rintro z (rfl | rfl) <;> assumption) (by rwa [Set.ncard_pair (hx.ne_of_orth ab)]) (Set.toFinite _)).symm

/-- **Each of the two rays lies in a base** (the single-basis argument of 056bi, section 4). -/
theorem second_at (h23 : ForcedOne.OneNeeds 23) (hU : ForcedCosts.UniqueTwenty) [Fintype V] (hx : IsRays x) (h : BothZero x v w)
    (hn : Fintype.card V ≤ 22) (new : ∀ z, ¬(Orth x v z ∧ Orth x w z)) (vw : Orth x v w) (h2 : (beside x v w).ncard ≤ 2)
    (h2' : (beside x w v).ncard ≤ 2) : ∃ t, Exchange.IsBase x t ∧ w ∈ t := by
  classical
  by_contra hno
  push Not at hno
  have hO : (others v w).ncard ≤ 20 := by
    have e : (others v w)ᶜ = {v, w} := by ext z; simp only [others, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have := Set.ncard_add_ncard_compl (others v w)
    rw [e, Set.ncard_pair (hx.ne_of_orth vw), Nat.card_eq_fintype_card] at this
    omega
  have hitV : ∀ c, IsColouring x (others v w) c → ∃ z ∈ beside x v w, z ∈ c := by
    intro c hc
    by_contra k
    push Not at k
    exact no_select hx h hc k fun t ht hw => absurd hw (hno t ht)
  have sw : others v w = others w v := by ext z; exact and_comm
  have hitW : ∀ c, IsColouring x (others v w) c → ∃ z ∈ beside x w v, z ∈ c := by
    intro c hc
    by_contra k
    push Not at k
    refine no_select hx h.symm (sw ▸ hc) k fun t ht hv _ => ?_
    obtain ⟨a, b, ha, hb, ab, all⟩ := base_beside hx new vw ht hv
    obtain ⟨z, hz, hzc⟩ := hitV c hc
    rw [beside_eq hx h2 ha hb ab] at hz
    exact ⟨z, (all z).2 (Or.inr hz), hzc⟩
  have fin : ∀ s : Set V, ∃ N : Finset V, (N : Set V) = s := fun s => ⟨Set.Finite.toFinset (s := s) (Set.toFinite _), Set.Finite.coe_toFinset _⟩
  obtain ⟨N, hN⟩ := fin (beside x v w)
  obtain ⟨N', hN'⟩ := fin (beside x w v)
  have mN : ∀ {z}, z ∈ N ↔ z ∈ beside x v w := fun {z} => by rw [← hN]; rfl
  have mN' : ∀ {z}, z ∈ N' ↔ z ∈ beside x w v := fun {z} => by rw [← hN']; rfl
  obtain ⟨p, q, hpq, e1, f1⟩ := ForcedCosts.two_of_forbid h23 hx hO (N := N) (fun z hz => beside_sub hx (mN.1 hz))
    (by rwa [← Set.ncard_coe_finset, hN]) fun c hc => by obtain ⟨z, hz, k⟩ := hitV c hc; exact ⟨z, mN.2 hz, k⟩
  obtain ⟨p', q', hpq', e2, f2⟩ := ForcedCosts.two_of_forbid h23 hx hO (N := N') (fun z hz => sw ▸ beside_sub hx (mN'.1 hz))
    (by rwa [← Set.ncard_coe_finset, hN']) fun c hc => by obtain ⟨z, hz, k⟩ := hitW c hc; exact ⟨z, mN'.2 hz, k⟩
  have hp : p'.1 = p.1 ∨ p'.1 = q.1 := (ForcedCosts.unique_pair hU (isRays_sub hx) (by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]) hpq hpq'
    f1 f2).imp (fun k => congrArg _ k.1) fun k => congrArg _ k.1
  have k1 := mN.1 (show p'.1 ∈ N by rw [e1]; simpa using hp)
  have k2 := mN'.1 (show p'.1 ∈ N' by rw [e2]; simp)
  exact new _ ⟨k1.1, k2.1⟩

/-! ### The marks -/

theorem marks_facts (h15 : Enumeration) (h16 : OnlyOne16) (h23 : ForcedOne.OneNeeds 23) (hU : ForcedCosts.UniqueTwenty) (hS : FewPairsSearch)
    [Fintype V] (hx : IsRays x) (h : BothZero x v w) (hn : Fintype.card V = 22) (new : ∀ z, ¬(Orth x v z ∧ Orth x w z)) (vw : Orth x v w)
    {q : E} (hq : IsRays (more q x)) (qv : Orth (more q x) none (some v)) (qw : Orth (more q x) none (some w))
    (h4 : (horizontal (more q x) (some v)).ncard = 4) {a b c d : V} (hv : beside x v w = {a, b}) (hw : beside x w v = {c, d}) :
    (marks x v a).Nonempty ∧ (marks x v b).Nonempty ∧ 4 ≤ (marks x v a).ncard + (marks x v b).ncard := by
  classical
  obtain ⟨k5, k3⟩ := five_contexts h15 h16 h23 hU hS hq (by rw [Fintype.card_option, hn]) (F := withFrame q x v w) (fun t ht => ht.1)
    (frame_one hx h hq qv qw vw) (v := some v) (m := some w) (orth_symm qv) vw qw h4
  -- a context is a mark or the base at `w`
  have key : ∀ s ∈ contexts (more q x) (some v) (withFrame q x v w), ∃ t, s = t.map Function.Embedding.some ∧ Exchange.IsBase x t ∧ v ∉ t := by
    rintro s ⟨⟨hs, hn⟩, hv, -⟩
    obtain ⟨t, ht, rfl⟩ := base_back hs (hn.resolve_right fun k => hv k.1)
    exact ⟨t, rfl, ht, fun k => hv (Finset.mem_map_of_mem _ k)⟩
  have side : ∀ z, Orth x v z → z = w ∨ z = a ∨ z = b := fun z hz => by
    by_cases e : z = w
    · exact Or.inl e
    · have : z ∈ beside x v w := ⟨hz, e⟩
      rw [hv] at this; exact Or.inr this
  have atW : ∀ t, Exchange.IsBase x t → w ∈ t → ∀ z, z ∈ t ↔ z = w ∨ z = c ∨ z = d := by
    intro t ht hwt
    obtain ⟨p, r, hp, hr, pr, all⟩ := base_beside hx (fun z k => new z k.symm) (orth_symm vw) ht hwt
    have e : ({p, r} : Set V) = {c, d} := by
      rw [← hw]
      refine Set.eq_of_subset_of_ncard_le (by rintro z (rfl | rfl) <;> assumption) ?_ (Set.toFinite _)
      rw [hw, Set.ncard_pair (hx.ne_of_orth pr)]
      exact (Set.ncard_insert_le _ _).trans (by simp)
    intro z
    rw [all z]
    have : z ∈ ({p, r} : Set V) ↔ z ∈ ({c, d} : Set V) := by rw [e]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rw [this]
  have lab : labels (more q x) (some v) (contexts (more q x) (some v) (withFrame q x v w)) ⊆
      some '' {z | z = w ∨ z = a ∧ (marks x v a).Nonempty ∨ z = b ∧ (marks x v b).Nonempty} := by
    rintro o ⟨ho, s, hs, hos⟩
    obtain ⟨t, rfl, ht, hvt⟩ := key s hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hos
    refine ⟨z, ?_, rfl⟩
    rcases side z ho with rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl ⟨rfl, t, ht, hz, hvt⟩), Or.inr (Or.inr ⟨rfl, t, ht, hz, hvt⟩)]
  have l3 := k3.trans (Set.ncard_le_ncard lab (Set.toFinite _))
  rw [Set.ncard_image_of_injective _ (Option.some_injective V)] at l3
  have pair : ∀ p r : V, 3 ≤ ({p, r} : Set V).ncard → False := fun p r hh => by
    have := Set.ncard_insert_le p {r}; rw [Set.ncard_singleton] at this; omega
  refine ⟨?_, ?_, ?_⟩
  · by_contra hno
    refine pair w b (l3.trans (Set.ncard_le_ncard ?_ (Set.toFinite _)))
    rintro z (e | e | e)
    exacts [Or.inl e, absurd e.2 hno, Or.inr e.1]
  · by_contra hno
    refine pair w a (l3.trans (Set.ncard_le_ncard ?_ (Set.toFinite _)))
    rintro z (e | e | e)
    exacts [Or.inl e, Or.inr e.1, absurd e.2 hno]
  · let T : Set (Finset V) := {t | Exchange.IsBase x t ∧ w ∈ t}
    have hT : T.ncard ≤ 1 := by
      rw [Set.ncard_le_one (Set.toFinite _)]
      rintro s ⟨hs, hws⟩ t ⟨ht, hwt⟩
      ext z; rw [atW s hs hws, atW t ht hwt]
    have sub : contexts (more q x) (some v) (withFrame q x v w) ⊆ (fun t : Finset V => t.map Function.Embedding.some) '' (T ∪ (marks x v a ∪ marks x v b)) := by
      intro s hs
      obtain ⟨t, rfl, ht, hvt⟩ := key s hs
      obtain ⟨-, -, o, ho, vo⟩ := hs
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 ho
      refine ⟨t, ?_, rfl⟩
      rcases side z vo with rfl | rfl | rfl
      exacts [Or.inl ⟨ht, hz⟩, Or.inr (Or.inl ⟨ht, hz, hvt⟩), Or.inr (Or.inr ⟨ht, hz, hvt⟩)]
    have c1 := Set.ncard_le_ncard sub (Set.toFinite _)
    have c2 := Set.ncard_image_le (f := fun t : Finset V => t.map Function.Embedding.some) (s := T ∪ (marks x v a ∪ marks x v b)) (Set.toFinite _)
    have c3 := Set.ncard_union_le T (marks x v a ∪ marks x v b)
    have c4 := Set.ncard_union_le (marks x v a) (marks x v b)
    omega

/-! ### From a selection to a colouring (section 4) -/

theorem Crossed.symm {a b c d : V} (C : Crossed x v w a b c d) : Crossed x w v c d a b :=
  ⟨orth_symm C.vw, fun z h => C.new z h.symm, C.wc, C.wd, C.cd, C.va, C.vb, C.ab, C.nbW, C.nbV, C.covered, C.markC, C.markD, C.markA, C.markB, C.four', C.four⟩

theorem OneLabel.symm {a b c d : V} {S : Set V} (h : OneLabel x v w a b c d S) : OneLabel x w v c d a b S :=
  ⟨h.notW, h.notV, h.indep, fun t ht h1 h2 => h.meets t ht h2 h1, h.one.symm⟩

/-- **A selection with one of the labels `a`, `b` extends with `w = 1`, `v = 0`.** -/
theorem OneLabel.colouring (hx : IsRays x) {a b c d : V} (C : Crossed x v w a b c d) {S : Set V} (h : OneLabel x v w a b c d S)
    (h1 : (a ∈ S ∨ b ∈ S) ∧ c ∉ S ∧ d ∉ S) : IsColouring x Set.univ (insert w S) := by
  have free : ∀ z ∈ S, ¬Orth x w z := by
    intro z hz o
    rcases C.nbW z o with rfl | rfl | rfl
    exacts [h.notV hz, h1.2.1 hz, h1.2.2 hz]
  refine col_fin hx (fun _ _ => trivial) ?_ fun t ht _ => ?_
  · rintro p (rfl | hp) q (rfl | hq) o
    exacts [orth_irr hx _ o, free q hq o, free p hp (orth_symm o), h.indep p hp q hq o]
  · by_cases hw : w ∈ t
    · exact ⟨w, hw, Or.inl rfl⟩
    by_cases hv : v ∈ t
    · obtain ⟨p, q, hp, hq, pq, all⟩ := base_beside hx C.new C.vw ht hv
      have : (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
        rcases (C.nbV p hp.1).resolve_left hp.2 with rfl | rfl <;> rcases (C.nbV q hq.1).resolve_left hq.2 with rfl | rfl
        exacts [absurd pq (orth_irr hx _), Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd pq (orth_irr hx _)]
      rcases h1.1 with k | k
      · exact ⟨a, (all a).2 (by tauto), Or.inr k⟩
      · exact ⟨b, (all b).2 (by tauto), Or.inr k⟩
    · obtain ⟨p, hp, k⟩ := h.meets t ht hv hw; exact ⟨p, hp, Or.inr k⟩

/-! ### The theorems -/

/-- **057zzf, section 2: the pattern.**  At most 22 rays, `v` and `w` at a right angle and both 0 in every colouring.  Then there are 22 rays, and they have
the pattern `Crossed`. -/
theorem exists_crossed (h15 : Enumeration) (h16 : OnlyOne16) (h23 : ForcedOne.OneNeeds 23) (h19 : OneDegree 19) (hU : ForcedCosts.UniqueTwenty)
    (hS : FewPairsSearch) [Fintype V] (hx : IsRays x) (vw : Orth x v w) (h : BothZero x v w) (hle : Fintype.card V ≤ 22) :
    Fintype.card V = 22 ∧ ∃ a b c d, Crossed x v w a b c d := by
  classical
  have hn : Fintype.card V = 22 := le_antisymm hle (at_least_22 h23 hx vw h)
  obtain ⟨new, q, hq, qv, qw⟩ := exists_new h23 hx vw h hle
  have wv := orth_symm vw
  have new' : ∀ z, ¬(Orth x w z ∧ Orth x v z) := fun z k => new z k.symm
  obtain ⟨n1, e1⟩ := beside_card h19 hx vw h hle hq qv qw
  obtain ⟨n2, e2⟩ := beside_card h19 hx wv h.symm hle hq qw qv
  obtain ⟨s, hs, hws⟩ := second_at h23 hU hx h hle new vw n1 n2
  obtain ⟨t, ht, hvt⟩ := second_at h23 hU hx h.symm hle new' wv n2 n1
  obtain ⟨a, b, ha, hb, ab, -⟩ := base_beside hx new vw ht hvt
  obtain ⟨c, d, hc, hd, cd, -⟩ := base_beside hx new' wv hs hws
  have ev := beside_eq hx n1 ha hb ab
  have ew := beside_eq hx n2 hc hd cd
  rw [ev, Set.ncard_pair (hx.ne_of_orth ab)] at e1
  rw [ew, Set.ncard_pair (hx.ne_of_orth cd)] at e2
  obtain ⟨m1, m2, m3⟩ := marks_facts h15 h16 h23 hU hS hx h hn new vw hq qv qw e1 ev ew
  obtain ⟨m4, m5, m6⟩ := marks_facts h15 h16 h23 hU hS hx h.symm hn new' wv hq qw qv e2 ew ev
  refine ⟨hn, a, b, c, d, vw, new, ha.1, hb.1, ab, hc.1, hd.1, cd, fun z hz => ?_, fun z hz => ?_, fun z => ?_, m1, m2, m4, m5, m3, m6⟩
  · by_cases e : z = w
    · exact Or.inl e
    · have : z ∈ beside x v w := ⟨hz, e⟩
      rw [ev] at this; exact Or.inr this
  · by_cases e : z = v
    · exact Or.inl e
    · have : z ∈ beside x w v := ⟨hz, e⟩
      rw [ew] at this; exact Or.inr this
  · -- a ray in no base can be deleted
    by_contra hno
    push Not at hno
    have hzv : v ≠ z := by rintro rfl; exact hno t ht hvt
    have hzw : w ≠ z := by rintro rfl; exact hno s hs hws
    have := at_least_22 h23 (x := fun y : ({z}ᶜ : Set V) => x y) (v := ⟨v, hzv⟩) (w := ⟨w, hzw⟩) (isRays_sub hx) vw fun c hc => by
      have hc := isColouring_image hc
      have := h _ (col_fin hx (fun _ _ => trivial) (fun p hp q hq => col_indep hx hc hp hq) fun t ht _ => hit_fin hc ht fun y hy e => hno t ht (e ▸ hy))
      exact ⟨fun k => this.1 ⟨_, k, rfl⟩, fun k => this.2 ⟨_, k, rfl⟩⟩
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at this
    have e := Set.ncard_add_ncard_compl ({z} : Set V)
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at e
    omega

/-- **057zzf, the theorem.**  Two rays `v`, `w` at a right angle that are both 0 in every colouring: at least 23 rays. -/
theorem perpendicular_zeros (h15 : Enumeration) (h16 : OnlyOne16) (h23 : ForcedOne.OneNeeds 23) (h19 : OneDegree 19)
    (hU : ForcedCosts.UniqueTwenty) (hS : FewPairsSearch) (hC : CrossedSearch) [Fintype V] (hx : IsRays x) (vw : Orth x v w) (h : BothZero x v w) :
    23 ≤ Fintype.card V := by
  by_contra hlt
  obtain ⟨hn, a, b, c, d, C⟩ := exists_crossed h15 h16 h23 h19 hU hS hx vw h (by omega)
  obtain ⟨S, hS⟩ := hC V x v w a b c d hx hn C
  rcases hS.one with k | k
  · exact (h _ (hS.colouring hx C k)).2 (Or.inl rfl)
  · exact (h _ (hS.symm.colouring hx C.symm k)).1 (Or.inl rfl)

/-- **057zzf, the second form.**  On at most 23 rays, a ray `u` that is 1 in every colouring of a list `F` of required bases lies in at least two bases of
the list. -/
theorem two_bases (h15 : Enumeration) (h16 : OnlyOne16) (h23 : ForcedOne.OneNeeds 23) (h19 : OneDegree 19)
    (hU : ForcedCosts.UniqueTwenty) (hS : FewPairsSearch) (hC : CrossedSearch) [Fintype V] (hx : IsRays x) (hn : Fintype.card V ≤ 23)
    {F : Set (Finset V)} (hF : ∀ t ∈ F, Exchange.IsBase x t) (hu : ∀ c, Colours x F c → u ∈ c) : 2 ≤ {t | t ∈ F ∧ u ∈ t}.ncard := by
  classical
  by_contra hlt
  have c22 : Fintype.card ({u}ᶜ : Set V) ≤ 22 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have e := Set.ncard_add_ncard_compl ({u} : Set V)
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at e
    omega
  have hy : IsRays (fun z : ({u}ᶜ : Set V) => x z) := isRays_sub hx
  -- a colouring of the other rays misses some base at `u`
  have key : ∀ c, IsColouring (fun z : ({u}ᶜ : Set V) => x z) Set.univ c → ∃ t ∈ F, u ∈ t ∧ ∀ z : ({u}ᶜ : Set V), z ∈ c → z.1 ∉ t := by
    intro c hc
    by_contra hno
    push Not at hno
    have hc := isColouring_image hc
    exact hc.subset (hu _ ⟨fun p hp q hq => col_indep hx hc hp hq, fun t ht => by
      by_cases k : u ∈ t
      · obtain ⟨z, hz, k'⟩ := hno t ht k; exact ⟨z, k', z, hz, rfl⟩
      · exact hit_fin hc (hF t ht) fun z hz e => k (e ▸ hz)⟩) rfl
  obtain ⟨c, hc⟩ : ∃ c, IsColouring (fun z : ({u}ᶜ : Set V) => x z) Set.univ c := by
    by_contra k
    push Not at k
    have hne : Nonempty ({u}ᶜ : Set V) := by
      by_contra e
      exact k ∅ ⟨fun _ _ => trivial, by simp, fun T _ _ => (e ⟨T 0⟩).elim⟩
    have := h23 _ _ hne.some hy fun c hc => absurd hc (k c)
    omega
  obtain ⟨t, ht, hut, -⟩ := key c hc
  have only : ∀ s ∈ F, u ∈ s → s = t := by
    intro s hs hus
    by_contra hst
    refine hlt ?_
    rw [← Set.ncard_pair hst]
    exact Set.ncard_le_ncard (by rintro z (rfl | rfl) <;> exact ⟨by assumption, by assumption⟩) (Set.toFinite _)
  obtain ⟨v, w, uv, uw, vw, hv, hw, -⟩ := base_at (hF t ht) hut
  have := perpendicular_zeros h15 h16 h23 h19 hU hS hC (x := fun z : ({u}ᶜ : Set V) => x z) (v := ⟨v, hor_ne hx uv⟩) (w := ⟨w, hor_ne hx uw⟩) hy vw fun c hc => by
    obtain ⟨s, hs, hus, k⟩ := key c hc
    obtain rfl := only s hs hus
    exact ⟨fun h => k _ h hv, fun h => k _ h hw⟩
  omega

end ForcedOne24
