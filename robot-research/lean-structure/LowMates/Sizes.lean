import LowMates.Cover

/-! # Numbers (math-model 051k, section 1) -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide ClosedNeighbourhood

namespace LowMates

variable {V : Type} {x : V → E} {u a b w : V} {G : SimpleGraph V}

/-- The set of all mates of `u`. -/
def mates (x : V → E) (u : V) : Set V := {a | ∃ b, Mates x u a b}

/-- Every mate has at least three neighbours. -/
def MatesAtLeast (x : V → E) (u : V) (d : ℕ) : Prop := ∀ a b, Mates x u a b → d ≤ (horizontal x a).ncard

/-- **The degree of a mate** is the number of its contacts and two. -/
theorem degree_eq [Finite V] (hx : IsRays x) (m : Mates x u a b) : (horizontal x a).ncard = (contacts x u a).ncard + 2 := by
  have e : horizontal x a = contacts x u a ∪ {u, b} := by
    ext w
    constructor
    · intro o
      rcases neighbour_cases hx m o with k | k | k
      exacts [Or.inr (Or.inl k), Or.inr (Or.inr k), Or.inl k]
    · rintro (k | rfl | rfl)
      exacts [k.2, orth_symm m.left, m.orth]
  rw [e, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), Set.ncard_pair (m.symm.ne_left hx).symm]
  refine Set.disjoint_left.2 fun w hw => ?_
  rintro (rfl | rfl)
  exacts [self_not_rest hw.1, m.symm.not_rest hw.1]

/-- **`A_i`, `B_i` have one or two members**, two at a shared mate. -/
theorem contacts_card [Finite V] (hx : IsRays x) (hd : MatesAtMost x u 4) (h3 : MatesAtLeast x u 3) (m : Mates x u a b) :
    1 ≤ (contacts x u a).ncard ∧ (contacts x u a).ncard ≤ 2 ∧ (Shared x u a → (contacts x u a).ncard = 2) := by
  have h1 := degree_eq hx m
  have h2 := hd a b m
  have h3 := h3 a b m
  refine ⟨by omega, by omega, ?_⟩
  rintro ⟨p, q, pu, qu, ap, aq, pq⟩
  obtain ⟨hp, hq⟩ := second_base hx m pu qu ap aq pq
  have := Set.ncard_le_ncard (show {p, q} ⊆ contacts x u a by rintro w (rfl | rfl) <;> assumption) (Set.toFinite _)
  rw [Set.ncard_pair (hx.ne_of_orth pq)] at this
  omega

variable [Fintype V]

theorem base_through [DecidableEq V] {t : Finset V} (ht : t ∈ Cutting.through x u) (ha : a ∈ t) (hu : a ≠ u) :
    ∃ b, Mates x u a b ∧ t = {u, a, b} := by
  obtain ⟨hb, ut⟩ := mem_through.1 ht
  obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := triple_of_isBase hb
  have qp := orth_symm pq; have rp := orth_symm pr; have rq := orth_symm qr
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha ut
  rcases ha with rfl | rfl | rfl <;> rcases ut with rfl | rfl | rfl <;> first
    | exact absurd rfl hu
    | exact ⟨p, ⟨by assumption, by assumption, by assumption⟩, by ext; simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto⟩
    | exact ⟨q, ⟨by assumption, by assumption, by assumption⟩, by ext; simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto⟩
    | exact ⟨r, ⟨by assumption, by assumption, by assumption⟩, by ext; simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto⟩

theorem mates_through (hx : IsRays x) [DecidableEq V] (m : Mates x u a b) : {u, a, b} ∈ Cutting.through x u :=
  mem_through.2 ⟨isBase_triple hx m.left m.right m.orth, by simp⟩

/-- `k` bases through `u` have `2 k` mates. -/
theorem card_mates_of (hx : IsRays x) [DecidableEq V] (F : Finset (Finset V)) (hF : F ⊆ Cutting.through x u) :
    (F.biUnion fun t => t.erase u).card = 2 * F.card := by
  rw [Finset.card_biUnion, Finset.sum_const_nat (m := 2), mul_comm]
  · intro t ht
    obtain ⟨hb, hu⟩ := mem_through.1 (hF ht)
    rw [Finset.card_erase_of_mem hu, hb.card_eq]
  · intro s hs t ht hst
    refine Finset.disjoint_left.2 fun h h1 h2 => hst ?_
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h1
    obtain ⟨b, m, rfl⟩ := base_through (hF hs) h4 h3
    obtain ⟨b', m', rfl⟩ := base_through (hF ht) (Finset.mem_of_mem_erase h2) h3
    rw [m.unique hx m']

theorem mates_card (hx : IsRays x) : (mates x u).ncard = 2 * (Cutting.through x u).card := by
  classical
  rw [← card_mates_of hx _ subset_rfl, ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_erase]
  constructor
  · rintro ⟨b, m⟩; exact ⟨_, mates_through hx m, m.ne_left hx, by simp⟩
  · rintro ⟨t, ht, h1, h2⟩
    obtain ⟨b, m, -⟩ := base_through ht h2 h1
    exact ⟨b, m⟩

theorem doubly_card (hx : IsRays x) : {a | Doubly x u a}.ncard = 2 * doublyCount x u := by
  classical
  unfold doublyCount
  rw [← card_mates_of hx _ (Finset.filter_subset _ _), ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, m, h1, h2⟩
    refine ⟨_, ⟨mates_through hx m, fun w hw hu => ?_⟩, m.ne_left hx, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [absurd rfl hu, h1, h2]
  · rintro ⟨t, ⟨ht, hs⟩, h1, h2⟩
    obtain ⟨b, m, rfl⟩ := base_through ht h2 h1
    exact ⟨b, m, hs a h2 h1, hs b (by simp) (m.symm.ne_left hx)⟩

/-- **`n = 1 + 2 r + |R|`.** -/
theorem card_eq (hx : IsRays x) (u : V) : Fintype.card V = 1 + 2 * (Cutting.through x u).card + (rest x u).ncard := by
  have e : (Set.univ : Set V) = ({u} ∪ mates x u) ∪ rest x u := by
    ext w
    simp only [Set.mem_univ, true_iff]
    rcases ray_cases x u w with k | k | k
    exacts [Or.inl (Or.inl k), Or.inl (Or.inr k), Or.inr k]
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, e, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton, mates_card hx]
  · exact Set.disjoint_left.2 fun w hw ⟨b, m⟩ => m.ne_left hx hw
  · refine Set.disjoint_left.2 fun w hw hr => ?_
    rcases hw with rfl | ⟨b, m⟩
    exacts [self_not_rest hr, m.not_rest hr]

/-- **`m ≥ 2 r + 2 c`**, and more precisely `m` is at least the number of all contacts. -/
theorem rest_card (hx : IsRays x) (hd : MatesAtMost x u 4) (h3 : MatesAtLeast x u 3) :
    2 * (Cutting.through x u).card + 2 * doublyCount x u ≤ (rest x u).ncard := by
  classical
  let M := (mates x u).toFinite.toFinset
  let D := {a | Doubly x u a}.toFinite.toFinset
  have hM : ∀ {a}, a ∈ M ↔ ∃ b, Mates x u a b := fun {a} => Set.Finite.mem_toFinset _
  have hD : ∀ {a}, a ∈ D ↔ Doubly x u a := fun {a} => Set.Finite.mem_toFinset _
  have hDM : D ⊆ M := fun a ha => by obtain ⟨b, m, -⟩ := hD.1 ha; exact hM.2 ⟨b, m⟩
  let C : V → Finset V := fun a => (contacts x u a).toFinite.toFinset
  have h1 : (M.biUnion C).card ≤ (rest x u).ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun w hw => ?_) (Set.toFinite _)
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hw)
    exact ((Set.Finite.mem_toFinset _).1 ha).1
  rw [Finset.card_biUnion] at h1
  · have h2 : M.card + D.card ≤ ∑ a ∈ M, (C a).card := by
      have : M.card + D.card = ∑ a ∈ M, (1 + if a ∈ D then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hDM]
      rw [this]
      refine Finset.sum_le_sum fun a ha => ?_
      obtain ⟨b, m⟩ := hM.1 ha
      obtain ⟨k1, -, k3⟩ := contacts_card hx hd h3 m
      rw [← Set.ncard_eq_toFinset_card]
      split_ifs with k
      · obtain ⟨-, -, s, -⟩ := hD.1 k; rw [k3 s]
      · exact k1
    have h4 : M.card = 2 * (Cutting.through x u).card := by rw [← mates_card hx, Set.ncard_eq_toFinset_card]
    have h5 : D.card = 2 * doublyCount x u := by rw [← doubly_card hx, Set.ncard_eq_toFinset_card]
    omega
  · intro a ha b hb hab
    obtain ⟨a', m⟩ := hM.1 ha
    obtain ⟨b', m'⟩ := hM.1 hb
    exact Finset.disjoint_left.2 fun w h1 h2 => hab (contacts_disjoint hx m m' ((Set.Finite.mem_toFinset _).1 h1) ((Set.Finite.mem_toFinset _).1 h2))

theorem doublyCount_le : doublyCount x u ≤ (Cutting.through x u).card := by
  classical exact Finset.card_filter_le _ _

/-- **`4 r + 2 c ≤ n - 1`** for a cover, any number of rays. -/
theorem IsCover.counts (hx : IsRays x) (hd : MatesAtMost x u 4) (h : IsCover x u G) :
    4 * (Cutting.through x u).card + 2 * doublyCount x u + 1 ≤ Fintype.card V := by
  have := rest_card hx hd fun a b m => (h.degree hx (m.ne_left hx)).trans (Set.ncard_le_ncard (fun v hv => h.sub _ _ hv) (Set.toFinite _))
  have := card_eq hx u
  omega

/-! ### Directly from the two assumptions -/

omit [Fintype V] in
/-- **Every ray except `u` is in a base** (assumption 1). -/
theorem LeastOne.in_base (h : LeastOne x u) (hw : w ≠ u) : ∃ T, IsBase x T ∧ ∃ i, T i = w := by
  by_contra hn
  push Not at hn
  obtain ⟨c, hc, hu⟩ := h.drop w hw
  exact hu (h.one c ⟨Set.subset_univ _, hc.not_orth, fun T hT _ => hc.meets T hT (hn T hT)⟩)

/-- **Every ray except `u` has degree at least three** (assumption 1): "a degree-two ray can always be restored from its mates". -/
theorem LeastOne.degree (hx : IsRays x) (h : LeastOne x u) (hw : w ≠ u) : 3 ≤ (horizontal x w).ncard := by
  classical
  by_contra hlt
  obtain ⟨T, hT, i, rfl⟩ := h.in_base hw
  obtain ⟨j, k, ij, ik, jk, all⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k := by
    clear * -; revert i; decide
  have two : ∀ v, Orth x (T i) v → v = T j ∨ v = T k := by
    intro v hv
    by_contra hv'
    push Not at hv'
    have hs : (({v, T j, T k} : Finset V) : Set V) ⊆ horizontal x (T i) := by
      intro t ht
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      exacts [hv, hT i j ij, hT i k ik]
    have := Set.ncard_le_ncard hs (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_eq_three.2 ⟨v, T j, T k, hv'.1, hv'.2, hx.ne_of_orth (hT j k jk), rfl⟩] at this
    exact hlt this
  obtain ⟨c, hc, hu⟩ := h.drop _ hw
  have out : T i ∉ c := fun k => hc.subset k rfl
  let c' := if T j ∈ c ∨ T k ∈ c then c else insert (T i) c
  have hc' : IsColouring x Set.univ c' := by
    refine col_mk (Set.subset_univ _) ?_ ?_
    · by_cases hjk : T j ∈ c ∨ T k ∈ c
      · simp only [c', ite_eq_left hjk]; exact fun a ha b hb => col_indep hx hc ha hb
      · simp only [c', ite_eq_right hjk]
        push Not at hjk
        have iso : ∀ v ∈ c, ¬Orth x (T i) v := by
          intro v hv o
          rcases two v o with rfl | rfl
          exacts [hjk.1 hv, hjk.2 hv]
        rintro a (rfl | ha) b (rfl | hb) o
        exacts [orth_irr hx _ o, iso b hb o, iso a ha (orth_symm o), col_indep hx hc ha hb o]
    · have sub : c ⊆ c' := by
        by_cases hjk : T j ∈ c ∨ T k ∈ c
        · simp only [c', ite_eq_left hjk]; exact subset_rfl
        · simp only [c', ite_eq_right hjk]; exact Set.subset_insert _ _
      have key : ∀ {b d}, Orth x (T i) b → Orth x (T i) d → Orth x b d → T i ∈ c' ∨ b ∈ c' ∨ d ∈ c' := by
        intro b d h1 h2 h3
        by_cases hjk : T j ∈ c ∨ T k ∈ c
        · have := hx.ne_of_orth h3
          rcases two b h1 with rfl | rfl <;> rcases two d h2 with rfl | rfl
          · exact absurd rfl this
          · exact Or.inr (hjk.imp (fun h => sub h) fun h => sub h)
          · exact Or.inr (hjk.symm.imp (fun h => sub h) fun h => sub h)
          · exact absurd rfl this
        · simp only [c', ite_eq_right hjk]; exact Or.inl (Or.inl rfl)
      intro a b d _ _ _ ab ad bd
      by_cases ha : a = T i
      · subst ha; exact key ab ad bd
      by_cases hb : b = T i
      · subst hb; have := key (orth_symm ab) bd ad; tauto
      by_cases hd : d = T i
      · subst hd; have := key (orth_symm ad) (orth_symm bd) ab; tauto
      exact (col_hit hc ha hb hd ab ad bd).imp (fun h => sub h) (Or.imp (fun h => sub h) fun h => sub h)
  have := h.one c' hc'
  by_cases hjk : T j ∈ c ∨ T k ∈ c
  · simp only [c', ite_eq_left hjk] at this; exact hu this
  · simp only [c', ite_eq_right hjk] at this
    rcases this with k | k
    exacts [hw k.symm, hu k]

/-- **Section 1 in numbers**: `4 r + 2 c ≤ n - 1`. -/
theorem LeastOne.counts (hx : IsRays x) (hd : MatesAtMost x u 4) (h : LeastOne x u) :
    4 * (Cutting.through x u).card + 2 * doublyCount x u + 1 ≤ Fintype.card V := by
  have := rest_card hx hd fun a b m => h.degree hx (m.ne_left hx)
  have := card_eq hx u
  omega

/-- **The theorem of 051k**: 24 rays, `u` cannot be 0 but can after deleting any other ray, all mates of `u` have degree at most
four.  Then there are at most two bases through `u`, or three, and in none of them both mates are shared. -/
theorem degree_four (hS : CoverSearch 24) (hx : IsRays x) (hn : Fintype.card V = 24) (hu : LeastOne x u) (hd : MatesAtMost x u 4) :
    (Cutting.through x u).card ≤ 2 ∨ (Cutting.through x u).card = 3 ∧ doublyCount x u = 0 := by
  obtain ⟨G, hG⟩ := exists_cover hx hd hu
  have h1 := hS V x u G hx hn hd hG
  have h2 := hu.counts hx hd
  have h3 := doublyCount_le (x := x) (u := u)
  rw [hn] at h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h1
  omega

end LowMates
