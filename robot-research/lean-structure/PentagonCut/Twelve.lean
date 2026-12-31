import PentagonCut.Graph
import NineCuts.Six

/-!
# Twelve bases (055b)

`sixBases : SixBases` comes from the library `NineCuts` (027h).
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace PentagonCut

/-- 027h, section 1. -/
theorem sixBases : SixBases := fun _ _ _ _ _ hx hF h6 h => NineCuts.six_bases hx hF h6 h

variable {V : Type} [Fintype V] {x : V → E} {c : Fin 5 → V} {A B : Set V}

/-- **055b, section 1, for any number of bases**: if one side has at most three bases, the other has at least ten. -/
theorem IsCut.three_ten (hT : ThreeTriangles) (hK : RayCritical x) (h : IsCut x c A B) (hc : IsPentagon x c) (h3 : (side x c A).card ≤ 3) :
    10 ≤ (side x c B).card := by
  classical
  have hx := hK.rays
  let U : Set V := {v | v ∈ A ∨ ∃ i, v = c i}
  have hcU : ∀ i, c i ∈ U := fun i => Or.inr ⟨i, rfl⟩
  obtain ⟨L, hL, hG⟩ := exists_list (U := U) hx hc hcU (F := side x c A) fun t => mem_side
  have row := fun S => gRow_iff (x := x) hcU L S
  rw [hL] at row
  obtain ⟨n0, n1, n2, n3⟩ := hT _ _ _ L hG (by rw [← card_up, hL]; exact h3)
  simp only [row] at n0 n1 n2 n3
  have dR := fun S h1 h2 => disjoint_rows hK h hc (S := S) h1 h2
  -- the rows of the other side have a common vertex
  obtain ⟨k, hk⟩ : ∃ k, ∀ S, Row x c (side x c B) S → k ∈ S := by
    have d : ∀ S : Finset (Fin 5), (∀ i ∈ S, i + 1 ∉ S) → S = ∅ ∨ (∃ i, S = {i}) ∨ ∃ i, S = {i, i + 2} := by decide +kernel
    have shape : ∀ S, Row x c (side x c B) S → (∃ i, S = {i} ∧ ¬Row x c (side x c A) {i}) ∨ ∃ i, S = {i, i + 2} ∧ ¬Row x c (side x c A) {i, i + 2} := by
      intro S hS
      rcases d S (hS.indep hc) with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (dR _ n0 hS).elim
      · exact Or.inl ⟨i, rfl, fun h => dR _ h hS⟩
      · exact Or.inr ⟨i, rfl, fun h => dR _ h hS⟩
    by_cases hs : ∃ i, ¬Row x c (side x c A) {i}
    · obtain ⟨k, hk⟩ := hs
      refine ⟨k, fun S hS => ?_⟩
      rcases shape S hS with ⟨i, rfl, hi⟩ | ⟨i, rfl, hi⟩
      · rw [n1 k i hk hi]; simp
      · rcases n3 k i hk hi with rfl | rfl <;> simp
    · by_cases hp : ∃ i, ¬Row x c (side x c A) {i, i + 2}
      · obtain ⟨k, hk⟩ := hp
        refine ⟨k, fun S hS => ?_⟩
        rcases shape S hS with ⟨i, rfl, hi⟩ | ⟨i, rfl, hi⟩
        · exact absurd ⟨i, hi⟩ hs
        · rw [n2 k i hk hi]; simp
      · refine ⟨0, fun S hS => ?_⟩
        rcases shape S hS with ⟨i, rfl, hi⟩ | ⟨i, rfl, hi⟩
        · exact absurd ⟨i, hi⟩ hs
        · exact absurd ⟨i, hi⟩ hp
  refine forced_one_ten hx side_base (v := c k) fun s s1 s2 => ?_
  have := hk (Finset.univ.filter fun i => c i ∈ s) ⟨s, s1, s2, fun i => by simp⟩
  exact (Finset.mem_filter.1 this).2

/-- An edge of the pentagon is not in bases of both sides. -/
theorem IsCut.edge_once (h : IsCut x c A B) (hx : IsRays x) (hc : IsPentagon x c) (i : Fin 5) :
    ¬(EdgeIn c (side x c A) i ∧ EdgeIn c (side x c B) i) := fun ⟨⟨t, ht, h1, h2⟩, ⟨t', ht', h3, h4⟩⟩ => by
  have d : ∀ i : Fin 5, i ≠ i + 1 := by decide
  by_cases e : t = t'
  · subst e
    rcases h.side_or hx hc (side_base t ht) with h' | h'
    · exact h'.2 ht'
    · exact h'.2 ht
  · exact hc.ne (d i) (SevenApart.triangle_share (SevenApart.noSquare hx) (side_base t ht) (side_base t' ht') e h1 h2 h3 h4)

theorem single_on (h6 : SixBases) (hS : SixSingleton) (hx : IsRays x) (hc : IsPentagon x c) (A : Set V) (h : (side x c A).card ≤ 6) :
    ∃ i, Single x c (side x c A) i :=
  six_single_on h6 hS hx hc {v | v ∈ A ∨ ∃ i, v = c i} (fun _ => mem_side) h

/-- **055b, section 2, the extra condition**: five bases on the side `A`, all its singleton rows extend and exactly three pair rows fail.  Then each of
these pairs extends over any three bases of `A`. -/
theorem IsCut.special (h6 : SixBases) (hK : RayCritical x) (h : IsCut x c A B) (hc : IsPentagon x c) (hB : (side x c B).card = 7)
    (hs : ∀ i, Single x c (side x c A) i) (h3 : {i | ¬Pair x c (side x c A) i}.ncard = 3) (i : Fin 5) (hi : ¬Pair x c (side x c A) i)
    {L : Finset (Finset V)} (hL : L ⊆ side x c A) (hL3 : L.card = 3) : Pair x c L i := by
  classical
  have hx := hK.rays
  have rB := sideRules h6 hx hc (F := side x c B) side_base
  have nS : ∀ i, ¬Single x c (side x c B) i := fun i h' => disjoint_rows hK h hc (hs i) h'
  have sub : ∀ i, Pair x c (side x c B) i → ¬Pair x c (side x c A) i := fun i h1 h2 => disjoint_rows hK h hc h2 h1
  -- the permitted pairs of `B` cover the five vertices
  have cov : ∀ i, Pair x c (side x c B) i ∨ Pair x c (side x c B) (i + 3) := fun i => (rB.some_row i (by omega)).resolve_left (nS i)
  have one : ∀ i, 1 ≤ mult (side x c B) (c i) := fun i => by
    by_contra h0
    have h0 : mult (side x c B) (c i) = 0 := by omega
    rcases cov i with h' | h'
    · exact nS _ (rB.drop_left i h' h0)
    · exact nS _ (rB.drop_right (i + 3) h' (by rw [i32]; exact h0))
  have d : ∀ M N : Finset (Fin 5), M.card = 3 → N ⊆ M → (∀ i, i ∈ N ∨ i + 3 ∈ N) → ∀ i ∈ M, i + 3 ∉ N ∨ i + 2 ∉ N := by decide +kernel
  have key := d (Finset.univ.filter fun i => ¬Pair x c (side x c A) i) (Finset.univ.filter fun i => Pair x c (side x c B) i)
    (by rw [← h3, Set.ncard_eq_toFinset_card']; congr 1; ext i; simp) (fun i hi => by
      rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, sub i hi.2⟩) (fun i => by simpa using cov i) i (by simpa using hi)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at key
  have c6 : cap 6 = 49 / 64 := rfl
  have big : 1 - lap x c i ≤ 49 / 64 := by
    rw [← c6]
    rcases key with h' | h'
    · have := one i
      exact (rB.only_right i (nS i) h').trans (cap_mono (by omega))
    · have := one (i + 2)
      have e := rB.only_left (i + 2) (nS _) h'
      rw [i23] at e
      exact e.trans (cap_mono (by omega))
  by_contra hcon
  have := (sideRules h6 hx hc (F := L) fun t ht => side_base t (hL ht)).no_pair i hcon
  have h5 := cap_mono (show L.card - mult L (c i) - mult L (c (i + 2)) ≤ 3 by omega)
  have c3 : cap 3 = 1 / 5 := rfl
  rw [c3] at h5
  linarith

/-- Twelve bases: no side has four or five. -/
theorem IsCut.not_four_five (h6 : SixBases) (hS : SixSingleton) (hT : TwelveSearch) (hK : RayCritical x) (h : IsCut x c A B) (hc : IsPentagon x c)
    (h12 : (bases x).card = 12) (h45 : (side x c A).card = 4 ∨ (side x c A).card = 5) : False := by
  classical
  have hx := hK.rays
  let U : Set V := {v | v ∈ A ∨ ∃ i, v = c i}
  have hcU : ∀ i, c i ∈ U := fun i => Or.inr ⟨i, rfl⟩
  obtain ⟨L, hL, hG⟩ := exists_list (U := U) hx hc hcU (F := side x c A) fun t => mem_side
  have row : ∀ S, GRow (inside x U) (fun i => ⟨c i, hcU i⟩) L S = Row x c (side x c A) S := fun S => by rw [← hL]; exact propext (gRow_iff hcU L S)
  have crd : L.card = (side x c A).card := by rw [← hL, card_up]
  have mul : ∀ i, mult L (⟨c i, hcU i⟩ : {v // v ∈ U}) = mult (side x c A) (c i) := fun i => by rw [← hL]; exact (mult_up L ⟨c i, hcU i⟩).symm
  have edg : EdgeIn (fun i => (⟨c i, hcU i⟩ : {v // v ∈ U})) L = EdgeIn c (side x c A) := by
    funext i; rw [← hL]; exact propext (edge_up hcU L i)
  have sum := h.count_bases hx hc
  have rA := sideRules h6 hx hc (F := side x c A) side_base
  have rB := sideRules h6 hx hc (F := side x c B) side_base
  refine hT {v // v ∈ U} (inside x U) (fun i => ⟨c i, hcU i⟩) L (lap x c) (side x c B).card (fun i => mult (side x c B) (c i)) (EdgeIn c (side x c B))
    (Single x c (side x c B)) (Pair x c (side x c B)) hG (by rwa [crd]) (fun v hv => ?_) (lap_pos hx hc) (lap_lt_one hx hc) (lap_rel hx hc)
    (by rw [crd]; omega) ?_ rB ?_ (sideCounts hx hc side_base) ?_ (fun i => ?_) ?_ ?_ ?_ ?_ ?_
  · have hvA : v.1 ∈ A := v.2.resolve_right fun ⟨i, hi⟩ => hv i (Subtype.ext hi)
    obtain ⟨t, ht, hvt⟩ := h.in_base hK hc hvA
    obtain ⟨d, hdt, hvd, hdU⟩ := h.degree hK hvA ht hvt
    refine ⟨?_, ?_, ?_⟩
    · rw [← hL] at ht
      obtain ⟨s, hs, rfl⟩ := mem_up.1 ht
      exact ⟨s, hs, mem_map_sub.1 hvt⟩
    · have h1 := h.count_mult hx hc v.1
      have h2 := miss_nine hK v.1
      have h3 := mult_up L v
      rw [hL] at h3
      omega
    · obtain ⟨p, q, h1, h2, h3, rfl⟩ := tri_mem (side_base t ht) hvt
      have tU := (mem_side.1 ht).2
      have dp : p ≠ d := fun e => hdt (by simp [e])
      have dq : q ≠ d := fun e => hdt (by simp [e])
      have dv : v.1 ≠ d := fun e => hdt (by simp [e])
      exact ⟨⟨p, tU p (by simp)⟩, ⟨q, tU q (by simp)⟩, ⟨d, hdU⟩, fun e => h3.ne (congrArg Subtype.val e), fun e => dp (congrArg Subtype.val e),
        fun e => dq (congrArg Subtype.val e), h1, h2, ⟨dv, hvd⟩⟩
  · simp only [mul, edg, row, crd]; exact rA
  · simp only [mul, edg, crd]; exact sideCounts hx hc side_base
  · intro i; rw [edg]; exact h.edge_once hx hc i
  · rw [mul]
    have h1 := h.count_mult hx hc (c i)
    have h2 := in_some_base hK (c i)
    have h3 := miss_nine hK (c i)
    constructor <;> omega
  · intro i; rw [row]; exact fun h' => disjoint_rows hK h hc h'.1 h'.2
  · intro i; rw [row]; exact fun h' => disjoint_rows hK h hc h'.1 h'.2
  · simp only [row]; exact single_on h6 hS hx hc A (by omega)
  · by_contra hcon
    push Not at hcon
    obtain ⟨n1, i, hi⟩ := hcon
    have hi : mult (side x c B) (c i) = 0 := by omega
    have h3 := miss_nine hK (c i)
    have h1 := h.count_mult hx hc (c i)
    rcases rB.some_row i (by omega) with h' | h' | h'
    · exact n1 i h'
    · exact n1 _ (rB.drop_left i h' hi)
    · exact n1 _ (rB.drop_right (i + 3) h' (by rw [i32]; exact hi))
  · intro h5 hs h3 i hi M hM hM3
    simp only [row] at hs h3 hi
    refine (gRow_iff hcU M _).2 (h.special h6 hK hc (by omega) hs h3 i hi (L := up M) ?_ (by rw [card_up]; exact hM3))
    rw [← hL]
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_up.1 ht
    exact mem_up.2 ⟨s, hM hs, rfl⟩

/-- Twelve bases: not six and six. -/
theorem IsCut.not_six (h6 : SixBases) (hS : SixSingleton) (hK : RayCritical x) (h : IsCut x c A B) (hc : IsPentagon x c)
    (h12 : (bases x).card = 12) : (side x c A).card ≠ 6 := fun hA => by
  have hx := hK.rays
  have sum := h.count_bases hx hc
  have hB : (side x c B).card = 6 := by omega
  have rA := sideRules h6 hx hc (F := side x c A) side_base
  have rB := sideRules h6 hx hc (F := side x c B) side_base
  rw [hA] at rA
  rw [hB] at rB
  obtain ⟨i, hi⟩ := single_on h6 hS hx hc A hA.le
  obtain ⟨j, hj⟩ := single_on h6 hS hx hc B hB.le
  rcases six_six rA rB (lap_pos hx hc) (lap_lt_one hx hc) (lap_rel hx hc) (fun i => by
      have h1 := h.count_mult hx hc (c i)
      have h2 := in_some_base hK (c i)
      omega) (fun i h' => disjoint_rows hK h hc h'.1 h'.2) (fun i h' => disjoint_rows hK h hc h'.1 h'.2) with h' | h'
  · exact h' i hi
  · exact h' j hj

/-- **Twelve bases: every cut has sides with two and ten bases.** -/
theorem IsCut.two_ten (h6 : SixBases) (hS : SixSingleton) (h3 : ThreeTriangles) (hT : TwelveSearch) (hK : RayCritical x) (h : IsCut x c A B)
    (hc : IsPentagon x c) (h12 : (bases x).card = 12) :
    ((side x c A).card = 2 ∧ (side x c B).card = 10) ∨ ((side x c A).card = 10 ∧ (side x c B).card = 2) := by
  have sum := h.count_bases hK.rays hc
  have key : ∀ A B : Set V, IsCut x c A B → (side x c A).card + (side x c B).card = 12 → (side x c A).card ≤ 6 → (side x c A).card = 2 := by
    intro A B h sum hle
    have h2 := h.two_le hK hc
    have hn := h.not_six h6 hS hK hc h12
    have hm := h.not_four_five h6 hS hT hK hc h12
    have h10 := h.three_ten h3 hK hc
    by_contra hne
    have : (side x c A).card = 3 ∨ (side x c A).card = 4 ∨ (side x c A).card = 5 := by omega
    rcases this with h' | h' | h'
    · have := h10 h'.le; omega
    · exact hm (Or.inl h')
    · exact hm (Or.inr h')
  rcases le_total (side x c A).card 6 with hle | hle
  · have := key A B h (by omega) hle; omega
  · have := key B A h.symm (by omega) (by omega); omega

/-! ### Two components -/

/-- The rays off the pentagon in the components with `p`. -/
def part (x : V → E) (c : Fin 5 → V) (p : (rest x c).ConnectedComponent → Prop) : Set V :=
  {v | ∃ h : ∀ i, v ≠ c i, p ((rest x c).connectedComponentMk ⟨v, h⟩)}

omit [Fintype V] in
theorem part_cut {p : (rest x c).ConnectedComponent → Prop} (h1 : ∃ K, p K) (h2 : ∃ K, ¬p K) : IsCut x c (part x c p) (part x c fun K => ¬p K) where
  left := by
    obtain ⟨K, hK⟩ := h1
    induction K using SimpleGraph.ConnectedComponent.ind with | _ v => exact ⟨v.1, v.2, hK⟩
  right := by
    obtain ⟨K, hK⟩ := h2
    induction K using SimpleGraph.ConnectedComponent.ind with | _ v => exact ⟨v.1, v.2, hK⟩
  cover v := by
    by_cases hv : ∃ i, v = c i
    · exact Or.inr (Or.inr hv)
    · push Not at hv
      by_cases hp : p ((rest x c).connectedComponentMk ⟨v, hv⟩)
      · exact Or.inl ⟨hv, hp⟩
      · exact Or.inr (Or.inl ⟨hv, hp⟩)
  off_left := fun v ⟨hv, hp⟩ => ⟨fun ⟨_, h⟩ => h hp, hv⟩
  off_right := fun v ⟨hv, _⟩ => hv
  cross := fun a ⟨ha, hpa⟩ b ⟨hb, hpb⟩ hab => by
    refine hpb ?_
    rwa [← SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (show (rest x c).Adj ⟨a, ha⟩ ⟨b, hb⟩ from
      ⟨fun e => hpb (by subst e; exact hpa), hab⟩))]

/-- **Twelve bases: exactly two components.** -/
theorem two_components (h6 : SixBases) (hS : SixSingleton) (h3 : ThreeTriangles) (hT : TwelveSearch) (hK : RayCritical x) (hc : IsPentagon x c)
    (h12 : (bases x).card = 12) (hcon : ¬(rest x c).Connected) : Nat.card (rest x c).ConnectedComponent = 2 := by
  classical
  have hx := hK.rays
  obtain ⟨A, B, h⟩ := exists_cut hK hc hcon
  obtain ⟨a, ha⟩ := h.left
  obtain ⟨b, hb⟩ := h.right
  -- two different components
  have hab : ∃ K₁ K₂ : (rest x c).ConnectedComponent, K₁ ≠ K₂ := by
    by_contra hall
    push Not at hall
    have : Nonempty {v // ∀ i, v ≠ c i} := ⟨⟨a, (h.off_left a ha).2⟩⟩
    exact hcon ⟨fun u v => SimpleGraph.ConnectedComponent.exact (hall _ _)⟩
  obtain ⟨K₁, K₂, h12'⟩ := hab
  refine Nat.card_eq_two_iff.2 ⟨K₁, K₂, h12', Set.eq_univ_of_forall fun K₃ => ?_⟩
  by_contra hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  have c1 := part_cut (x := x) (c := c) (p := fun K => K = K₁) ⟨K₁, rfl⟩ ⟨K₂, h12'.symm⟩
  have c2 := part_cut (x := x) (c := c) (p := fun K => K = K₂) ⟨K₂, rfl⟩ ⟨K₁, h12'⟩
  have cc := part_cut (x := x) (c := c) (p := fun K => K = K₁ ∨ K = K₂) ⟨K₁, Or.inl rfl⟩ ⟨K₃, not_or.2 hne⟩
  have add : (side x c (part x c fun K => K = K₁ ∨ K = K₂)).card = (side x c (part x c fun K => K = K₁)).card +
      (side x c (part x c fun K => K = K₂)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext t
      rw [Finset.mem_union]
      constructor
      · intro ht
        obtain ⟨v, hv, hvc⟩ := outside hx hc (side_base t ht)
        rcases (mem_side.1 ht).2 v hv with ⟨h1, h2 | h2⟩ | ⟨i, h1⟩
        · exact Or.inl (c1.side_of_mem hx hc (side_base t ht) hv ⟨h1, h2⟩)
        · exact Or.inr (c2.side_of_mem hx hc (side_base t ht) hv ⟨h1, h2⟩)
        · exact absurd h1 (hvc i)
      · rintro (ht | ht)
        · exact mem_side.2 ⟨side_base t ht, fun v hv => ((mem_side.1 ht).2 v hv).imp_left fun ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩⟩
        · exact mem_side.2 ⟨side_base t ht, fun v hv => ((mem_side.1 ht).2 v hv).imp_left fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
    · rw [Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨v, hv, hvc⟩ := outside hx hc (side_base t h1)
      rcases (mem_side.1 h1).2 v hv with ⟨h3, h4⟩ | ⟨i, h3⟩
      · rcases (mem_side.1 h2).2 v hv with ⟨h5, h6⟩ | ⟨i, h5⟩
        · exact h12' (h4.symm.trans h6)
        · exact hvc i h5
      · exact hvc i h3
  have n1 := c1.two_ten h6 hS h3 hT hK hc h12
  have n2 := c2.two_ten h6 hS h3 hT hK hc h12
  have n3 := cc.two_ten h6 hS h3 hT hK hc h12
  omega

/-! ### Clifton's gadget -/

/-- **055b, section 4**: a side with two bases for which the row `i, i + 2` fails is Clifton's gadget on `c i`, `c (i + 2)`: its rays off the pentagon
are the six rays of the two bases, or four of them, the two others being `c (i + 3)` and `c (i + 4)`. -/
theorem SmallSide.gadget (hK : RayCritical x) (hc : IsPentagon x c) (h : IsCut x c A B) {i : Fin 5} {U W : Finset V} {u w p q : V}
    (hS : SmallSide x c A i U W u w p q) (hP : ¬Pair x c (side x c A) i) :
    TypeCosts.Gadget (orthGraph x) (c i) (c (i + 2)) U W ∧
      ((∀ v, v ∈ A ↔ v ∈ U ∨ v ∈ W) ∧ A.ncard = 6 ∨ (∀ v, v ∈ A ↔ v = u ∨ v ∈ W) ∧ A.ncard = 4 ∧ c (i + 3) ∈ U ∧ c (i + 4) ∈ U) := by
  classical
  have hx := hK.rays
  have hU : IsBase x U := side_base U ((hS.bases U).2 (Or.inl rfl))
  have hW : IsBase x W := side_base W ((hS.bases W).2 (Or.inr rfl))
  have wW : w ∈ W := (hS.mem_W w).2 (Or.inl rfl)
  have pW : p ∈ W := (hS.mem_W p).2 (by simp)
  have qW : q ∈ W := (hS.mem_W q).2 (by simp)
  have offA : ∀ {a}, a ∈ A → ∀ i, a ≠ c i := fun ha => (h.off_left _ ha).2
  have wA := hS.off w wW
  have cW : ∀ j, c j ∉ W := fun j hj => offA (hS.off _ hj) j rfl
  have I : ∀ j ∈ ({i, i + 2} : Finset (Fin 5)), j + 1 ∉ ({i, i + 2} : Finset (Fin 5)) := by
    have d : ∀ i : Fin 5, ∀ j ∈ ({i, i + 2} : Finset (Fin 5)), j + 1 ∉ ({i, i + 2} : Finset (Fin 5)) := by decide
    exact d i
  -- neither of the two vertices is in `U`
  have nU : c i ∉ U ∧ c (i + 2) ∉ U := by
    constructor <;> intro hj <;> refine hP (row_add hx hc I (noRight_single w) (by rintro _ rfl; exact offA wA) (by rintro _ rfl; exact fun j _ => hS.cw j)
      fun t ht => ?_)
    · rcases (hS.bases t).1 ht with rfl | rfl
      · exact Or.inl ⟨i, by simp, hj⟩
      · exact Or.inr ⟨w, wW, rfl⟩
    · rcases (hS.bases t).1 ht with rfl | rfl
      · exact Or.inl ⟨i + 2, by simp, hj⟩
      · exact Or.inr ⟨w, wW, rfl⟩
  -- the other rays of `U` in `A` have a neighbour among the two vertices
  have con : ∀ a ∈ U, a ∈ A → a ≠ u → ⟪x a, x (c i)⟫_ℝ = 0 ∨ ⟪x a, x (c (i + 2))⟫_ℝ = 0 := by
    intro a haU haA hau
    by_contra hcon
    push Not at hcon
    have haw : ⟪x a, x w⟫_ℝ ≠ 0 := fun h' => hau (hS.only a haU w wW h').1
    refine hP (row_add hx hc I (s := {a} ∪ {w}) (noRight_union (noRight_single a) (noRight_single w) (by rintro _ rfl _ rfl; exact haw)) ?_ ?_
      fun t ht => ?_)
    · rintro _ (rfl | rfl)
      · exact offA haA
      · exact offA wA
    · rintro _ (rfl | rfl) j hj
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact hcon.1
        · exact hcon.2
      · exact hS.cw j
    · rcases (hS.bases t).1 ht with rfl | rfl
      · exact Or.inr ⟨a, haU, Or.inl rfl⟩
      · exact Or.inr ⟨w, wW, Or.inr rfl⟩
  have adj : ∀ {j a}, a ≠ c j → ⟪x a, x (c j)⟫_ℝ = 0 → (orthGraph x).Adj (c j) a := fun hne h' => ⟨hne.symm, by rwa [real_inner_comm]⟩
  -- a base with contacts `p₁`, `q₁` is forced, with output `z`
  have forced : ∀ (t : Finset V) (p₁ q₁ z : V), IsBase x t → (∀ v, v ∈ t ↔ v = p₁ ∨ v = q₁ ∨ v = z) → p₁ ≠ q₁ → p₁ ≠ z → q₁ ≠ z → c i ∉ t →
      c (i + 2) ∉ t → (orthGraph x).Adj (c i) p₁ → (orthGraph x).Adj (c (i + 2)) q₁ → TypeCosts.Forced (orthGraph x) (c i) (c (i + 2)) t p₁ q₁ z := by
    intro t p₁ q₁ z ht e h1 h2 h3 n1 n2 a1 a2
    refine ⟨e, h1, h2, h3, n1, n2, a1, a2, fun h' => ?_, fun h' => ?_⟩
    · exact no_second hx ht n1 ((e _).2 (Or.inl rfl)) ((e _).2 (Or.inr (Or.inr rfl))) h2 a1.2 h'.2
    · exact no_second hx ht n2 ((e _).2 (Or.inr (Or.inl rfl))) ((e _).2 (Or.inr (Or.inr rfl))) h3 a2.2 h'.2
  have fW := forced W p q w hW (fun v => by rw [hS.mem_W]; tauto) hS.pq hS.wp.symm hS.wq.symm (cW _) (cW _)
    (adj (offA (hS.off p pW) _) ((hS.cp i).2 rfl)) (adj (offA (hS.off q qW) _) ((hS.cq _).2 rfl))
  have disj : Disjoint U W := Finset.disjoint_left.2 fun a h1 h2 => hS.disj a h1 h2
  have uw : (orthGraph x).Adj u w := ⟨fun e => hS.disj u hS.mem_u (e ▸ wW), hS.uw⟩
  have inUW : ∀ v ∈ A, v ∈ U ∨ v ∈ W := fun v hv => by
    obtain ⟨t, ht, hvt⟩ := h.in_base hK hc hv
    rcases (hS.bases t).1 ht with rfl | rfl
    · exact Or.inl hvt
    · exact Or.inr hvt
  obtain ⟨u₁, h1, n1, -⟩ := SevenApart.third_of hU u u
  obtain ⟨u₂, h2, n2, n12⟩ := SevenApart.third_of hU u u₁
  have all : ∀ v, v ∈ U ↔ v = u₁ ∨ v = u₂ ∨ v = u := by
    have hs : ({u₁, u₂, u} : Finset V) ⊆ U := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact hS.mem_u
    have := Finset.eq_of_subset_of_card_le hs (by rw [hU.card_eq, Finset.card_eq_three.2 ⟨_, _, _, n12, n1.symm, n2.symm, rfl⟩])
    intro v; rw [← this]; simp
  rcases hS.meet with hUA | ⟨j, a, haA, j1, j2, haU, jall⟩
  · refine ⟨?_, Or.inl ⟨fun v => ⟨inUW v, fun h' => h'.elim (hUA v) (hS.off v)⟩, ?_⟩⟩
    · have a1 := con u₁ h1 (hUA _ h1) n1.symm
      have a2 := con u₂ h2 (hUA _ h2) n2.symm
      have o1 := offA (hUA _ h1)
      have o2 := offA (hUA _ h2)
      rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
      · exact (no_second hx hU nU.1 h1 h2 n12 (by rwa [real_inner_comm]) (by rwa [real_inner_comm])).elim
      · exact ⟨disj, u₁, u₂, u, p, q, w, forced U u₁ u₂ u hU all n12 n1.symm n2.symm nU.1 nU.2 (adj (o1 _) a1) (adj (o2 _) a2), fW, uw⟩
      · exact ⟨disj, u₂, u₁, u, p, q, w, forced U u₂ u₁ u hU (fun v => by rw [all]; tauto) n12.symm n2.symm n1.symm nU.1 nU.2 (adj (o2 _) a2)
          (adj (o1 _) a1), fW, uw⟩
      · exact (no_second hx hU nU.2 h1 h2 n12 (by rwa [real_inner_comm]) (by rwa [real_inner_comm])).elim
    · have : A = ((U ∪ W : Finset V) : Set V) := by
        ext v; rw [Finset.mem_coe, Finset.mem_union]; exact ⟨inUW v, fun h' => h'.elim (hUA v) (hS.off v)⟩
      rw [this, Set.ncard_coe_finset, Finset.card_union_of_disjoint disj, hU.card_eq, hW.card_eq]
  · have cu : ∀ k, u ≠ c k := fun k e => hS.cw k (by rw [← e, real_inner_comm]; exact hS.uw)
    obtain rfl : u = a := by
      rcases jall u hS.mem_u with h' | h' | h'
      · exact absurd h' (cu _)
      · exact absurd h' (cu _)
      · exact h'
    have dj : ∀ i j : Fin 5, j ≠ i → j ≠ i + 2 → j + 1 ≠ i → j + 1 ≠ i + 2 → j = i + 3 := by decide
    obtain rfl : j = i + 3 := dj i j (fun e => nU.1 (e ▸ j1)) (fun e => nU.2 (e ▸ j1)) (fun e => nU.1 (e ▸ j2)) (fun e => nU.2 (e ▸ j2))
    rw [i31] at j2 jall
    have d34 : ∀ i : Fin 5, i + 4 ≠ i + 3 := by decide
    have eU : ∀ v, v ∈ U ↔ v = c (i + 4) ∨ v = c (i + 3) ∨ v = u := fun v =>
      ⟨fun hv => by rcases jall v hv with h' | h' | h' <;> tauto, by rintro (rfl | rfl | rfl) <;> assumption⟩
    have o3 := hc.orth (i + 2)
    rw [i21] at o3
    have d04 : ∀ i : Fin 5, i ≠ i + 4 ∧ i + 2 ≠ i + 3 := by decide
    have mA : ∀ v, v ∈ A ↔ v = u ∨ v ∈ W := fun v => ⟨fun hv => by
        rcases inUW v hv with h' | h'
        · rcases (eU v).1 h' with rfl | rfl | rfl
          · exact absurd rfl (offA hv _)
          · exact absurd rfl (offA hv _)
          · exact Or.inl rfl
        · exact Or.inr h', by rintro (rfl | h'); exacts [haA, hS.off v h']⟩
    refine ⟨⟨disj, c (i + 4), c (i + 3), u, p, q, w, forced U _ _ u hU eU (hc.ne (d34 i)) (cu _).symm (cu _).symm nU.1 nU.2
      ⟨hc.ne (d04 i).1, hc.back i⟩ ⟨hc.ne (d04 i).2, o3⟩, fW, uw⟩, Or.inr ⟨mA, ?_, j1, j2⟩⟩
    have : A = ((insert u W : Finset V) : Set V) := by
      ext v; rw [Finset.mem_coe, Finset.mem_insert]; exact mA v
    rw [this, Set.ncard_coe_finset, Finset.card_insert_of_notMem (hS.disj u hS.mem_u), hW.card_eq]

/-- **What a pentagon cut looks like at twelve bases**: `A` is the small and `B` the large component, `c i` and `c (i + 2)` are the two forced vertices. -/
structure TwelveCut (x : V → E) (c : Fin 5 → V) (A B : Set V) (i : Fin 5) (t₁ t₂ : Finset V) : Prop where
  cut : IsCut x c A B
  /-- `A` and `B` are the two components -/
  components : Nat.card (rest x c).ConnectedComponent = 2
  two : (side x c A).card = 2
  ten : (side x c B).card = 10
  bases : ∀ t, t ∈ side x c A ↔ t = t₁ ∨ t = t₂
  /-- the side with ten bases forces both vertices to 1 … -/
  forced : ∀ s : Set V, NoRightAngle x s → (∀ t ∈ side x c B, ∃ a ∈ t, a ∈ s) → c i ∈ s ∧ c (i + 2) ∈ s
  /-- … and it has a colouring -/
  colours : Pair x c (side x c B) i
  gadget : TypeCosts.Gadget (orthGraph x) (c i) (c (i + 2)) t₁ t₂
  size : A.ncard = 6 ∨ A.ncard = 4 ∧ c (i + 3) ∈ t₁ ∧ c (i + 4) ∈ t₁
  angle : TwoTerminals.absCos (x (c i)) (x (c (i + 2))) ≤ 1 / 3

/-- **Theorem of 055b.**  Exactly twelve bases, and deleting a pentagon leaves a graph that is not connected: then it has exactly two components, and
the cut has the shape `TwelveCut`. -/
theorem twelve (h6 : SixBases) (hS : SixSingleton) (h3 : ThreeTriangles) (hT : TwelveSearch) (hK : RayCritical x) (hc : IsPentagon x c)
    (h12 : (bases x).card = 12) (hcon : ¬(rest x c).Connected) : ∃ A B i t₁ t₂, TwelveCut x c A B i t₁ t₂ := by
  classical
  have hx := hK.rays
  obtain ⟨A₀, B₀, h₀⟩ := exists_cut hK hc hcon
  obtain ⟨A, B, h, h2, h10⟩ : ∃ A B, IsCut x c A B ∧ (side x c A).card = 2 ∧ (side x c B).card = 10 := by
    rcases h₀.two_ten h6 hS h3 hT hK hc h12 with h | h
    · exact ⟨_, _, h₀, h⟩
    · exact ⟨_, _, h₀.symm, h.symm⟩
  obtain ⟨i, U, W, u, w, p, q, hSm, only, -⟩ := h.two_forces hK hc h2
  obtain ⟨S, hSB⟩ := h.other_row hK
  have hPB : Pair x c (side x c B) i := by have := only S hSB; subst this; exact hSB
  have hP : ¬Pair x c (side x c A) i := fun h' => disjoint_rows hK h hc h' hPB
  obtain ⟨hg, hsz⟩ := hSm.gadget hK hc h hP
  refine ⟨A, B, i, U, W, h, two_components h6 hS h3 hT hK hc h12 hcon, h2, h10, hSm.bases, fun s s1 s2 => ?_, hPB, hg, ?_, ?_⟩
  · have := only (Finset.univ.filter fun i => c i ∈ s) ⟨s, s1, s2, fun i => by simp⟩
    have a1 : i ∈ Finset.univ.filter fun i => c i ∈ s := by rw [this]; simp
    have a2 : i + 2 ∈ Finset.univ.filter fun i => c i ∈ s := by rw [this]; simp
    exact ⟨(Finset.mem_filter.1 a1).2, (Finset.mem_filter.1 a2).2⟩
  · rcases hsz with h' | h'
    · exact Or.inl h'.2
    · exact Or.inr h'.2
  · have := (sideRules h6 hx hc (F := side x c A) side_base).no_pair i hP
    have h5 := cap_mono (show (side x c A).card - mult (side x c A) (c i) - mult (side x c A) (c (i + 2)) ≤ 2 by omega)
    have c2 : cap 2 = 1 / 9 := rfl
    rw [c2] at h5
    have h7 : TwoTerminals.absCos (x (c i)) (x (c (i + 2))) ^ 2 ≤ (1 / 3) ^ 2 := by
      rw [absCos_sq]; unfold lap at this; linarith
    exact le_of_sq_le_sq h7 (by norm_num)

end PentagonCut
