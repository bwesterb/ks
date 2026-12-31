import UnreachedComponent.Interface
import UnreachedComponent.Combine

/-! # Section 2: which blockers can be one, and all tests together -/

open scoped InnerProductSpace
open TriangleRules OneCut OneFailure
open SevenPairs (reached subset_reached)
open ForcedCosts (Geometric Never ZeroBases)
open TypeCosts (Colours)
open CubicArrows (cover)

namespace UnreachedComponent

variable {V : Type} {x : V → E}

theorem base_iff [DecidableEq V] {t : Finset V} : Exchange.IsBase x t ↔ ∃ a b c, Base (orthGraph x) a b c ∧ t = {a, b, c} := by
  unfold Exchange.IsBase
  rw [SimpleGraph.is3Clique_iff]
  exact ⟨fun ⟨a, b, c, h1, h2, h3, e⟩ => ⟨a, b, c, ⟨h1, h2, h3⟩, e⟩, fun ⟨a, b, c, ⟨h1, h2, h3⟩, e⟩ => ⟨a, b, c, h1, h2, h3, e⟩⟩

/-- A colouring of some of the rays, taken as rays by themselves. -/
theorem colours_sub {Y : Set V} {c : Set Y} (hc : BowTies.IsColouring (fun v : Y => x v) Set.univ c) : ColoursOn (orthGraph x) Y (Subtype.val '' c) where
  sub := by rintro _ ⟨v, -, rfl⟩; exact v.2
  indep := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ a
    exact hc.not_orth v hv w hw (fun e => a.1 (congrArg Subtype.val e)) a.2
  meets a ha b hb d hd t := by
    obtain ⟨i, hi⟩ := hc.meets ![⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩] (by
      intro i j hij
      have h1 := t.1.2; have h2 := t.2.1.2; have h3 := t.2.2.2
      unfold BowTies.Orth
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | (rw [real_inner_comm]; assumption)) fun _ => Set.mem_univ _
    fin_cases i
    exacts [Or.inl ⟨_, hi, rfl⟩, Or.inr (Or.inl ⟨_, hi, rfl⟩), Or.inr (Or.inr ⟨_, hi, rfl⟩)]

/-- `Y` forces one of its rays to one: `N` rays, if a forced one needs `N` rays. -/
theorem forced_card [Fintype V] (hx : IsKS x) {N : ℕ} (hN : ForcedOne.OneNeeds N) {Y : Set V} {u : V} (hu : u ∈ Y) (h : ForcesOne (orthGraph x) Y u) : N ≤ Y.ncard := by
  classical
  have := hN Y (fun v : Y => x v) ⟨u, hu⟩ ⟨fun _ => hx.ne_zero _, fun _ _ n => hx.not_parallel _ _ fun e => n (Subtype.ext e)⟩ fun c hc => by
    obtain ⟨v, hv, e⟩ := h _ (colours_sub hc)
    exact (Subtype.ext e : v = ⟨u, hu⟩) ▸ hv
  rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at this

/-- The bases inside `Y`. -/
noncomputable def inside [Fintype V] (x : V → E) (Y : Set V) : Finset (Finset V) := by
  classical exact (Cutting.bases x).filter fun t => ∀ a ∈ t, a ∈ Y

theorem mem_inside [Fintype V] {Y : Set V} {t : Finset V} : t ∈ inside x Y ↔ Exchange.IsBase x t ∧ ∀ a ∈ t, a ∈ Y := by
  classical
  unfold inside; rw [Finset.mem_filter, Cutting.mem_bases]

section
variable [Fintype V] (hx : IsKS x) {Y : Set V} {s : V}

theorem rays_of (hx : IsKS x) : Cutting.IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩

/-- From a choice that meets all bases inside `Y` to a colouring of `Y`. -/
theorem restrict {c : Set V} (hc : ∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) (hm : ∀ t ∈ inside x Y, ∃ a ∈ t, a ∈ c) : ColoursOn (orthGraph x) Y (c ∩ Y) where
  sub := Set.inter_subset_right
  indep a ha b hb := hc a ha.1 b hb.1
  meets a ha b hb d hd t := by
    classical
    obtain ⟨w, hw, hwc⟩ := hm {a, b, d} (mem_inside.2 ⟨base_iff.2 ⟨a, b, d, t, rfl⟩, by simp [ha, hb, hd]⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [Or.inl ⟨hwc, ha⟩, Or.inr (Or.inl ⟨hwc, hb⟩), Or.inr (Or.inr ⟨hwc, hd⟩)]

open Classical in
include hx in
/-- **027c**: at most eight bases of `Y` miss `s`: some colouring of `Y` has `s = 1`. -/
theorem one_of_eight (hs : s ∈ Y) (h8 : ((inside x Y).filter fun t => s ∉ t).card ≤ 8) : ∃ c, ColoursOn (orthGraph x) Y c ∧ s ∈ c := by
  obtain ⟨c, h1, h2, h3⟩ := NineRequired.exists_choice_through (rays_of hx) s (fun t ht => (mem_inside.1 ht).1) h8
  exact ⟨c ∩ Y, restrict (fun a ha b hb k => h1 a ha b hb k.1 k.2) h3, h2, hs⟩

open Classical in
include hx in
/-- **027c and 056bm**: `Y` has at most 22 rays, and at most nine of its bases miss `s`. -/
theorem one_of_nine (H : NineTransfer.ExternalNine) (hs : s ∈ Y) (h9 : ((inside x Y).filter fun t => s ∉ t).card ≤ 9) (hY : Y.ncard ≤ 22) :
    ∃ c, ColoursOn (orthGraph x) Y c ∧ s ∈ c := by
  by_cases h8 : ((inside x Y).filter fun t => s ∉ t).card ≤ 8
  · exact one_of_eight hx hs h8
  by_contra hno
  have sc : s ∉ cover ((inside x Y).filter fun t => s ∉ t) := fun ⟨t, ht, k⟩ => (Finset.mem_filter.1 ht).2 k
  have cY : cover ((inside x Y).filter fun t => s ∉ t) ⊆ Y \ {s} := fun v hv => by
    refine ⟨?_, fun e => sc (Set.mem_singleton_iff.1 e ▸ hv)⟩
    obtain ⟨t, ht, k⟩ := hv
    exact (mem_inside.1 (Finset.mem_filter.1 ht).1).2 v k
  have := NineCover.never_list H (x := x) (F := (inside x Y).filter fun t => s ∉ t) (z := s)
    ⟨rays_of hx, fun t ht => (mem_inside.1 (Finset.mem_filter.1 ht).1).1, fun t ht k =>
      Finset.mem_filter.2 ⟨mem_inside.2 ⟨ht, fun a ha => (cY (k a ha)).1⟩, fun hst => sc (k s hst)⟩⟩ (by omega) fun c hc hsc => hno
        ⟨c ∩ Y, restrict hc.indep fun t ht => (by
          by_cases hst : s ∈ t
          · exact ⟨s, hst, hsc⟩
          · exact hc.meets t (Finset.mem_filter.2 ⟨ht, hst⟩)), hsc, hs⟩
  have h1 := Set.ncard_le_ncard cY (Set.toFinite _)
  rw [Set.ncard_diff_singleton_of_mem hs] at h1
  omega

open Classical in
/-- Bases missing a ray that is in some base. -/
theorem missing_lt {y z : V} (hs : s ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y) (hb : Base (orthGraph x) s y z) : ((inside x Y).filter fun t => s ∉ t).card < (inside x Y).card := by
  refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨{s, y, z}, mem_inside.2 ⟨base_iff.2 ⟨s, y, z, hb, rfl⟩, by simp [hs, hy, hz]⟩, by simp⟩)

include hx in
/-- **056bl**: of two rays in no base of `Y` one can be one, if `Y` has at most 22 rays and ten bases. -/
theorem one_of_two (H : ZeroBases 21 11) (hY : Y.ncard ≤ 22) (h10 : (inside x Y).card ≤ 10) {s' : V} (hs : s ∈ Y) (hs' : s' ∈ Y) (n : s' ≠ s)
    (h1 : ∀ y ∈ Y, ∀ z ∈ Y, ¬Base (orthGraph x) s y z) (h2 : ∀ y ∈ Y, ∀ z ∈ Y, ¬Base (orthGraph x) s' y z) : ∃ c, ColoursOn (orthGraph x) Y c ∧ s' ∈ c := by
  classical
  by_contra hno
  have adj : ∀ a b : ↥(Y \ {s}), (orthGraph fun v : ↥(Y \ {s}) => x v).Adj a b ↔ (orthGraph x).Adj a b := fun a b =>
    ⟨fun k => ⟨fun e => k.1 (Subtype.ext e), k.2⟩, fun k => ⟨fun e => k.1 (congrArg Subtype.val e), k.2⟩⟩
  have k := H ↥(Y \ {s}) (fun v => x v) ⟨s', hs', n⟩ (Cutting.bases fun v : ↥(Y \ {s}) => x v)
    ⟨fun _ => hx.ne_zero _, fun _ _ n => hx.not_parallel _ _ fun e => n (Subtype.ext e)⟩ (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_diff_singleton_of_mem hs]; omega) (fun t ht => by
      rw [Cutting.mem_bases] at ht
      refine ⟨ht, fun hm => ?_⟩
      obtain ⟨a, b, k1, k2, k3, -⟩ := tri_mem ht hm
      exact h2 a a.2.1 b b.2.1 ⟨(adj _ _).1 k1, (adj _ _).1 k2, (adj _ _).1 k3⟩) fun c hc hm => hno ⟨Subtype.val '' c, ⟨?_, ?_, ?_⟩, ⟨_, hm, rfl⟩⟩
  · have : (Cutting.bases fun v : ↥(Y \ {s}) => x v).card ≤ (inside x Y).card := by
      refine Finset.card_le_card_of_injOn (fun t => t.map (Function.Embedding.subtype _)) (fun t ht => ?_) fun _ _ _ _ e => Finset.map_injective _ e
      rw [Finset.mem_coe, Cutting.mem_bases] at ht
      obtain ⟨a, b, d, ⟨k1, k2, k3⟩, rfl⟩ := base_iff.1 ht
      refine Finset.mem_coe.2 (mem_inside.2 ⟨base_iff.2 ⟨a, b, d, ⟨(adj _ _).1 k1, (adj _ _).1 k2, (adj _ _).1 k3⟩, by simp [Finset.map_insert]⟩, fun v hv => ?_⟩)
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hv
      exact w.2.1
    omega
  · rintro _ ⟨v, -, rfl⟩; exact v.2.1
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ a
    exact hc.indep v hv w hw ((adj _ _).2 a)
  · intro a ha b hb d hd t
    have na : a ≠ s := fun e => h1 b hb d hd (e ▸ t)
    have nb : b ≠ s := fun e => h1 a ha d hd (e ▸ ⟨t.1.symm, t.2.2, t.2.1⟩)
    have nd : d ≠ s := fun e => h1 a ha b hb (e ▸ ⟨t.2.1.symm, t.2.2.symm, t.1⟩)
    obtain ⟨w, hw, hwc⟩ := hc.meets {⟨a, ha, na⟩, ⟨b, hb, nb⟩, ⟨d, hd, nd⟩} (Cutting.mem_bases.2 (base_iff.2 ⟨_, _, _, ⟨(adj _ _).2 t.1, (adj _ _).2 t.2.1, (adj _ _).2 t.2.2⟩, rfl⟩))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [Or.inl ⟨_, hwc, rfl⟩, Or.inr (Or.inl ⟨_, hwc, rfl⟩), Or.inr (Or.inr ⟨_, hwc, rfl⟩)]

end

/-! ### All tests -/

section
variable [Fintype V] {S : Set V} {F : Fin 3 → V} (hx : RayCritical x) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F)

theorem split : (reached x S).ncard + (outside x S).ncard = Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]; exact Set.ncard_add_ncard_compl _

include h in
theorem axes_card : (Set.range F).ncard = 3 := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ (F_inj h), Set.ncard_univ]; simp

include h o in
theorem side_card : (reached x S ∪ Set.range F).ncard = (reached x S).ncard + 3 := by
  rw [Set.ncard_union_eq (Set.disjoint_left.2 fun v hv hA => axes_out o hA hv), axes_card h]

include hx h o in
/-- **Bases across**: every pair gives a base that is not inside `R ∪ F`. -/
theorem side_bases : {v | v ∈ outside x S ∧ mu x S v ≠ v}.ncard + 2 * (inside x (reached x S ∪ Set.range F)).card ≤ 2 * (Cutting.bases x).card := by
  classical
  set M := (Finset.univ : Finset V).filter fun v => v ∈ outside x S ∧ mu x S v ≠ v with hM
  have e : {v | v ∈ outside x S ∧ mu x S v ≠ v}.ncard = M.card := by rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [hM]
  let f : V → Finset V := fun v => {v, mu x S v, blk x S v}
  have inO : ∀ v ∈ M, v ∈ outside x S ∧ mu x S v ≠ v := fun v hv => (Finset.mem_filter.1 hv).2
  have fib : M.card ≤ 2 * (M.image f).card := by
    refine (Finset.card_le_mul_card_image M 2 fun t ht => ?_)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
    refine (Finset.card_le_card (t := {v, mu x S v}) fun w hw => ?_).trans Finset.card_le_two
    obtain ⟨hw, k⟩ := Finset.mem_filter.1 hw
    have : w ∈ f v := k ▸ (by simp [f])
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with r | r | r
    · exact Or.inl r
    · exact Or.inr r
    · exact absurd (r ▸ blk_in o (inO v hv).1) (inO w hw).1
  have dis : Disjoint (M.image f) (inside x (reached x S ∪ Set.range F)) := by
    refine Finset.disjoint_left.2 fun t ht ht' => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hv, n⟩ := inO v hv
    have k := (mem_inside.1 ht').2
    have a1 : v ∈ Set.range F := (k v (by simp [f])).resolve_left hv
    have a2 : mu x S v ∈ Set.range F := (k _ (by simp [f])).resolve_left (mu_maps hx.ks o hv)
    exact n (mu_axis hx.ks h o a1 a2)
  have sub : M.image f ∪ inside x (reached x S ∪ Set.range F) ⊆ Cutting.bases x := by
    refine Finset.union_subset (fun t ht => ?_) fun t ht => Cutting.mem_bases.2 (mem_inside.1 ht).1
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hv, n⟩ := inO v hv
    obtain ⟨-, k1, k2, -⟩ := mu_ne hx.ks o hv n
    exact Cutting.mem_bases.2 (base_iff.2 ⟨_, _, _, ⟨k1, (blk_spec o hv).2, k2⟩, rfl⟩)
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at this
  omega

include hx in
theorem third_neighbour (v a b : V) : ∃ w, (orthGraph x).Adj v w ∧ w ≠ a ∧ w ≠ b := by
  classical
  by_contra hno
  push Not at hno
  have h3 := Critical.three_le_degree ⟨hx.ks.uncol, hx.needed⟩ v
  have : (orthGraph x).neighborFinset v ⊆ {a, b} := fun w hw => by
    rw [SimpleGraph.mem_neighborFinset] at hw
    by_cases e : w = a
    · simp [e]
    · simp [hno w hw e]
  have := (Finset.card_le_card this).trans Finset.card_le_two
  rw [SimpleGraph.card_neighborFinset_eq_degree] at this
  convert absurd (h3.trans (by convert this)) (by norm_num) using 1

include hx h o in
theorem outer_of : Outer (orthGraph x) (outside x S) (Set.range F) (mu x S) :=
  outer hx.ks h o (inBase_of_critical hx) (third_neighbour hx)

include hx h o in
/-- **An axis with a partner is never available**, at any size. -/
theorem shut_mate {a : V} (ha : a ∈ Set.range F) (n : mu x S a ≠ a) : Shut (orthGraph x) (outside x S) (mu x S) a := by
  classical
  by_contra hs
  have hf := forces_of_available hx.ks h o ha hs
  have haO := axes_out o ha
  obtain ⟨hb, k1, k2, kb, -⟩ := mu_ne hx.ks o haO n
  obtain ⟨c, hbc, hc, ht⟩ := hx.needed (mu x S a)
  have hR : ColoursOn (orthGraph x) (reached x S) (c ∩ reached x S) := restrict hc fun t ht' => by
    obtain ⟨h1, h2⟩ := mem_inside.1 ht'
    exact ht t (SimpleGraph.mem_cliqueFinset_iff.2 h1) fun hm => hb (h2 _ hm)
  have hs := (hf _ hR).1
  obtain ⟨p, q, r, hB, np, nq, nr⟩ := noColouring_of_ks hx.ks c hc
  have key : ∀ {q r}, Base (orthGraph x) (mu x S a) q r → q ∉ c → r ∉ c → False := fun {q r} hB nq nr => by
    rcases base_through hx.ks h o hb hB with m | ⟨-, ⟨e, -⟩ | ⟨e, -⟩⟩
    · exact n (mu_axis hx.ks h o ha (base_is_F h m).1)
    · exact nq (e ▸ kb.symm ▸ hs)
    · exact nr (e ▸ kb.symm ▸ hs)
  by_cases e1 : p = mu x S a
  · subst e1; exact key hB nq nr
  by_cases e2 : q = mu x S a
  · subst e2; exact key ⟨hB.1.symm, hB.2.2, hB.2.1⟩ np nr
  by_cases e3 : r = mu x S a
  · subst e3; exact key ⟨hB.2.1.symm, hB.2.2.symm, hB.1⟩ np nq
  obtain ⟨v, hv, hvc⟩ := ht {p, q, r} (tri_of_adj hB.1 hB.2.1 hB.2.2) (by simp [Ne.symm e1, Ne.symm e2, Ne.symm e3])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  exacts [np hvc, nq hvc, nr hvc]

include hx h o in
/-- **If all axes are available then only `F` is missing**, at any size. -/
theorem shut_one (n3 : (outside x S).ncard ≠ 3) : ∃ a ∈ Set.range F, Shut (orthGraph x) (outside x S) (mu x S) a := by
  classical
  by_contra hno
  push Not at hno
  have : ∃ v ∈ outside x S, v ∉ Set.range F := by
    by_contra hv
    push Not at hv
    exact n3 ((congrArg Set.ncard (Set.Subset.antisymm hv (axes_out o))).trans (axes_card h))
  obtain ⟨v, hv, hvF⟩ := this
  obtain ⟨c, hvc, hc, ht⟩ := hx.needed v
  have hR : ColoursOn (orthGraph x) (reached x S) (c ∩ reached x S) := restrict hc fun t ht' => by
    obtain ⟨h1, h2⟩ := mem_inside.1 ht'
    exact ht t (SimpleGraph.mem_cliqueFinset_iff.2 h1) fun hm => hv (h2 _ hm)
  have h1 : ∀ i, F i ∉ c := fun i hi => hc _ hi _ (forces_of_available hx.ks h o ⟨i, rfl⟩ (hno _ ⟨i, rfl⟩) _ hR).1 (blk_spec o (o.axes i)).2
  obtain ⟨w, hw, hwc⟩ := ht {F 0, F 1, F 2} (tri_of_adj (h.base 0 1 (by decide)) (h.base 0 2 (by decide)) (h.base 1 2 (by decide))) (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e) <;> exact hvF ⟨_, e.symm⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;> exact h1 _ hwc

/-- **All tests**, with exactly the numbers that they need. -/
theorem tests_general (h23 : 8 ≤ (outside x S).ncard → ForcedOne.OneNeeds 23 ∧ (reached x S).ncard ≤ 22) (hn : 11 ≤ (outside x S).ncard → (reached x S).ncard ≤ 19) (hx : RayCritical x) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F)
    (hT : 10 ≤ (outside x S).ncard → (Cutting.bases x).card ≤ 14 ∧ NineTransfer.ExternalNine ∧ ZeroBases 21 11) :
    Tests (orthGraph x) (outside x S) (Set.range F) (mu x S) := by
  classical
  have out := outer_of hx h o
  have sp := split (x := x) (S := S)
  have hY := side_card h o
  have hB := side_bases hx h o
  have hA := axes_card h
  have bY : ∀ {v}, v ∈ outside x S → blk x S v ∈ reached x S ∪ Set.range F := fun hv => Or.inl (blk_in o hv)
  -- every vertex outside `F` has a partner
  have mt : (outside x S).ncard ≤ {v | v ∈ outside x S ∧ mu x S v ≠ v}.ncard + 3 := by
    rw [← hA]
    refine (Set.ncard_le_ncard (fun v hv => ?_) (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    by_cases k : v ∈ Set.range F
    · exact Or.inr k
    · exact Or.inl ⟨hv, out.mate v hv k⟩
  have ml := Finset.card_filter_le (inside x (reached x S ∪ Set.range F))
  -- axes: the blocker is in a base
  have axis : ∀ a ∈ Set.range F, ∃ y z, y ∈ reached x S ∪ Set.range F ∧ z ∈ reached x S ∪ Set.range F ∧ Base (orthGraph x) (blk x S a) y z := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨y, z, hy, hz, hb⟩ := blk_covered hx.ks h o i
    exact ⟨y, z, Or.inl hy, Or.inl hz, hb⟩
  have fin : ∀ v ∈ outside x S, (∃ c, ColoursOn (orthGraph x) (reached x S ∪ Set.range F) c ∧ blk x S v ∈ c) → CanBeOne (orthGraph x) (outside x S) (Set.range F) (mu x S) v :=
    fun v hv ⟨c, hc, h1⟩ => canBeOne_of hx.ks h o hc hv h1
  refine ⟨out, Set.toFinite _, hA, fun h8 a ha => ?_, fun a ha n => shut_mate hx h o ha n, shut_one hx h o, fun h10 hq a ha => ?_, fun h11 a ha => ?_, fun h11 hq v hv => ?_,
    fun h11 v hv w hw _ _ n n' hj => ?_, fun h12 v hv => ?_⟩
  · by_contra hs
    obtain ⟨h23, hn⟩ := h23 h8
    have := forced_card hx.ks h23 (blk_in o (axes_out o ha)) (forces_of_available hx.ks h o ha hs)
    omega
  · obtain ⟨T14, -⟩ := hT (by omega)
    obtain ⟨y, z, hy, hz, hb⟩ := axis a ha
    have := missing_lt (bY (axes_out o ha)) hy hz hb
    exact fin a (axes_out o ha) (one_of_eight hx.ks (bY (axes_out o ha)) (by omega))
  · obtain ⟨T14, H, -⟩ := hT (by omega)
    obtain ⟨y, z, hy, hz, hb⟩ := axis a ha
    have := missing_lt (bY (axes_out o ha)) hy hz hb
    exact fin a (axes_out o ha) (one_of_nine hx.ks H (bY (axes_out o ha)) (by omega) (by omega))
  · obtain ⟨T14, H, -⟩ := hT (by omega)
    have := ml fun t => blk x S v ∉ t
    exact fin v hv (one_of_nine hx.ks H (bY hv) (by omega) (by omega))
  · obtain ⟨T14, H, H'⟩ := hT (by omega)
    by_cases c1 : ∃ y ∈ reached x S ∪ Set.range F, ∃ z ∈ reached x S ∪ Set.range F, Base (orthGraph x) (blk x S v) y z
    · obtain ⟨y, hy, z, hz, hb⟩ := c1
      have := missing_lt (bY hv) hy hz hb
      exact Or.inl (fin v hv (one_of_nine hx.ks H (bY hv) (by omega) (by omega)))
    by_cases c2 : ∃ y ∈ reached x S ∪ Set.range F, ∃ z ∈ reached x S ∪ Set.range F, Base (orthGraph x) (blk x S w) y z
    · obtain ⟨y, hy, z, hz, hb⟩ := c2
      have := missing_lt (bY hw) hy hz hb
      exact Or.inr (fin w hw (one_of_nine hx.ks H (bY hw) (by omega) (by omega)))
    push Not at c1 c2
    exact Or.inr (fin w hw (one_of_two hx.ks H' (by omega) (by omega) (bY hv) (bY hw) (blk_ne hx.ks h o hv hw n n' hj).symm c1 c2))
  · obtain ⟨T14, H, -⟩ := hT (by omega)
    have := ml fun t => blk x S v ∉ t
    exact fin v hv (one_of_nine hx.ks H (bY hv) (by omega) (by omega))

/-- **All tests** for at most thirty rays. -/
theorem tests (h23 : ForcedOne.OneNeeds 23) (hn : Fintype.card V ≤ 30) (hx : RayCritical x) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F)
    (hT : 10 ≤ (outside x S).ncard → (Cutting.bases x).card ≤ 14 ∧ NineTransfer.ExternalNine ∧ ZeroBases 21 11) :
    Tests (orthGraph x) (outside x S) (Set.range F) (mu x S) := by
  have sp := split (x := x) (S := S)
  exact tests_general (fun _ => ⟨h23, by omega⟩) (fun _ => by omega) hx h o hT

end

end UnreachedComponent
