import ThirteenBelowThirty.Statement
import NineOff.Main
import OrdinaryInteriors.Patterns
import OrdinaryMatching.Counts
import TwelveOff29.Path

/-! # The theorem of 087g

`no_star`: 092d; `facts`: 092d section 3 and 087g section 1; `order_26`: at least 26 rays; `no_critical`: no critical family through 28 rays has twelve bases; `thirteenBases`;
`thirty`: twelve bases on thirty rays cover every ray. -/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away side
open TwoThreefold (bases mul Together mem_bases third noSquare base_eq)
open CommonMate (Extra extraDeg)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open NineOff (numB)
open TwelveOff29 (graph Closed size Longest NoPair)

namespace ThirteenBelowThirty

variable {V : Type} [Fintype V] {x : V → E}

theorem flat (C : Cited) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 12) (v : V) : 1 ≤ mul (orthGraph x) v ∧ mul (orthGraph x) v ≤ 2 := by
  refine ⟨NineOff.one_le hc v, ?_⟩
  have a := C.before.cited.ten x hc.ks h30 v
  have b := Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) fun t => v ∈ t
  rw [← NineOff.mul_eq] at b
  unfold numB at hT
  omega

theorem degrees (C : Cited) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {t : Finset V} (ht : t ∈ bases (orthGraph x)) :
    ∑ v ∈ t, (orthGraph x).degree v + 12 ≤ Fintype.card V := by
  have := TwoHighStars.degree_bound C.before.cited.interiors h h30 ht; omega

/-- **092d**: no base of three ordinary rays.  Below 24 rays by hand: the three degrees are at least four. -/
theorem no_star (C : Cited) (D : Runs092d) (hc : RayCritical x) (h28 : Fintype.card V ≤ 28) (hT : numB x = 12) {t : Finset V} (ht : t ∈ bases (orthGraph x))
    (two : ∀ v ∈ t, mul (orthGraph x) v = 2) : False := by
  have n24 : 24 ≤ Fintype.card V := by
    have a := degrees C hc.ks (by omega) ht
    have b : ∑ v ∈ t, 4 ≤ ∑ v ∈ t, (orthGraph x).degree v := Finset.sum_le_sum fun v hv => by
      have := NineOff.degree_ge hc.ks v; rw [two v hv] at this; omega
    rw [Finset.sum_const, (mem_bases.1 ht).2, smul_eq_mul] at b
    omega
  have k := NineOff.count_base hc.ks ht
  rw [Finset.sum_congr rfl two, Finset.sum_const, (mem_bases.1 ht).2, hT, smul_eq_mul] at k
  obtain ⟨u, v, w, -, -, -, e⟩ := Finset.card_eq_three.1 (mem_bases.1 ht).2
  rw [e] at k ht two
  exact D _ n24 h28 x hc rfl hT u v w ht (two u (by simp)) (two v (by simp)) (two w (by simp)) (by omega)

theorem two_ordinary (C : Cited) (D : Runs092d) (hc : RayCritical x) (h28 : Fintype.card V ≤ 28) (hT : numB x = 12) {t : Finset V} (ht : t ∈ bases (orthGraph x)) :
    (t.filter fun v => mul (orthGraph x) v = 2).card ≤ 2 := by
  by_contra n
  have e := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun v => mul (orthGraph x) v = 2) t) (by rw [(mem_bases.1 ht).2]; omega)
  exact no_star C D hc h28 hT ht fun v hv => by rw [← e] at hv; exact (Finset.mem_filter.1 hv).2

/-- An ordinary ray has at most one ordinary mate in each of its two bases. -/
theorem mates_le {G : SimpleGraph V} (fl : ∀ v, mul G v ≤ 2) (b2 : ∀ t ∈ bases G, (t.filter fun v => mul G v = 2).card ≤ 2) {v : V} (hv : mul G v = 2) : sharedMates G v ≤ 2 := by
  have sub : (Finset.univ.filter fun w => G.Adj v w ∧ Together G v w ∧ 2 ≤ mul G w) ⊆
      ((bases G).filter fun t => v ∈ t).biUnion fun t => (t.filter fun w => mul G w = 2).erase v := by
    intro w hw
    obtain ⟨-, a, ⟨t, t1, t2, t3⟩, m⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_biUnion.2 ⟨t, Finset.mem_filter.2 ⟨t1, t2⟩, Finset.mem_erase.2 ⟨a.ne', Finset.mem_filter.2 ⟨t3, le_antisymm (fl w) m⟩⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ 1 fun t ht => ?_).trans (by rw [smul_eq_mul, mul_one]; exact hv.le)
  obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
  rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨t2, hv⟩)]
  have := b2 t t1; omega

/-- **092d, section 3, and 087g**: the facts by hand. -/
theorem facts (C : Cited) (D : Runs092d) (hc : RayCritical x) (h28 : Fintype.card V ≤ 28) (hT : numB x = 12) : Facts x (Fintype.card V) := by
  have h30 : Fintype.card V ≤ 30 := by omega
  have fl := flat C hc h30 hT
  have b2 := fun t ht => two_ordinary C D hc h28 hT (t := t) ht
  have ord : (Finset.univ.filter fun v => mul (orthGraph x) v = 2).card + Fintype.card V = 36 := by
    have h := ExtraPairThirty.rays_sum x
    have e : ∀ v, mul (orthGraph x) v = 1 + if mul (orthGraph x) v = 2 then 1 else 0 := fun v => by have := fl v; split_ifs <;> omega
    rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_add_distrib, ← Finset.card_filter, hT] at h
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    omega
  have two : ∀ b, (graph (orthGraph x)).degree b ≤ 2 := fun b => (OrdinaryInteriors.degree_le_shared (fun v => (fl v).2) b).trans (b2 _ b.2)
  refine ⟨hc, rfl, hT, fl, ord, two, OrdinaryInteriors.no_short_ring ⟨hc.ks.ne_zero, hc.ks.not_parallel⟩ fun v => (fl v).2, ?_, ?_, ?_, ?_, fun t ht => degrees C hc.ks h30 ht⟩
  · have k := (TwelveOff29.counts two).2
    rw [OrdinaryInteriors.edges_eq (noSquare hc.ks) fun v => (fl v).2, Fintype.card_coe] at k
    unfold numB at hT
    omega
  · intro v w a hv hw
    have := NineOff.extra_nine C.before.cited C.before.ordinary C.before.runs hc h30 (Or.inl (by omega)) a
    omega
  · intro v hv
    have := (C.before.cited.zero x hc.ks h30 v (by omega)).2
    exact ⟨by omega, mates_le (fun v => (fl v).2) b2 hv⟩
  · exact fun v hv h0 => ExtraPairThirty.reserve C.zero hc h30 hT hv h0

/-- **092d, section 3**: at least 26 rays. -/
theorem order_26 {N : ℕ} (S : Facts x N) (h28 : N ≤ 28) : 26 ≤ N := by
  have o := S.ordinary
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < (Finset.univ.filter fun v => mul (orthGraph x) v = 2).card by omega)
  have := S.mates v (Finset.mem_filter.1 hv).2
  omega

/-- **A base with two neighbours as a frame**: one ordinary ray shared with each of them, the third ray private (the argument of `TwelveOff29.frame_at`). -/
theorem frame_at {N : ℕ} (S : Facts x N) {F U W : {t // t ∈ bases (orthGraph x)}} (hU : (graph (orthGraph x)).Adj F U) (hW : (graph (orthGraph x)).Adj F W) (n : U ≠ W)
    (b2 : (F.1.filter fun v => mul (orthGraph x) v = 2).card ≤ 2) :
    ∃ a b c, F.1 = {a, b, c} ∧ a ∈ U.1 ∧ b ∈ W.1 ∧ mul (orthGraph x) a = 2 ∧ mul (orthGraph x) b = 2 ∧ mul (orthGraph x) c = 1 := by
  have fl := S.flat
  obtain ⟨FU, a, aF, aU⟩ := hU
  obtain ⟨FW, b, bF, bW⟩ := hW
  have ma : mul (orthGraph x) a = 2 := le_antisymm (fl a).2 (OrdinaryInteriors.two_le FU aF aU)
  have mb : mul (orthGraph x) b = 2 := le_antisymm (fl b).2 (OrdinaryInteriors.two_le FW bF bW)
  have ab : a ≠ b := by
    rintro rfl
    exact n (Subtype.ext (OrdinaryMatching.third_base (fl a).2 F.2 U.2 W.2 aF aU bW (fun k => FU (Subtype.ext k)) fun k => FW (Subtype.ext k)))
  obtain ⟨c, cF, ca, cb⟩ := third F.2 a b
  refine ⟨a, b, c, ?_, aU, bW, ma, mb, ?_⟩
  · symm
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
    · rw [(mem_bases.1 F.2).2, Finset.card_eq_three.2 ⟨a, b, c, ab, ca.symm, cb.symm, rfl⟩]
  · by_contra c1
    have mc : mul (orthGraph x) c = 2 := by have := fl c; omega
    have : ({a, b, c} : Finset V).card ≤ (F.1.filter fun v => mul (orthGraph x) v = 2).card := Finset.card_le_card fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact Finset.mem_filter.2 ⟨by assumption, by assumption⟩
    rw [Finset.card_eq_three.2 ⟨a, b, c, ab, ca.symm, cb.symm, rfl⟩] at this
    omega

/-- The end of a path has one neighbour. -/
theorem end_degree {B : Type} [Fintype B] {H : SimpleGraph B} {n : ℕ} {f : Fin n → B} (N : TwelveOff29.Numbers H n f) {i j : Fin n} (a : H.Adj (f i) (f j))
    (e : ∀ k : Fin n, i.1 + 1 = k.1 ∨ k.1 + 1 = i.1 → k = j) : H.degree (f i) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one]
  refine ⟨f j, Finset.ext fun b => ?_⟩
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  refine ⟨fun hb => ?_, fun hb => hb ▸ a⟩
  obtain ⟨k, rfl⟩ := N.closed i b hb
  rw [e k ((N.adj _ _).1 hb)]

/-- **087g, section 1**: the three keys exhaust all families. -/
theorem no_critical (C : Cited) (D : Runs092d) (R : Runs) (hc : RayCritical x) (h28 : Fintype.card V ≤ 28) (hT : numB x = 12) : False := by
  have S := facts C D hc h28 hT
  have h26 := order_26 S h28
  have b2 := fun F : {t // t ∈ bases (orthGraph x)} => two_ordinary C D hc h28 hT F.2
  have c12 : Fintype.card {t // t ∈ bases (orthGraph x)} = 12 := by rw [Fintype.card_coe]; exact hT
  set H := graph (orthGraph x) with hH
  by_cases cyc : ∃ C, Closed H C
  · -- a longest cycle
    obtain ⟨C₀, hC₀⟩ := cyc
    obtain ⟨K, hK, top⟩ := Finset.exists_max_image (Finset.univ.filter fun C => Closed H C) (size H) ⟨C₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hC₀⟩⟩
    have cl := (Finset.mem_filter.1 hK).2
    obtain ⟨F, hF⟩ := Finset.card_pos.1 (TwelveOff29.size_pos K)
    rw [TwelveOff29.mem_comp] at hF
    obtain ⟨U, W, n, hU, hW, -⟩ := TwelveOff29.two_neighbours (cl F hF)
    obtain ⟨a, b, c, e, aU, bW, ma, mb, mc⟩ := frame_at S hU hW n (b2 F)
    refine R.k33 _ h26 h28 x S F U W a b c e hU.ne hW.ne n aU bW ma mb mc (cl U ?_) (cl W ?_) (Or.inl ⟨hF ▸ cl, fun C' h' => hF ▸ top C' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)⟩)
    · rw [← TwelveOff29.comp_adj hU, hF]
    · rw [← TwelveOff29.comp_adj hW, hF]
  · push Not at cyc
    -- a longest path
    have ne : Nonempty {t // t ∈ bases (orthGraph x)} := Fintype.card_pos_iff.1 (by omega)
    have : Nonempty H.ConnectedComponent := ne.map H.connectedComponentMk
    obtain ⟨K, most⟩ := Finite.exists_max (size H)
    obtain ⟨f, hf, -⟩ := TwelveOff29.exists_numbers S.two (cyc K)
    have L : Longest H (size H K) f := ⟨hf, most⟩
    have n3 : 3 ≤ size H K := by
      obtain ⟨s, -⟩ := TwelveOff29.counts S.two
      have r0 : TwelveOff29.rings H = 0 := by
        unfold TwelveOff29.rings
        rw [Finset.filter_false_of_mem fun C _ => cyc C]; rfl
      have p := Multiset.sum_le_card_nsmul (TwelveOff29.paths H) (size H K) fun m hm => by
        obtain ⟨C, -, rfl⟩ := Multiset.mem_map.1 hm
        exact most C
      have c4 := S.paths
      change Multiset.card (TwelveOff29.paths H) + 24 = _ at c4
      have c4' : Multiset.card (TwelveOff29.paths H) ≤ 4 := by omega
      change (TwelveOff29.rings H).sum + _ = _ at s
      rw [r0, Multiset.sum_zero, zero_add, c12] at s
      rw [s, smul_eq_mul] at p
      have := Nat.mul_le_mul_right (size H K) c4'
      omega
    generalize size H K = n at f hf L n3
    have h0 : n / 2 - 1 < n := by omega
    have h1 : n / 2 < n := by omega
    have h2 : n / 2 + 1 < n := by omega
    have aU : H.Adj (f ⟨n / 2, h1⟩) (f ⟨n / 2 - 1, h0⟩) := (hf.adj _ _).2 (Or.inr (by change n / 2 - 1 + 1 = n / 2; omega))
    have aW : H.Adj (f ⟨n / 2, h1⟩) (f ⟨n / 2 + 1, h2⟩) := (hf.adj _ _).2 (Or.inl rfl)
    have UW : f ⟨n / 2 - 1, h0⟩ ≠ f ⟨n / 2 + 1, h2⟩ := fun k => by have : n / 2 - 1 = n / 2 + 1 := congrArg Fin.val (hf.inj k); omega
    obtain ⟨a, b, c, e, aU', bW', ma, mb, mc⟩ := frame_at S aU aW UW (b2 _)
    have rt : Root H (f ⟨n / 2, h1⟩) (f ⟨n / 2 - 1, h0⟩) (f ⟨n / 2 + 1, h2⟩) := Or.inr ⟨cyc, n, f, h0, h1, h2, n3, L, rfl, rfl, rfl⟩
    have dU2 : 4 ≤ n → H.degree (f ⟨n / 2 - 1, h0⟩) = 2 := fun h4 => hf.degree_middle S.two (i := n / 2 - 1) (by omega) h0 (by omega) (by omega)
    have dW2 : 5 ≤ n → H.degree (f ⟨n / 2 + 1, h2⟩) = 2 := fun h5 => hf.degree_middle S.two (i := n / 2 + 1) (by omega) h2 (by omega) (by omega)
    have dU1 : n = 3 → H.degree (f ⟨n / 2 - 1, h0⟩) = 1 := fun h3 => end_degree hf aU.symm fun k hk => by
      apply Fin.ext; change _ = n / 2; rcases hk with hk | hk <;> · simp only at hk; omega
    have dW1 : n ≤ 4 → H.degree (f ⟨n / 2 + 1, h2⟩) = 1 := fun h4 => end_degree hf aW.symm fun k hk => by
      apply Fin.ext; change _ = n / 2
      have := k.2
      rcases hk with hk | hk <;> · simp only at hk; omega
    rcases (show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with h | h | h
    · exact R.k49 _ h26 h28 x S _ _ _ a b c e aU.ne aW.ne UW aU' bW' ma mb mc (dU1 h) (dW1 (by omega)) rt
    · exact R.k41 _ h26 h28 x S _ _ _ a b c e aU.ne aW.ne UW aU' bW' ma mb mc (dU2 (by omega)) (dW1 (by omega)) rt
    · exact R.k33 _ h26 h28 x S _ _ _ a b c e aU.ne aW.ne UW aU' bW' ma mb mc (dU2 (by omega)) (dW2 h) rt

theorem part_le (h : IsKS x) (P : V → Prop) [F : Fintype {z // P z}] : numB (fun z : {z // P z} => x z) ≤ numB x := by
  have e := EightOffFrame.part_card h P (Q := fun t => ∀ v ∈ t, P v) fun t _ => Iff.rfl
  exact (le_of_eq (by unfold numB; convert e)).trans (Finset.card_filter_le (bases (orthGraph x)) fun t => ∀ v ∈ t, P v)

/-- **The theorem of 087g**, in the form in which other libraries assume it: coverage and criticality are not needed. -/
theorem thirteenBases (C : Cited) (D : Runs092d) (R : Runs) : LooseFull.ThirteenBases := by
  intro V _ x h h29
  obtain ⟨S, hS⟩ := TwoRings.exists_critical_sub h
  have c : Fintype.card {z // z ∈ S} ≤ 29 := (Fintype.card_subtype_le _).trans h29
  have t12 := C.before.cited.twelve _ hS.ks (by omega)
  by_contra n
  have b12 : numB x ≤ numB fun z : {z // z ∈ S} => x z := by
    have : numB x < 13 := not_le.1 n
    have : 12 ≤ numB fun z : {z // z ∈ S} => x z := t12
    omega
  have le : numB (fun z : {z // z ∈ S} => x z) ≤ numB x := part_le h fun z => z ∈ S
  have e : numB (fun z : {z // z ∈ S} => x z) = 12 := by
    have : numB x < 13 := not_le.1 n
    have : 12 ≤ numB fun z : {z // z ∈ S} => x z := t12
    omega
  rcases (show Fintype.card {z // z ∈ S} ≤ 28 ∨ Fintype.card {z // z ∈ S} = 29 by omega) with k | k
  · exact no_critical C D R hS k e
  · have := C.order29 (fun z : {z // z ∈ S} => x z) hS.ks k fun v => by
      obtain ⟨t, ht, hv⟩ := SixUntouched.covered_of hS v; exact ⟨t, ht, hv⟩
    unfold numB at e; omega

/-- **The consequence**: thirty rays without a colouring and with exactly twelve bases: every ray is in a base. -/
theorem thirty (T : LooseFull.ThirteenBases) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 12) (v : V) : ∃ t ∈ bases (orthGraph x), v ∈ t := by
  obtain ⟨S, hS⟩ := TwoRings.exists_critical_sub h
  have n30 : 30 ≤ Fintype.card {z // z ∈ S} := by
    by_contra k
    have a := T _ hS.ks (by omega)
    have b : numB (fun z : {z // z ∈ S} => x z) ≤ numB x := part_le h fun z => z ∈ S
    unfold numB at b hT
    omega
  have all : v ∈ S := by
    by_contra k
    have := Fintype.card_subtype_lt (p := fun z => z ∈ S) k
    omega
  obtain ⟨t, ht, hv⟩ := SixUntouched.covered_of hS ⟨v, all⟩
  exact ⟨_, ExtraPairThirty.part_lift h (fun z => z ∈ S) ht, SixUntouched.mem_lift.2 ⟨all, hv⟩⟩

end ThirteenBelowThirty
