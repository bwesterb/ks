import OddCycles.Cases

/-! # At most two odd rings (section 5 of 045b) -/

open scoped InnerProductSpace
open Classical TriangleRules

namespace OddCycles

open TwoAverages

section
variable {V : Type} {x : V → E} {T : Finset (Finset V)}

lemma num_map {U : Finset V} {q : V → Q} {m : Q → Q} (hm : Function.Injective m) (t : Q) : num U (m ∘ q) (m t) = num U q t := by
  unfold num; congr 1; ext v; simp [hm.eq_iff]

lemma count_eq {U : Finset V} {q : V → Q} (φ : Q → Bool) :
    (U.filter fun v => φ (q v) = true).card = ∑ s : Q, if φ s = true then num U q s else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := q) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · unfold num; congr 1; ext v; simp only [Finset.mem_filter]
    exact ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, by rw [h'.2]; exact h⟩, h'.2⟩⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    exact h (h2 ▸ (Finset.mem_filter.1 h1).2)

variable (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
include hx hT

/-- **Three rings need eleven rays**: `U` at most ten, the three rings of odd length, different from each other. -/
theorem no_net {U : Finset V} {q : V → Q} (hN : Net T U q) (h10 : U.card ≤ 10)
    (o1 : Odd (U.filter fun v => (q v).1 = true).card) (o2 : Odd (U.filter fun v => (q v).2.1 = true).card)
    (o3 : Odd (U.filter fun v => (q v).2.2 = true).card)
    (d12 : (U.filter fun v => ((q v).1 ^^ (q v).2.1) = true).card ≠ 0) (d13 : (U.filter fun v => ((q v).1 ^^ (q v).2.2) = true).card ≠ 0)
    (d23 : (U.filter fun v => ((q v).2.1 ^^ (q v).2.2) = true).card ≠ 0) : False := by
  have c1 := hN.count hx hT (fun s => s.1) rfl (fun _ _ => rfl) (fun h => by rw [h] at o1; simp at o1)
  have c2 := hN.count hx hT (fun s => s.2.1) rfl (fun _ _ => rfl) (fun h => by rw [h] at o2; simp at o2)
  have c3 := hN.count hx hT (fun s => s.2.2) rfl (fun _ _ => rfl) (fun h => by rw [h] at o3; simp at o3)
  have c12 := hN.count hx hT (fun s => s.1 ^^ s.2.1) rfl (by types) d12
  have c13 := hN.count hx hT (fun s => s.1 ^^ s.2.2) rfl (by types) d13
  have c23 := hN.count hx hT (fun s => s.2.1 ^^ s.2.2) rfl (by types) d23
  have c0 := hN.count hx hT (fun s => s.1 ^^ (s.2.1 ^^ s.2.2)) rfl (by types)
  have e1 := count_eq (U := U) (q := q) fun s => s.1
  have e2 := count_eq (U := U) (q := q) fun s => s.2.1
  have e3 := count_eq (U := U) (q := q) fun s => s.2.2
  have e12 := count_eq (U := U) (q := q) fun s => s.1 ^^ s.2.1
  have e13 := count_eq (U := U) (q := q) fun s => s.1 ^^ s.2.2
  have e23 := count_eq (U := U) (q := q) fun s => s.2.1 ^^ s.2.2
  have e0 := count_eq (U := U) (q := q) fun s => s.1 ^^ (s.2.1 ^^ s.2.2)
  have eU := count_eq (U := U) (q := q) fun _ => true
  rw [Finset.filter_true_of_mem (fun _ _ => rfl)] at eU
  rw [e1] at c1 o1
  rw [e2] at c2 o2
  rw [e3] at c3 o3
  rw [e12] at c12
  rw [e13] at c13
  rw [e23] at c23
  rw [e0] at c0
  rw [eU] at h10
  have n0 : num U q o = 0 := by
    unfold num
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun v hv => (hN.mem v).1 (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, ite_true,
    Bool.false_eq_true, ite_false, add_zero, zero_add] at c1 c2 c3 c12 c13 c23 c0 o1 o2 o3 h10
  change num U q (false, false, false) = 0 at n0
  rw [n0] at h10
  obtain ⟨k1, o1⟩ := o1
  obtain ⟨k2, o2⟩ := o2
  obtain ⟨k3, o3⟩ := o3
  generalize hg : num U q (true, true, true) = g at *
  generalize h6 : num U q (true, true, false) = n6 at *
  generalize h5 : num U q (true, false, true) = n5 at *
  generalize h4 : num U q (true, false, false) = n4 at *
  generalize h3 : num U q (false, true, true) = n3 at *
  generalize h2 : num U q (false, true, false) = n2 at *
  generalize h1 : num U q (false, false, true) = n1 at *
  clear e1 e2 e3 e12 e13 e23 e0 eU d12 d13 d23 n0
  have c0 : 5 ≤ n1 + n2 + n4 + g := by have := c0 (by omega); omega
  have g1 : g = 0 ∨ g = 1 := by omega
  have map : ∀ m : Q → Q, (∀ s, m s = o ↔ s = o) → (∀ s t, m (add s t) = add (m s) (m t)) → Net T U (m ∘ q) := fun m => hN.map m
  rcases g1 with rfl | rfl
  · -- pattern A: which pair of rings has a sum with eight rays
    have : (n6 = 1 ∧ n1 = 1 ∧ n4 = 2 ∧ n2 = 2 ∧ n5 = 2 ∧ n3 = 2) ∨ (n5 = 1 ∧ n2 = 1 ∧ n4 = 2 ∧ n1 = 2 ∧ n6 = 2 ∧ n3 = 2) ∨
        (n3 = 1 ∧ n4 = 1 ∧ n1 = 2 ∧ n2 = 2 ∧ n5 = 2 ∧ n6 = 2) := by
      have b1 : n1 = 1 ∨ n1 = 2 := by omega
      have b2 : n2 = 1 ∨ n2 = 2 := by omega
      have b3 : n3 = 1 ∨ n3 = 2 := by omega
      have b4 : n4 = 1 ∨ n4 = 2 := by omega
      have b5 : n5 = 1 ∨ n5 = 2 := by omega
      have b6 : n6 = 1 ∨ n6 = 2 := by omega
      clear map hN h1 h2 h3 h4 h5 h6 hg
      rcases b1 with rfl | rfl <;> rcases b2 with rfl | rfl <;> rcases b3 with rfl | rfl <;> rcases b4 with rfl | rfl <;>
        rcases b5 with rfl | rfl <;> rcases b6 with rfl | rfl <;> first | (exfalso; omega) | simp
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact caseA hx hT hN h1 h6 hg h4 h2 h5 h3
    · let m : Q → Q := fun s => (s.1, s.2.2, s.2.1)
      have hm : Function.Injective m := by decide
      exact caseA hx hT (map m (by decide) (by rintro ⟨_ | _, _ | _, _ | _⟩ ⟨_ | _, _ | _, _ | _⟩ <;> rfl)) ((num_map hm t010).trans h2) ((num_map hm t101).trans h5)
        ((num_map hm t111).trans hg) ((num_map hm t100).trans h4) ((num_map hm t001).trans h1) ((num_map hm t110).trans h6)
        ((num_map hm t011).trans h3)
    · let m : Q → Q := fun s => (s.2.2, s.2.1, s.1)
      have hm : Function.Injective m := by decide
      exact caseA hx hT (map m (by decide) (by rintro ⟨_ | _, _ | _, _ | _⟩ ⟨_ | _, _ | _, _ | _⟩ <;> rfl)) ((num_map hm t100).trans h4) ((num_map hm t011).trans h3)
        ((num_map hm t111).trans hg) ((num_map hm t001).trans h1) ((num_map hm t010).trans h2) ((num_map hm t101).trans h5)
        ((num_map hm t110).trans h6)
  · have : (n1 = 1 ∧ n2 = 1 ∧ n3 = 1 ∧ n4 = 2 ∧ n5 = 2 ∧ n6 = 2) ∨ (n1 = 1 ∧ n4 = 1 ∧ n5 = 1 ∧ n2 = 2 ∧ n3 = 2 ∧ n6 = 2) ∨
        (n4 = 1 ∧ n2 = 1 ∧ n6 = 1 ∧ n1 = 2 ∧ n5 = 2 ∧ n3 = 2) ∨ (n5 = 1 ∧ n6 = 1 ∧ n3 = 1 ∧ n4 = 2 ∧ n1 = 2 ∧ n2 = 2) := by
      have b1 : n1 = 1 ∨ n1 = 2 := by omega
      have b2 : n2 = 1 ∨ n2 = 2 := by omega
      have b3 : n3 = 1 ∨ n3 = 2 := by omega
      have b4 : n4 = 1 ∨ n4 = 2 := by omega
      have b5 : n5 = 1 ∨ n5 = 2 := by omega
      have b6 : n6 = 1 ∨ n6 = 2 := by omega
      clear map hN h1 h2 h3 h4 h5 h6 hg
      rcases b1 with rfl | rfl <;> rcases b2 with rfl | rfl <;> rcases b3 with rfl | rfl <;> rcases b4 with rfl | rfl <;>
        rcases b5 with rfl | rfl <;> rcases b6 with rfl | rfl <;> first | (exfalso; omega) | simp
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact caseB hx hT hN hg h1 h2 h3 h4 h5 h6
    · let m : Q → Q := fun s => (s.2.1, s.1, s.2.2)
      have hm : Function.Injective m := by decide
      exact caseB hx hT (map m (by decide) (by rintro ⟨_ | _, _ | _, _ | _⟩ ⟨_ | _, _ | _, _ | _⟩ <;> rfl)) ((num_map hm t111).trans hg) ((num_map hm t001).trans h1)
        ((num_map hm t100).trans h4) ((num_map hm t101).trans h5) ((num_map hm t010).trans h2) ((num_map hm t011).trans h3)
        ((num_map hm t110).trans h6)
    · let m : Q → Q := fun s => (s.2.2, s.2.1, s.1)
      have hm : Function.Injective m := by decide
      exact caseB hx hT (map m (by decide) (by rintro ⟨_ | _, _ | _, _ | _⟩ ⟨_ | _, _ | _, _ | _⟩ <;> rfl)) ((num_map hm t111).trans hg) ((num_map hm t100).trans h4)
        ((num_map hm t010).trans h2) ((num_map hm t110).trans h6) ((num_map hm t001).trans h1) ((num_map hm t101).trans h5)
        ((num_map hm t011).trans h3)
    · let m : Q → Q := fun s => (s.1 ^^ (s.2.1 ^^ s.2.2), s.2.1, s.2.2)
      have hm : Function.Injective m := by decide
      exact caseB hx hT (map m (by decide) (by rintro ⟨_ | _, _ | _, _ | _⟩ ⟨_ | _, _ | _, _ | _⟩ <;> rfl)) ((num_map hm t111).trans hg) ((num_map hm t101).trans h5)
        ((num_map hm t110).trans h6) ((num_map hm t011).trans h3) ((num_map hm t100).trans h4) ((num_map hm t001).trans h1)
        ((num_map hm t010).trans h2)

omit hx hT in
/-- What is used of an odd ring. -/
lemma ring_facts (nb : ∀ v, (linked T v).card ≤ 2) {R : Finset V} (hR : R ∈ oddRings T) :
    Odd R.card ∧ R ⊆ T.biUnion id ∧ ∀ v ∈ R, (linked T v).card = 2 ∧ ∀ A ∈ linked T v,
      ∃ w ∈ A, w ≠ v ∧ w ∈ R ∧ ∀ u ∈ A, u ∈ R → u = v ∨ u = w := by
  obtain ⟨hs, k, B, v, hB, e⟩ := Finset.mem_filter.1 hR
  have : NeZero k := ⟨by have := hB.one_lt; omega⟩
  have one : (1 : ZMod k) ≠ 0 := fun h => by
    have := congrArg ZMod.val h
    rw [ZMod.val_one'' hB.one_lt.ne', ZMod.val_zero] at this; omega
  have eR : R = Finset.univ.image v := by ext u; rw [e]; simp [eq_comm]
  have vs : ∀ i, v (i + 1) ≠ v i := fun i => hB.rays_inj.ne fun h => one (by simpa using h)
  have Bs : ∀ i, B (i + 1) ≠ B i := fun i => hB.bases_inj.ne fun h => one (by simpa using h)
  have right' : ∀ i, v i ∈ B (i - 1) := fun i => by have := hB.right (i - 1); rwa [sub_add_cancel] at this
  have Bp : ∀ i, B (i - 1) ≠ B i := fun i => hB.bases_inj.ne fun h => one (by simpa [sub_eq_self] using h)
  have vp : ∀ i, v (i - 1) ≠ v i := fun i => hB.rays_inj.ne fun h => one (by simpa [sub_eq_self] using h)
  have l1 : ∀ i, B i ∈ linked T (v i) := fun i =>
    Finset.mem_filter.2 ⟨hB.mem i, hB.left i, v (i + 1), hB.right i, vs i, B (i + 1), hB.mem _, Bs i, hB.left _⟩
  have l2 : ∀ i, B (i - 1) ∈ linked T (v i) := fun i =>
    Finset.mem_filter.2 ⟨hB.mem _, right' i, v (i - 1), hB.left _, vp i, B (i - 1 - 1), hB.mem _, Bp _, right' _⟩
  have L : ∀ i, linked T (v i) = {B i, B (i - 1)} := fun i => (Finset.eq_of_subset_of_card_le (by
    intro A hA
    rcases Finset.mem_insert.1 hA with rfl | hA
    · exact l1 i
    · rw [Finset.mem_singleton.1 hA]; exact l2 i) (by rw [Finset.card_pair (Bp i).symm]; exact nb _)).symm
  have L2 : ∀ i, (linked T (v i)).card = 2 := fun i => by rw [L, Finset.card_pair (Bp i).symm]
  -- the rays of the ring in one of its bases
  have only : ∀ i j, v j ∈ B i → j = i ∨ j = i + 1 := fun i j h => by
    have := linked_move (L2 i) (l1 i) h
    rw [L, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact Or.inl (hB.bases_inj h).symm
    · exact Or.inr (by rw [hB.bases_inj h]; ring)
  refine ⟨?_, Finset.mem_powerset.1 hs, fun u hu => ?_⟩
  · rw [eR, Finset.card_image_of_injective _ hB.rays_inj, Finset.card_univ, ZMod.card]; exact hB.odd
  · obtain ⟨i, rfl⟩ := (e u).1 hu
    refine ⟨L2 i, fun A hA => ?_⟩
    rw [L, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · refine ⟨v (i + 1), hB.right i, vs i, (e _).2 ⟨_, rfl⟩, fun u hu hR => ?_⟩
      obtain ⟨j, rfl⟩ := (e u).1 hR
      rcases only i j hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · refine ⟨v (i - 1), hB.left _, vp i, (e _).2 ⟨_, rfl⟩, fun u hu hR => ?_⟩
      obtain ⟨j, rfl⟩ := (e u).1 hR
      rcases only _ j hu with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (by rw [sub_add_cancel])

omit hx in
/-- Repeated rays against `3|T| - n`. -/
lemma repeated_card {U : Finset V} (h : ∀ v ∈ U, (linked T v).card = 2) : (T.biUnion id).card + U.card ≤ 3 * T.card := by
  have dc : ∑ t ∈ T, t.card = ∑ u ∈ T.biUnion id, {t ∈ T | u ∈ t}.card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := T.biUnion id) (fun t u => u ∈ t)
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun t ht => ?_
    congr 1; ext u
    simp only [Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_biUnion, id]
    exact ⟨fun h => ⟨⟨t, ht, h⟩, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl fun t ht => (hT t ht).card_eq, Finset.sum_const, smul_eq_mul, mul_comm] at dc
  have sub : U ⊆ T.biUnion id := fun v hv => by
    obtain ⟨A, hA⟩ := Finset.card_pos.1 (show 0 < (linked T v).card by rw [h v hv]; norm_num)
    exact Finset.mem_biUnion.2 ⟨A, (Finset.mem_filter.1 hA).1, (Finset.mem_filter.1 hA).2.1⟩
  have c : ∑ u ∈ T.biUnion id, (1 + if u ∈ U then 1 else 0) ≤ ∑ u ∈ T.biUnion id, {t ∈ T | u ∈ t}.card := by
    refine Finset.sum_le_sum fun u hu => ?_
    split_ifs with hU
    · refine (h u hU).ge.trans (Finset.card_le_card fun A hA => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hA).1, (Finset.mem_filter.1 hA).2.1⟩)
    · obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.1 hu
      exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hut⟩⟩
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 sub] at c
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at c
  omega

/-- **At most two odd rings.** -/
theorem rings_le_two (nb : ∀ v, (linked T v).card ≤ 2) (h : 3 * T.card ≤ (T.biUnion id).card + 10) : (oddRings T).card ≤ 2 := by
  by_contra hc
  obtain ⟨R₁, h1, R₂, h2, R₃, h3, n12, n13, n23⟩ := Finset.two_lt_card.1 (not_le.1 hc)
  obtain ⟨o1, -, f1⟩ := ring_facts nb h1
  obtain ⟨o2, -, f2⟩ := ring_facts nb h2
  obtain ⟨o3, -, f3⟩ := ring_facts nb h3
  let U := R₁ ∪ (R₂ ∪ R₃)
  let q : V → Q := fun v => (decide (v ∈ R₁), decide (v ∈ R₂), decide (v ∈ R₃))
  have two : ∀ v ∈ U, (linked T v).card = 2 := fun v hv => by
    simp only [U, Finset.mem_union] at hv
    rcases hv with h | h | h
    · exact (f1 v h).1
    · exact (f2 v h).1
    · exact (f3 v h).1
  -- a ring meets a linked base in an even number of rays
  have ev : ∀ {R : Finset V}, (∀ v ∈ R, (linked T v).card = 2 ∧ ∀ A ∈ linked T v, ∃ w ∈ A, w ≠ v ∧ w ∈ R ∧ ∀ u ∈ A, u ∈ R → u = v ∨ u = w) →
      ∀ v ∈ U, ∀ A ∈ linked T v, ∀ u ∈ A, ∀ w ∈ A, v ≠ u → v ≠ w → u ≠ w → (decide (v ∈ R) ^^ (decide (u ∈ R) ^^ decide (w ∈ R))) = false := by
    intro R f v hv A hA u hu w hw vu vw uw
    have vA := (Finset.mem_filter.1 hA).2.1
    have cA := (hT A (Finset.mem_filter.1 hA).1).card_eq
    have eA : ({v, u, w} : Finset V) = A := Finset.eq_of_subset_of_card_le (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      (by rw [cA, Finset.card_eq_three.2 ⟨v, u, w, vu, vw, uw, rfl⟩])
    have g : ∀ a ∈ A, a ∈ R → ∃ b ∈ A, b ≠ a ∧ b ∈ R ∧ ∀ c ∈ A, c ∈ R → c = a ∨ c = b := fun a ha hR =>
      (f a hR).2 A (linked_move (two v hv) hA ha)
    have inA : ∀ b ∈ A, b = v ∨ b = u ∨ b = w := fun b hb => by rw [← eA] at hb; simpa using hb
    by_cases a1 : v ∈ R <;> by_cases a2 : u ∈ R <;> by_cases a3 : w ∈ R <;> simp only [a1, a2, a3, decide_true, decide_false] <;>
      first
      | rfl
      | exfalso
    · obtain ⟨b, -, -, -, hb⟩ := g v vA a1
      have h1 := (hb u hu a2).resolve_left vu.symm
      have h2 := (hb w hw a3).resolve_left vw.symm
      exact uw (h1.trans h2.symm)
    · obtain ⟨b, bA, bv, bR, -⟩ := g v vA a1
      rcases inA b bA with rfl | rfl | rfl <;> contradiction
    · obtain ⟨b, bA, bv, bR, -⟩ := g u hu a2
      rcases inA b bA with rfl | rfl | rfl <;> contradiction
    · obtain ⟨b, bA, bv, bR, -⟩ := g w hw a3
      rcases inA b bA with rfl | rfl | rfl <;> contradiction
  have hN : Net T U q := by
    refine ⟨fun v => ?_, two, fun v hv A hA u hu w hw a b c => ?_⟩
    · simp only [U, q, o, Finset.mem_union, ne_eq, Prod.mk.injEq, decide_eq_false_iff_not]; tauto
    · exact Prod.ext (ev f1 v hv A hA u hu w hw a b c) (Prod.ext (ev f2 v hv A hA u hu w hw a b c) (ev f3 v hv A hA u hu w hw a b c))
  have h10 : U.card ≤ 10 := by have := repeated_card hT two; omega
  have diff : ∀ {R S : Finset V}, R ⊆ U → S ⊆ U → R ≠ S → (U.filter fun v => (decide (v ∈ R) ^^ decide (v ∈ S)) = true).card ≠ 0 := by
    intro R S hR hS ne h
    refine ne (Finset.ext fun v => ?_)
    have h := Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 h) v
    rw [Finset.mem_filter] at h
    by_cases a : v ∈ R <;> by_cases b : v ∈ S <;> simp [a, b] at h ⊢
    · exact h (hR a)
    · exact h (hS b)
  have s1 : R₁ ⊆ U := Finset.subset_union_left
  have s2 : R₂ ⊆ U := Finset.subset_union_left.trans Finset.subset_union_right
  have s3 : R₃ ⊆ U := Finset.subset_union_right.trans Finset.subset_union_right
  have eq : ∀ {R : Finset V}, R ⊆ U → (U.filter fun v => decide (v ∈ R) = true) = R := fun {R} h => by
    ext v; simp only [Finset.mem_filter, decide_eq_true_eq]; exact ⟨fun a => a.2, fun a => ⟨h a, a⟩⟩
  exact no_net hx hT hN h10 (by simp only [q]; rwa [eq s1]) (by simp only [q]; rwa [eq s2]) (by simp only [q]; rwa [eq s3])
    (diff s1 s2 n12) (diff s1 s3 n13) (diff s2 s3 n23)

end

end OddCycles
