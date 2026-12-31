import ForcedCosts.Nine
import TwoZeros.Main

/-! # 056bi section 4: what follows from the uniqueness of the twenty rays

First the kernel computations on the known twenty rays: none of the eleven bases can be left out, and 17, 18 is the only pair with 00 forbidden. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets CubicArrows
open ClosedNeighbourhood (OneDegree degIn)
open TwoZeros (twenty at21 ofMask masks bases20)

namespace ForcedCosts

/-! ### Kernel computations -/

/-- The eleven bases of the twenty rays, as sets of labels. -/
def tri (k : Fin 11) : Finset (Fin 20) := (![{0, 1, 17}, {0, 2, 4}, {0, 6, 7}, {2, 3, 18}, {2, 8, 9}, {4, 5, 19}, {5, 10, 11}, {6, 10, 12}, {7, 14, 15},
  {8, 11, 13}, {9, 14, 16}] : Fin 11 → Finset (Fin 20)) k

/-- For each base a set of rays, 17 and 18 not in it, that meets the ten others. -/
def dropBase (k : Fin 11) : ℕ := (![24676, 16746, 17690, 20769, 18522, 17673, 16730, 16681, 591113, 16486, 559174] : Fin 11 → ℕ) k

theorem dropBase_ok : (∀ k, (dropBase k).testBit 17 = false ∧ (dropBase k).testBit 18 = false) ∧
    (∀ k, ∀ i j : Fin 20, (dropBase k).testBit i = true → (dropBase k).testBit j = true → at21 i j = false) ∧
    ∀ k k', k ≠ k' → ∃ i ∈ tri k', (dropBase k).testBit i.val = true := by decide +kernel

theorem tri_all : ∀ i j k : Fin 20, i < j → j < k → at21 i j = true → at21 i k = true → at21 j k = true → ∃ m, tri m = {i, j, k} := by decide +kernel

theorem only_pair : ∀ i j : Fin 20, i < j → (i ≠ 17 ∨ j ≠ 18) → ∃ O ∈ masks, O.testBit i = false ∧ O.testBit j = false := by decide +kernel

theorem at21_symm' : ∀ i j : Fin 20, at21 i j = at21 j i := by decide +kernel

/-- A base of the twenty rays is one of the eleven. -/
theorem tri_of {s : Finset (Fin 20)} (hc : s.card = 3) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → at21 i j = true) : ∃ m, tri m = s := by
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.1 hc
  have a1 := h i (by simp) j (by simp) hij
  have a2 := h i (by simp) k (by simp) hik
  have a3 := h j (by simp) k (by simp) hjk
  have b1 := at21_symm' i j ▸ a1
  have b2 := at21_symm' i k ▸ a2
  have b3 := at21_symm' j k ▸ a3
  have p : ∀ {a b c : Fin 20}, ({a, b, c} : Finset (Fin 20)) = {i, j, k} → (∃ m, tri m = {a, b, c}) → ∃ m, tri m = {i, j, k} := fun e h => e ▸ h
  rcases lt_or_gt_of_ne hij with l1 | l1 <;> rcases lt_or_gt_of_ne hik with l2 | l2 <;> rcases lt_or_gt_of_ne hjk with l3 | l3
  · exact tri_all i j k l1 l3 a1 a2 a3
  · exact p (by ext; simp; tauto) (tri_all i k j l2 l3 a2 a1 b3)
  · exact absurd (l1.trans l3) (not_lt.2 l2.le)
  · exact p (by ext; simp; tauto) (tri_all k i j l2 l1 b2 b3 a1)
  · exact p (by ext; simp; tauto) (tri_all j i k l1 l2 b1 a3 a2)
  · exact absurd (l1.trans l2) (not_lt.2 l3.le)
  · exact p (by ext; simp; tauto) (tri_all j k i l3 l2 a3 b1 b2)
  · exact p (by ext; simp; tauto) (tri_all k j i l3 l1 b3 b2 b1)

/-! ### Transport -/

section move
variable {Y : Type} {y : Y → E} {L : E ≃ₗᵢ[ℝ] E} {l : Fin 20 ≃ Y}

theorem orth_move (hl : ∀ i, ∃ r : ℝ, r ≠ 0 ∧ y (l i) = r • L (twenty i)) (i j : Fin 20) : ⟪y (l i), y (l j)⟫_ℝ = 0 ↔ at21 i j = true := by
  obtain ⟨r, hr, e⟩ := hl i
  obtain ⟨s, hs, e'⟩ := hl j
  rw [e, e', real_inner_smul_left, real_inner_smul_right, L.inner_map_map, ← TwoZeros.twenty_orth]
  simp [hr, hs, BowTies.Orth]

/-- A colouring of the twenty rays, moved. -/
theorem col_move (hl : ∀ i, ∃ r : ℝ, r ≠ 0 ∧ y (l i) = r • L (twenty i)) {O : ℕ} (hO : O ∈ masks) :
    BowTies.IsColouring y Set.univ {v | O.testBit (l.symm v).val = true} := by
  have hc := (TwoZeros.colouring_iff _).2 ⟨O, hO, rfl⟩
  have o : ∀ v w, BowTies.Orth y v w ↔ BowTies.Orth twenty (l.symm v) (l.symm w) := fun v w => by
    rw [TwoZeros.twenty_orth, ← orth_move hl, l.apply_symm_apply, l.apply_symm_apply]; rfl
  refine ⟨fun _ _ => trivial, fun v hv w hw hvw k => hc.not_orth _ hv _ hw (fun e => hvw (l.symm.injective e)) ((o v w).1 k), fun T hT _ => ?_⟩
  exact hc.meets (fun i => l.symm (T i)) (fun i j hij => (o _ _).1 (hT i j hij)) fun _ => trivial

/-- **The pair is unique**: on at most twenty rays 00 is forbidden at only one pair. -/
theorem unique_pair (hU : UniqueTwenty) [Fintype Y] (hy : BowTies.IsRays y) (hc : Fintype.card Y ≤ 20) {a b p q : Y} (hab : a ≠ b) (hpq : p ≠ q)
    (h1 : OneCut.ForbidsZeroZero y a b) (h2 : OneCut.ForbidsZeroZero y p q) : (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
  obtain ⟨L, l, hl, hlab⟩ := hU Y y a b hy hab h1 hc
  have key : ∀ i j : Fin 20, i < j → (l i ∈ ({p, q} : Set Y)) → l j ∈ ({p, q} : Set Y) → i = 17 ∧ j = 18 := by
    intro i j hij hi hj
    by_contra hno
    obtain ⟨O, hO, b1, b2⟩ := only_pair i j hij (by tauto)
    have f : ∀ v ∈ ({p, q} : Set Y), v = l i ∨ v = l j := by
      have : l i ≠ l j := fun e => hij.ne (l.injective e)
      rintro v (rfl | rfl) <;> rcases hi with e | e <;> rcases hj with e' | e' <;> first | exact Or.inl e.symm | exact Or.inr e'.symm | skip
      all_goals exact absurd (e.trans (Eq.symm e')) this
    rcases h2 _ (col_move hl hO) with k | k
    · rcases f p (by simp) with e | e <;> · rw [e] at k; simp [b1, b2] at k
    · rcases f q (by simp) with e | e <;> · rw [e] at k; simp [b1, b2] at k
  have hne : l.symm p ≠ l.symm q := fun e => hpq (l.symm.injective e)
  have res : (p = l 17 ∧ q = l 18) ∨ (p = l 18 ∧ q = l 17) := by
    rcases lt_or_gt_of_ne hne with k | k
    · obtain ⟨e1, e2⟩ := key _ _ k (by simp) (by simp)
      left; rw [← e1, ← e2]; simp
    · obtain ⟨e1, e2⟩ := key _ _ k (by simp) (by simp)
      right; rw [← e1, ← e2]; simp
  rcases hlab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact res
  · exact res.symm

end move

open Classical

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {A B t : Finset V} {S c : Set V} {a b p q u v w z : V}

/-! ### At most ten bases on at most twenty rays -/

/-- Two rays of the bases, both 0. -/
theorem two_free_ten (hU : UniqueTwenty) (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h10 : F.card ≤ 10) (h20 : (cover F).ncard ≤ 20)
    (hp : p ∈ cover F) (hq : q ∈ cover F) (hpq : p ≠ q) : ∃ c, Colours (orthGraph x) F c ∧ p ∉ c ∧ q ∉ c := by
  by_contra hno
  push Not at hno
  have hf : OneCut.ForbidsZeroZero (fun v : cover F => x v) ⟨p, hp⟩ ⟨q, hq⟩ := fun d hd => by
    have k := hno _ (colours_of_col hF subset_rfl (OneCut.isColouring_image hd))
    by_contra h
    push Not at h
    exact h.2 (by simpa [hq] using k (by simpa [hp] using h.1))
  obtain ⟨L, l, hl, hlab⟩ := hU (cover F) _ ⟨p, hp⟩ ⟨q, hq⟩ (OneCut.isRays_sub (bow hx)) (fun e => hpq (congrArg Subtype.val e)) hf
    (by rwa [sub_card])
  have ov : ∀ i j : Fin 20, ⟪x (l i), x (l j)⟫_ℝ = 0 ↔ at21 i j = true := fun i j => orth_move (y := fun v : cover F => x v) hl i j
  -- every base of the list is one of the eleven, so one of the eleven is not in the list
  have each : ∀ t ∈ F, ∃ m, tri m = Finset.univ.filter fun i => (l i : V) ∈ t := fun t ht => by
    have hb := hF t ht
    refine tri_of ?_ fun i hi j hj hij => ?_
    · have e : (Finset.univ.filter fun i => (l i : V) ∈ t).map ⟨fun i => (l i : V), fun i j e => l.injective (Subtype.ext e)⟩ = t := by
        ext w
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rintro ⟨i, h, rfl⟩; exact h, fun h => ⟨l.symm ⟨w, t, ht, h⟩, by rw [l.apply_symm_apply]; exact h, by change ((l (l.symm _) : cover F) : V) = w; rw [l.apply_symm_apply]⟩⟩
      rw [← hb.card_eq, ← Finset.card_map ⟨fun i => (l i : V), fun i j e => l.injective (Subtype.ext e)⟩, e]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact (ov i j).1 (adj_in hb hi hj fun e => hij (l.injective (Subtype.ext e))).2
  choose! μ hμ using each
  obtain ⟨k, hk⟩ : ∃ k, k ∉ F.image μ := by
    by_contra h
    push Not at h
    have : (Finset.univ : Finset (Fin 11)).card ≤ (F.image μ).card := Finset.card_le_card fun k _ => h k
    have := Finset.card_image_le (s := F) (f := μ)
    simp at *; omega
  obtain ⟨d1, d2, d3⟩ := dropBase_ok
  let d : Set V := {v | ∃ i, (l i : V) = v ∧ (dropBase k).testBit i.val = true}
  have hd : Colours (orthGraph x) F d := by
    refine ⟨?_, fun t ht => ?_⟩
    · rintro _ ⟨i, rfl, hi⟩ _ ⟨j, rfl, hj⟩ o
      exact Bool.false_ne_true ((d2 k i j hi hj).symm.trans ((ov i j).1 o.2))
    · obtain ⟨i, hi, hb⟩ := d3 k (μ t) fun e => hk (e ▸ Finset.mem_image_of_mem μ ht)
      rw [hμ t ht] at hi
      exact ⟨l i, by simpa using hi, i, rfl, hb⟩
  have off : ∀ i : Fin 20, (dropBase k).testBit i.val = false → (l i : V) ∉ d := by
    rintro i hi ⟨j, e, hj⟩
    obtain rfl := l.injective (Subtype.ext e)
    exact Bool.false_ne_true (hi.symm.trans hj)
  have o17 := off 17 (d1 k).1
  have o18 := off 18 (d1 k).2
  rcases hlab with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have e1 : p = l 17 := congrArg Subtype.val e1
    have e2 : q = l 18 := congrArg Subtype.val e2
    exact o18 (e2 ▸ hno d hd (e1 ▸ o17))
  · have e1 : p = l 18 := congrArg Subtype.val e1
    have e2 : q = l 17 := congrArg Subtype.val e2
    exact o17 (e2 ▸ hno d hd (e1 ▸ o18))

/-- **Any two rays are both 0 in some colouring of at most ten bases on at most twenty rays.**  Here `F` is any list of bases (the text: "required
bases"), not only the list of all bases. -/
theorem small_free_ten (hU : UniqueTwenty) (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h10 : F.card ≤ 10) (h20 : (cover F).ncard ≤ 20)
    {Z : Finset V} (h2 : Z.card ≤ 2) : ∃ c, Colours (orthGraph x) F c ∧ ∀ z ∈ Z, z ∉ c := by
  by_cases hne : (cover F).Nonempty
  · obtain ⟨r, t, ht, hr⟩ := hne
    obtain ⟨p, q, hp, hq, hpq, hZ⟩ : ∃ p q, p ∈ cover F ∧ q ∈ cover F ∧ p ≠ q ∧ ∀ z ∈ Z, z ∈ cover F → z = p ∨ z = q := by
      have other : ∀ p, ∃ q ∈ cover F, q ≠ p := fun p => by
        obtain ⟨q, hq, h⟩ := Finset.exists_mem_ne (s := t) (by rw [(hF t ht).card_eq]; norm_num) p
        exact ⟨q, ⟨t, ht, hq⟩, h⟩
      by_cases h : ∃ p ∈ Z, p ∈ cover F
      · obtain ⟨p, hp, hp'⟩ := h
        by_cases h' : ∃ q ∈ Z, q ≠ p ∧ q ∈ cover F
        · obtain ⟨q, hq, hqp, hq'⟩ := h'
          have e : ({p, q} : Finset V) = Z := Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hp, hq]) (by rwa [Finset.card_pair hqp.symm])
          exact ⟨p, q, hp', hq', hqp.symm, fun z hz _ => by rw [← e] at hz; simpa using hz⟩
        · push Not at h'
          obtain ⟨q, hq, hqp⟩ := other p
          exact ⟨p, q, hp', hq, hqp.symm, fun z hz k => Or.inl (by by_contra n; exact h' z hz n k)⟩
      · push Not at h
        obtain ⟨q, hq, hqp⟩ := other r
        exact ⟨r, q, ⟨t, ht, hr⟩, hq, hqp.symm, fun z hz k => absurd k (h z hz)⟩
    obtain ⟨c, hc, k1, k2⟩ := two_free_ten hU hx hF h10 h20 hp hq hpq
    exact ⟨_, colours_trim hc, fun z hz k => by rcases hZ z hz k.2 with rfl | rfl; exacts [k1 k.1, k2 k.1]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨∅, ⟨by simp, fun t ht => ?_⟩, by simp⟩
    obtain ⟨r, hr⟩ : t.Nonempty := Finset.card_pos.1 (by rw [(hF t ht).card_eq]; norm_num)
    have : r ∈ cover F := ⟨t, ht, hr⟩
    rw [hne] at this; exact this.elim

/-- With the common perpendicular among the vectors. -/
theorem ten_perp' (hU : UniqueTwenty) (h19 : OneDegree 19) (h23 : ForcedOne.OneNeeds 23) (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t)
    (h10 : F.card ≤ 10) (au : (orthGraph x).Adj a u) (aw : (orthGraph x).Adj a w) (uw : (orthGraph x).Adj u w) (hu : Never x F u) (hw : Never x F w) :
    21 ≤ (cover F).ncard := by
  by_contra hlt
  have h1 := frame_one hF au aw uw hu hw
  have hS : (cover F ∪ {a, u, w}).Finite := cover_finite.union (by simp)
  have c1 := one_card h23 hx hS h1 (by simp)
  -- so the three rays are new
  have e : cover F ∪ {a, u, w} = cover F ∪ (↑(({a, u, w} : Finset V) \ rayset F) : Set V) := by
    ext z; simp only [Set.mem_union, Finset.coe_sdiff, Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, Finset.mem_coe, mem_rayset]; tauto
  have c2 := Set.ncard_union_le (cover F) (↑(({a, u, w} : Finset V) \ rayset F) : Set V)
  rw [← e, Set.ncard_coe_finset] at c2
  have c3 := Finset.card_sdiff_add_card_inter ({a, u, w} : Finset V) (rayset F)
  have c4 := Finset.card_le_three (a := a) (b := u) (c := w)
  have c5 : (({a, u, w} : Finset V) ∩ rayset F).card = 0 := by omega
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at c5
  have ha : a ∉ cover F := fun k => c5 a (Finset.mem_inter.2 ⟨by simp, mem_rayset.2 k⟩)
  have hw' : w ∉ cover F := fun k => c5 w (Finset.mem_inter.2 ⟨by simp, mem_rayset.2 k⟩)
  have k := one_deg h19 hx hS h1 (by simp) (by simp) au
  have k2 := le_degIn (x := x) (w := u) hS (Z := insert a (insert w (nb x F u))) (by
    intro z hz
    simp only [Finset.mem_insert, mem_nb] at hz
    rcases hz with rfl | rfl | hz
    exacts [⟨by simp, au.symm⟩, ⟨by simp, uw⟩, ⟨Or.inl hz.1, hz.2⟩])
  rw [Finset.card_insert_of_notMem (by simp [aw.ne, mem_nb, ha]), Finset.card_insert_of_notMem (by simp [mem_nb, hw'])] at k2
  obtain ⟨c, hc, h0⟩ := small_free_ten hU hx hF h10 (by omega) (Z := nb x F u) (by omega)
  obtain ⟨z, z1, z2, z3⟩ := hu.hit hc
  exact h0 z (mem_nb.2 ⟨z2, z3⟩) z1

/-- **056bi section 4, two perpendicular forced zeros.**  At most ten required bases never let either of two perpendicular rays `u`, `w` be 1.  Then the
bases have **at least 21 rays**.  `u`, `w` may lie in the bases or not. -/
theorem ten_perp (hU : UniqueTwenty) (h19 : OneDegree 19) (h23 : ForcedOne.OneNeeds 23) (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t)
    (h10 : F.card ≤ 10) (uw : (orthGraph x).Adj u w) (hu : Never x F u) (hw : Never x F w) : 21 ≤ (cover F).ncard := by
  obtain ⟨V', x', φ, a, hφ, hx', hr, au, aw⟩ := exists_third hx uw
  have := ten_perp' hU h19 h23 hr (base_lift hφ hx' hF) (by rwa [card_lift hφ]) au aw ((adj_lift hφ hx').2 uw) (hu.lift hφ hx') (hw.lift hφ hx')
  rwa [cover_lift hφ, Set.ncard_image_of_injective _ hφ] at this

end ForcedCosts
