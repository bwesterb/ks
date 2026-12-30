import SixCycles.Four
import SixCycles.Degrees

/-!
# The classification for 13 centres and four loose bases (046c, section 5)
-/

open scoped InnerProductSpace

namespace SixCycles

open Classical TriangleRules SharedOnce SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget

/-- **The classification for graphs**: six vertices of degree three and four of degree two, no two of the latter joined, no triangle and no
four-cycle. -/
theorem four_graphs {W : Type} [DecidableEq W] {H : SimpleGraph W} {S₃ S₂ : Finset W} (dj : Disjoint S₃ S₂) (th : Thin H (S₃ ∪ S₂)) (c3 : S₃.card = 6) (c2 : S₂.card = 4)
    (d3 : ∀ a ∈ S₃, (nb H (S₃ ∪ S₂) a).card = 3) (d2 : ∀ a ∈ S₂, (nb H (S₃ ∪ S₂) a).card = 2) (no : ∀ a ∈ S₂, ∀ b ∈ S₂, ¬H.Adj a b) :
    ∃ (g : Fin 4) (B : Fin 10 → W), Function.Injective B ∧ (∀ t, (∃ i, B i = t) ↔ t ∈ S₃ ∨ t ∈ S₂) ∧ ∀ i j, H.Adj (B i) (B j) ↔ Joined g i j := by
  -- the numbering by increasing degree
  let e₀ : Fin 6 ≃ S₃ := (S₃.equivFinOfCardEq c3).symm
  let f : Fin 6 → ℕ := fun a => (nb H S₃ (e₀ a)).card
  let e : Fin 6 ≃ S₃ := (Tuple.sort f).trans e₀
  let u : Fin 6 → W := fun a => (e a).1
  have um : ∀ a, u a ∈ S₃ := fun a => (e a).2
  have ui : ∀ a b, u a = u b ↔ a = b := fun a b => ⟨fun h => e.injective (Subtype.ext h), fun h => h ▸ rfl⟩
  have us : ∀ s ∈ S₃, ∃ a, u a = s := fun s hs => ⟨e.symm ⟨s, hs⟩, by simp [u]⟩
  have mo : Monotone fun a => (nb H S₃ (u a)).card := Tuple.monotone_sort f
  have l3 : ∀ a, u a ∈ S₃ ∪ S₂ := fun a => Finset.mem_union_left _ (um a)
  -- the neighbours of the vertices of degree two
  have nD : ∀ D ∈ S₂, ∃ a b : Fin 6, a ≠ b ∧ ∀ c, H.Adj D (u c) ↔ c = a ∨ c = b := by
    intro D hD
    obtain ⟨s, t, st, h⟩ := Finset.card_eq_two.1 (d2 D hD)
    have m : ∀ c, c ∈ S₃ ∪ S₂ ∧ H.Adj D c ↔ c = s ∨ c = t := fun c => by rw [← mem_nb, h]; simp
    have in3 : ∀ c, (c = s ∨ c = t) → ∃ a, u a = c := fun c hc => by
      obtain ⟨h1, h2⟩ := (m c).2 hc
      rcases Finset.mem_union.1 h1 with h1 | h1
      · exact us c h1
      · exact absurd h2 (no D hD c h1)
    obtain ⟨a, rfl⟩ := in3 s (Or.inl rfl)
    obtain ⟨b, rfl⟩ := in3 t (Or.inr rfl)
    exact ⟨a, b, fun h => st (h ▸ rfl), fun c => by rw [← ui c a, ← ui c b, ← m]; simp [l3 c]⟩
  have two : ∀ D ∈ S₂, (Finset.univ.filter fun c => H.Adj D (u c)).card = 2 := fun D hD => by
    obtain ⟨a, b, ab, h⟩ := nD D hD
    rw [show (Finset.univ.filter fun c => H.Adj D (u c)) = {a, b} by ext c; simp [h]]
    exact Finset.card_pair ab
  -- `F` and `C`
  obtain ⟨F, F15, hF⟩ := mk (fun a b => H.Adj (u a) (u b)) (fun _ _ h => h.symm) (fun _ h => h.ne rfl)
  obtain ⟨C, C15, hC⟩ := mk (fun a b => a ≠ b ∧ ∃ D ∈ S₂, H.Adj D (u a) ∧ H.Adj D (u b)) (fun _ _ ⟨h, D, h1, h2, h3⟩ => ⟨h.symm, D, h1, h3, h2⟩) (fun _ h => h.1 rfl)
  have dg_card : ∀ (F : ℕ) (a : Fin 6), dgr F a = (Finset.univ.filter fun b : Fin 6 => ed F a b = true).card := fun F a => by
    rw [dgr_sum, Finset.card_filter]
    exact Finset.sum_congr rfl fun b _ => by cases ed F a b <;> rfl
  have dF : ∀ a : Fin 6, dgr F a = (nb H S₃ (u a)).card := fun a => by
    rw [dg_card, ← Finset.card_image_of_injective _ (fun a b h => (ui a b).1 h : Function.Injective u)]
    congr 1; ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_nb, hF]
    constructor
    · rintro ⟨b, h, rfl⟩; exact ⟨um b, h⟩
    · rintro ⟨h1, h2⟩; obtain ⟨b, rfl⟩ := us w h1; exact ⟨b, h2, rfl⟩
  have dC : ∀ a : Fin 6, dgr C a = (nb H S₂ (u a)).card := fun a => by
    rw [dg_card]
    have := Finset.card_mul_eq_card_mul (s := nb H S₂ (u a)) (t := Finset.univ.filter fun b : Fin 6 => ed C a b = true) (m := 1) (n := 1)
      (fun D b => H.Adj D (u b)) (fun D hD => ?_) (fun b hb => ?_)
    · rw [mul_one, mul_one] at this; exact this.symm
    · obtain ⟨h1, h2⟩ := mem_nb.1 hD
      obtain ⟨p, q, pq, h⟩ := nD D h1
      have key : ∀ q, q ≠ a → (∀ c, H.Adj D (u c) ↔ c = a ∨ c = q) →
          (Finset.bipartiteAbove (fun D b => H.Adj D (u b)) (Finset.univ.filter fun b : Fin 6 => ed C a b = true) D).card = 1 := fun q qa h => by
        refine Finset.card_eq_one.2 ⟨q, ?_⟩
        ext c
        simp only [Finset.mem_bipartiteAbove, Finset.mem_filter, Finset.mem_univ, true_and, hC, Finset.mem_singleton, h]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact h2.resolve_left h1.symm
        · rintro rfl; exact ⟨⟨qa.symm, D, h1, (h a).2 (Or.inl rfl), (h c).2 (Or.inr rfl)⟩, Or.inr rfl⟩
      rcases (h a).1 h2.symm with rfl | rfl
      · exact key q pq.symm h
      · exact key p pq fun c => by rw [h, or_comm]
    · obtain ⟨ab, D, hD, h1, h2⟩ := (hC a b).1 (Finset.mem_filter.1 hb).2
      refine Finset.card_eq_one.2 ⟨D, ?_⟩
      ext D'
      simp only [Finset.mem_bipartiteBelow, mem_nb, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h3, h4⟩, h5⟩
        by_contra n
        exact th.four _ (l3 a) _ (Finset.mem_union_right _ h3) _ (l3 b) _ (Finset.mem_union_right _ hD) (fun h => ab ((ui a b).1 h)) n h4 h5 h2.symm h1
      · rintro rfl; exact ⟨⟨hD, h1.symm⟩, h2⟩
  have sum3 : ∀ a : Fin 6, dgr F a + dgr C a = 3 := fun a => by
    rw [dF, dC, ← d3 _ (um a), ← Finset.card_union_of_disjoint]
    · congr 1; ext w; simp only [Finset.mem_union, mem_nb]; tauto
    · exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _) (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) dj)
  have s8 : ∑ a : Fin 6, dgr C a = 8 := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (Finset.univ : Finset (Fin 6))) (t := S₂) (fun a D => H.Adj (u a) D)
    rw [Finset.sum_congr rfl fun D hD => (show (Finset.bipartiteBelow (fun a D => H.Adj (u a) D) Finset.univ D).card = 2 by
      rw [← two D hD]; congr 1; ext c; simp [H.adj_comm])] at this
    rw [Finset.sum_const, c2] at this
    rw [Finset.sum_congr rfl fun a _ => dC a]; exact this
  have f5 : pop 15 F = 5 := by
    have h := pop_dgr F
    have s := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 6)) = _) fun a _ => sum3 a
    rw [Finset.sum_add_distrib, s8, Fin.sum_univ_six] at s
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at s
    have s : dgr F 0 + dgr F 1 + dgr F 2 + dgr F 3 + dgr F 4 + dgr F 5 + 8 = 6 * 3 := s
    omega
  -- `F` has no triangle and no four-cycle, and the ends of the connectors are not near each other
  have fin6 : ∀ a ∈ six6, ∃ a' : Fin 6, a = a' := fun a ha => ⟨⟨a, mem_six.1 ha⟩, rfl⟩
  have eF : ∀ a b : Fin 6, ed F a b = decide (H.Adj (u a) (u b)) := fun a b => by rw [Bool.eq_iff_iff, hF, decide_eq_true_iff]
  have thB : thinB F = true := by
    simp only [thinB, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    intro a ha b hb
    obtain ⟨a, rfl⟩ := fin6 a ha
    obtain ⟨b, rfl⟩ := fin6 b hb
    by_cases ab : Nat.blt a b = false
    · exact Or.inl ab
    have ab' : u a ≠ u b := fun h => ab (by rw [(ui a b).1 h]; exact blt_self _)
    refine Or.inr ⟨?_, ?_⟩
    · by_cases h : H.Adj (u a) (u b)
      · right; intro c hc; obtain ⟨c, rfl⟩ := fin6 c hc
        rw [eF, eF, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_contra n; push Not at n
        exact th.three _ (l3 a) _ (l3 b) _ (l3 c) h n.2 n.1.symm
      · left; rw [eF]; exact decide_eq_false h
    · intro c hc; obtain ⟨c, rfl⟩ := fin6 c hc
      by_cases h : H.Adj (u a) (u c) ∧ H.Adj (u b) (u c)
      · right; intro d hd; obtain ⟨d, rfl⟩ := fin6 d hd
        by_cases cd : Nat.blt c d = false
        · exact Or.inl cd
        have cd' : u c ≠ u d := fun h => cd (by rw [(ui c d).1 h]; exact blt_self _)
        right
        rw [eF, eF, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_contra n; push Not at n
        exact th.four _ (l3 a) _ (l3 c) _ (l3 b) _ (l3 d) ab' cd' h.1 h.2.symm n.2 n.1.symm
      · left
        rw [eF, eF, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        tauto
  have alB : ∀ i < 15, C.testBit i = true → allow F i = true := by
    intro i hi hb
    have look : ∀ i < 15, ∃ a b : Fin 6, a ≠ b ∧ ends i = (a.1, b.1) ∧ ix a b = i := by
      have : ∀ i : Fin 15, ∃ a b : Fin 6, a ≠ b ∧ ends i = (a.1, b.1) ∧ ix a b = i := by decide +kernel
      exact fun i hi => this ⟨i, hi⟩
    obtain ⟨a, b, ab, h1, h2⟩ := look i hi
    have hc : ed C a b = true := by
      have : Nat.beq (a : ℕ) b = false := by
        rw [Bool.eq_false_iff]; intro h; exact ab (Fin.ext (Nat.eq_of_beq_eq_true h))
      rw [ed, this, Bool.cond_false, h2, bt_eq, hb]
    obtain ⟨-, D, hD, a1, a2⟩ := (hC a b).1 hc
    simp only [allow, h1, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨by rw [eF]; exact decide_eq_false fun h => th.three _ (Finset.mem_union_right _ hD) _ (l3 a) _ (l3 b) a1 h a2.symm, fun c hc => ?_⟩
    obtain ⟨c, rfl⟩ := fin6 c hc
    rw [eF, eF, Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
    by_contra n; push Not at n
    exact th.four _ (Finset.mem_union_right _ hD) _ (l3 a) _ (l3 c) _ (l3 b)
      (fun h => Finset.disjoint_left.1 dj (um c) (h ▸ hD)) (fun h => ab ((ui a b).1 h)) a1 n.1 n.2.symm a2.symm
  have moB : ∀ a < 5, dgr F a ≤ dgr F (a + 1) := fun a ha => by
    have := mo (show (⟨a, by omega⟩ : Fin 6) ≤ ⟨a + 1, by omega⟩ from Nat.le_succ a)
    simp only [← dF] at this; exact this
  obtain ⟨g, σ, σ6, hσ⟩ := numbering F15 C15 f5 moB thB alB fun a ha => sum3 ⟨a, ha⟩
  let τ : Fin 6 → Fin 6 := fun i => ⟨σ i, σ6 i⟩
  have τi : Function.Injective τ := by
    intro i j h
    by_contra n
    have h' : σ i = σ j := congrArg Fin.val h
    rcases lt_or_gt_of_ne n with l | l
    · exact (hσ i j l).1 h'
    · exact (hσ j i l).1 h'.symm
  have τF : ∀ i j, H.Adj (u (τ i)) (u (τ j)) ↔ ed (canon.get g).1 i j = true := by
    intro i j
    rw [← hF]
    rcases lt_trichotomy i j with l | rfl | l
    · rw [← (hσ i j l).2.1]
    · rw [ed_self, ed_self]
    · rw [ed_comm _ _ _ i.2 j.2, ← (hσ j i l).2.1, ed_comm _ _ _ (σ6 j) (σ6 i)]
  have ex : ∀ j : Fin 4, ∃ D ∈ S₂, ∀ c, H.Adj D (u (τ c)) ↔ c = (conn g j).1 ∨ c = (conn g j).2 := by
    intro j
    have h := (hσ _ _ (conn_lt g j)).2.2
    rw [conn_ed] at h
    obtain ⟨n, D, hD, h1, h2⟩ := (hC (τ (conn g j).1) (τ (conn g j).2)).1 h
    obtain ⟨p, q, pq, hh⟩ := nD D hD
    refine ⟨D, hD, fun c => ?_⟩
    rw [hh, ← τi.eq_iff (a := c), ← τi.eq_iff (a := c)]
    have h1 := (hh _).1 h1
    have h2 := (hh _).1 h2
    generalize τ (conn g j).1 = y at *
    generalize τ (conn g j).2 = z at *
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl n
    · rfl
    · exact or_comm
    · exact absurd rfl n
  choose D D2 hD using ex
  have Di : Function.Injective D := fun j k h => conn_inj g j k fun i => by rw [← hD, h, hD]
  have Ds : ∀ s ∈ S₂, ∃ j, D j = s := by
    have : Finset.univ.image D = S₂ := Finset.eq_of_subset_of_card_le (fun s hs => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs; exact D2 j) (by rw [Finset.card_image_of_injective _ Di, c2]; simp)
    intro s hs; rw [← this] at hs; obtain ⟨j, -, h⟩ := Finset.mem_image.1 hs; exact ⟨j, h⟩
  have τs : Function.Surjective τ := Finite.surjective_of_injective τi
  let B : Fin (6 + 4) → W := Fin.append (fun i => u (τ i)) D
  have B1 : ∀ i, B (Fin.castAdd 4 i) = u (τ i) := fun i => Fin.append_left _ _ i
  have B2 : ∀ i, B (Fin.natAdd 6 i) = D i := fun i => Fin.append_right _ _ i
  refine ⟨g, B, ?_, ?_, ?_⟩
  · intro (i : Fin (6 + 4)) (j : Fin (6 + 4))
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp only [B1, B2] <;> intro h
    · rw [τi ((ui _ _).1 h)]
    · exact absurd (D2 j) (Finset.disjoint_left.1 dj (h ▸ um _))
    · exact absurd (D2 i) (Finset.disjoint_left.1 dj (h ▸ um _))
    · rw [Di h]
  · intro t
    constructor
    · rintro ⟨(i : Fin (6 + 4)), rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [B1]; exact Or.inl (um _)
      · rw [B2]; exact Or.inr (D2 i)
    · rintro (h | h)
      · obtain ⟨a, rfl⟩ := us t h; obtain ⟨i, rfl⟩ := τs a; exact ⟨_, B1 i⟩
      · obtain ⟨j, rfl⟩ := Ds t h; exact ⟨_, B2 j⟩
  · intro (i : Fin (6 + 4)) (j : Fin (6 + 4))
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp only [B1, B2]
    · rw [τF]; exact (joined_33 g i j).symm
    · rw [H.adj_comm, hD]; exact (joined_32 g i j).symm
    · rw [hD]; exact ((joined_comm).trans (joined_32 g j i)).symm
    · exact ⟨fun h => absurd h (no _ (D2 i) _ (D2 j)), fun h => absurd h (joined_22 g i j)⟩

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

/-- The bases with a centre have all their joined bases among themselves. -/
lemma nb_NN (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) {A : Finset V} (hA : A ∈ NN T) :
    (nb (GB V) (NN T) A).card = dg T A := by
  rw [deg_inner hx hT hF NN_sub hA]
  unfold dg; congr 1; ext v
  rw [mem_sharedIn, Finset.mem_filter, mem_inner]
  exact and_congr_right fun _ => ⟨fun h => h.1, fun h => ⟨h, fun B hB => through_NN h hB⟩⟩

/-- **The classification of section 5**, with the number of centres of each base. -/
theorem classify (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hF : Flat T) (h14 : T.card = 14) (h13 : numShared T = 13)
    (h4 : 4 ≤ (T.filter fun t => (sharedIn T t).card = 0).card) :
    ∃ (g : Fin 4) (B : Fin 10 → Finset V), Function.Injective B ∧ (∀ t, (∃ i, B i = t) ↔ t ∈ T ∧ (sharedIn T t).card ≠ 0) ∧
      ∀ i j, (GB V).Adj (B i) (B j) ↔ Joined g i j := by
  obtain ⟨n1, n2, n3, n10, mo⟩ := shape29 hx hT hF h14 h13 h4
  have d3 : ∀ A ∈ T, dg T A ≤ 3 := fun A hA => card_sharedIn_le hT hA
  have no1 : ∀ A ∈ T, dg T A ≠ 1 := fun A hA h => by
    have : A ∈ lv T 1 := Finset.mem_filter.2 ⟨hA, h⟩
    rw [Finset.card_eq_zero.1 n1] at this; exact absurd this (Finset.notMem_empty _)
  have m2 : ∀ {A k}, A ∈ lv T k ↔ A ∈ T ∧ dg T A = k := Finset.mem_filter
  have e : lv T 3 ∪ lv T 2 = NN T := by
    ext A; rw [Finset.mem_union, m2, m2, mem_NN]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      have := d3 A h1; have := no1 A h1
      by_cases h : dg T A = 3
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, by omega⟩
  have nn : ∀ A ∈ NN T, _ := fun A hA => nb_NN hx hT hF hA
  obtain ⟨g, B, h1, h2, h3⟩ := four_graphs (H := GB V) (S₃ := lv T 3) (S₂ := lv T 2)
    (Finset.disjoint_left.2 fun A a b => by have := (m2.1 a).2; have := (m2.1 b).2; omega)
    (by rw [e]; exact Thin.sub (thinT hx hT hF) NN_sub) n3 n2
    (fun A hA => by rw [e, nn A (e ▸ Finset.mem_union_left _ hA)]; exact (m2.1 hA).2)
    (fun A hA => by rw [e, nn A (e ▸ Finset.mem_union_right _ hA)]; exact (m2.1 hA).2)
    (fun A hA A' hA' h => by
      obtain ⟨ne, v, v1, v2⟩ := gb_adj.1 h
      obtain ⟨aT, a2⟩ := m2.1 hA
      obtain ⟨bT, b2⟩ := m2.1 hA'
      have sv : Shared T v := ⟨A, aT, A', bT, ne, v1, v2⟩
      obtain ⟨s, t, sT, tT, st, et, -, -, -, -, -, -, m⟩ := centre hT hF sv
      rw [mo v sv] at m
      have s1 : s ∈ through T v := by rw [et]; simp
      have : ({A, A'} : Finset (Finset V)) = through T v := Finset.eq_of_subset_of_card_le (by
        intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl <;> exact mem_through.2 ⟨by assumption, by assumption⟩) (by rw [Finset.card_pair ne]; exact hF v)
      rw [← this] at s1
      simp only [Finset.mem_insert, Finset.mem_singleton] at s1
      rcases s1 with rfl | rfl <;> omega)
  refine ⟨g, B, h1, fun t => ?_, h3⟩
  rw [h2, ← Finset.mem_union, e]; exact mem_NN

theorem classification : Classification := by
  intro V _ x T hx hT hF h14 h13 h4
  obtain ⟨g, B, h1, h2, h3⟩ := classify hx hT hF h14 h13 h4
  refine ⟨g, B, h1, h2, fun i j ij => ?_⟩
  rw [← h3, gb_adj]
  exact ⟨fun ⟨v, hv⟩ => ⟨h1.ne ij, v, (Finset.mem_inter.1 hv).1, (Finset.mem_inter.1 hv).2⟩, fun ⟨_, v, h, h'⟩ => ⟨v, Finset.mem_inter.2 ⟨h, h'⟩⟩⟩

end SixCycles
