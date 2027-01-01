import TwelveOff29.Path
import TwelveOff29.Neighbours
import TwelveOff29.Rules
import TwelveThroughThirty.Main

/-!
# At least thirteen bases on 29 covered rays (math-model 087f): the theorems

* `no_star`, `degree_two`: 087d, sections 1 to 3: no base of three ordinary rays, maximum degree two;  `nine_off`: its theorem on any frame;
* `pattern`: the graph of bases is one of the seventeen patterns (087c, section 1; 087d, section 3);  `no_even_paths`: 088, section 4, so line 45 falls without a search;
* `no_ring`: 087c;  `middle_form`, `no_twelve`: 087, 087b, 087e, 087f;  **`at_least_13`**;  `at_least_13_deep`: with the hypotheses of the earlier libraries written out.
Hypotheses that are not proved in Lean: `Searches` (eighteen runs) and `Earlier`, or `Searches` and `Deep`.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate
open TwoHighStars (sharedMates)
open OrdinaryMatching (Covered)

namespace TwelveOff29

open Place

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-! ### 1. The graph of bases -/

theorem graph_card (S : Covered x) : Fintype.card {t // t ∈ bases 𝔾} = 12 := by rw [Fintype.card_coe, S.twelve]

theorem graph_edges (A : Earlier) (S : Covered x) : (graph 𝔾).edgeFinset.card = 7 := by
  rw [OrdinaryInteriors.edges_eq (noSquare S.ks) fun v => (flat_mul A.basic S v).2]
  exact OrdinaryMatching.ordinary_seven (flat_mul A.basic S) S.twelve S.order

theorem graph_rings (A : Earlier) (S : Covered x) : FlatFits.NoShortRing (graph 𝔾) :=
  OrdinaryInteriors.no_short_ring ⟨S.ks.ne_zero, S.ks.not_parallel⟩ fun v => (flat_mul A.basic S v).2

/-- **087d, sections 1 and 2: no base has three ordinary rays.** -/
theorem no_star (A : Earlier) (s3 : NoStar 3) (s4 : NoStarTight 4) (S : Covered x) {t : Finset V} (ht : t ∈ bases 𝔾) (two : ∀ v ∈ t, mul 𝔾 v = 2) : False := by
  have h3 := A.three x ⟨S.ks, by rw [S.order]; norm_num, S.twelve, fun v => (flat_mul A.basic S v).2⟩ S.order.le t ht two
  have h4 := outside_le A S ht two
  obtain ⟨place, p, l, R⟩ := star_rules A S ht two
  obtain h | h : (OrdinaryInteriors.outside 𝔾 t).card = 3 ∨ (OrdinaryInteriors.outside 𝔾 t).card = 4 := by omega
  · rw [h] at R; exact s3 _ _ _ _ R (unc S.ks)
  · rw [h] at R; exact s4 _ _ _ _ R (A.private_end x S) (unc S.ks)

/-- **Maximum degree two.** -/
theorem degree_two (A : Earlier) (Q : Searches) (S : Covered x) (b : {t // t ∈ bases 𝔾}) : (graph 𝔾).degree b ≤ 2 := by
  have flat := fun v => (flat_mul A.basic S v).2
  have h : (graph 𝔾).degree b ≤ (b.1.filter fun v => mul 𝔾 v = 2).card := OrdinaryInteriors.degree_le_shared flat b
  have h3 := Finset.card_filter_le b.1 fun v => mul 𝔾 v = 2
  rw [(mem_bases.1 b.2).2] at h3
  by_contra n
  exact no_star A Q.star3 Q.star4 S b.2 (OrdinaryInteriors.ordinary_of_three flat (a := b) (show (graph 𝔾).degree b = 3 by omega))

/-- **One of the seventeen patterns.** -/
theorem pattern (A : Earlier) (Q : Searches) (S : Covered x) : ∃ q ∈ patterns, Pattern (graph 𝔾) q.1 q.2 :=
  seventeen (graph_card S) (graph_edges A S) (degree_two A Q S) (graph_rings A S)

/-- **087d, the theorem**: at least nine bases avoid any three directions at right angles. -/
theorem nine_off_of (A : Earlier) (Q : Searches) (S : Covered x) {e : Fin 3 → E} (he : Orthonormal ℝ e) :
    9 ≤ ((bases 𝔾).filter fun t => ∀ v ∈ t, ∀ i, ¬SixResidual.OnLine x (e i) v).card := by
  have g := TwoHighStars.geo S.ks he
  have lab : ∀ i v, placeOf x e v = axis i ↔ SixResidual.OnLine x (e i) v := fun i v => RootedFrames.label_axis S.ks.ne_zero he
  let W := Finset.univ.filter fun v => ∃ i, placeOf x e v = axis i
  have mW : ∀ v, v ∈ W ↔ ∃ i, placeOf x e v = axis i := fun v => by simp [W]
  have adj : ∀ v ∈ W, ∀ w ∈ W, v ≠ w → (𝔾).Adj v w := fun v hv w hw n => by
    obtain ⟨i, hi⟩ := (mW v).1 hv; obtain ⟨j, hj⟩ := (mW w).1 hw
    exact (g.axis_axis hi hj).2 (by rintro rfl; exact n (g.axis_one i v w hi hj))
  have W3 : W.card ≤ 3 := by
    rw [← Fintype.card_fin 3, ← Finset.card_univ]
    choose! f hf using fun v (hv : v ∈ W) => (mW v).1 hv
    exact Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) fun v hv w hw k => g.axis_one _ v w (hf v hv) (by rw [k]; exact hf w hw)
  have key : ((bases 𝔾).filter fun t => ¬∀ v ∈ t, ∀ i, ¬SixResidual.OnLine x (e i) v).card ≤ 3 := by
    have mem : ∀ t, t ∈ (bases 𝔾).filter (fun t => ¬∀ v ∈ t, ∀ i, ¬SixResidual.OnLine x (e i) v) → t ∈ bases 𝔾 ∧ ∃ v ∈ W, v ∈ t := fun t ht => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 ht
      push Not at b
      obtain ⟨v, hv, i, hi⟩ := b
      exact ⟨a, v, (mW v).2 ⟨i, (lab i v).2 hi⟩, hv⟩
    by_cases h3 : W.card = 3
    · -- the three directions are a base, and it has at most two neighbours
      have hW : W ∈ bases 𝔾 := mem_bases.2 ⟨adj, h3⟩
      have d := degree_two A Q S ⟨W, hW⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at d
      refine (Finset.card_le_card (t := insert W (((graph 𝔾).neighborFinset ⟨W, hW⟩).image Subtype.val)) fun t ht => ?_).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans d)))
      obtain ⟨tb, v, vW, vt⟩ := mem t ht
      by_cases k : t = W
      · exact Finset.mem_insert.2 (Or.inl k)
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨⟨t, tb⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 ⟨fun q => k (congrArg Subtype.val q).symm, v, vW, vt⟩, rfl⟩))
    · -- at most two rays on the axes, and not both are ordinary
      have one : ∀ v ∈ W, ∀ w ∈ W, mul 𝔾 v = 2 → mul 𝔾 w = 2 → v = w := fun v hv w hw v2 w2 => by
        by_contra n
        have a := adj v hv w hw n
        by_cases t : Together 𝔾 v w
        · obtain ⟨t, ht, vt, wt⟩ := t
          obtain ⟨u, ut, uv, uw⟩ := third ht v w
          have a1 := (mem_bases.1 ht).1 v vt u ut uv.symm
          have a2 := (mem_bases.1 ht).1 w wt u ut uw.symm
          obtain ⟨i, hi⟩ := (mW v).1 hv; obtain ⟨j, hj⟩ := (mW w).1 hw
          have uW : u ∈ W := by
            rcases (g.axis_adj i v hi u).1 a1 with ⟨k, -, hk⟩ | ⟨s, hs⟩
            · exact (mW u).2 ⟨k, hk⟩
            · rcases (g.axis_adj j w hj u).1 a2 with ⟨k, -, hk⟩ | ⟨s', hs'⟩
              · exact (mW u).2 ⟨k, hk⟩
              · rw [hs] at hs'; cases hs'
                exact absurd (g.axis_one i v w hi hj) n
          have : ({v, w, u} : Finset V).card ≤ W.card := Finset.card_le_card (by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
          rw [Finset.card_eq_three.2 ⟨v, w, u, n, uv.symm, uw.symm, rfl⟩] at this
          omega
        · exact A.private_end x S v w ⟨a, t⟩ v2 w2
      clear_value W
      have s1 : ∑ v ∈ W, mul 𝔾 v = W.card + (W.filter fun v => mul 𝔾 v = 2).card := by
        rw [Finset.card_filter, Finset.card_eq_sum_ones W, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        have := flat_mul A.basic S v
        split_ifs <;> omega
      have s2 : (W.filter fun v => mul 𝔾 v = 2).card ≤ 1 := Finset.card_le_one.2 fun v hv w hw =>
        one v (Finset.mem_filter.1 hv).1 w (Finset.mem_filter.1 hw).1 (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hw).2
      refine (Finset.card_le_card (t := W.biUnion fun v => (bases 𝔾).filter fun t => v ∈ t) fun t ht => ?_).trans (Finset.card_biUnion_le.trans ?_)
      · obtain ⟨tb, v, vW, vt⟩ := mem t ht
        exact Finset.mem_biUnion.2 ⟨v, vW, Finset.mem_filter.2 ⟨tb, vt⟩⟩
      · change ∑ v ∈ W, mul 𝔾 v ≤ 3
        omega
  have := Finset.card_filter_add_card_filter_not (s := bases 𝔾) fun t => ∀ v ∈ t, ∀ i, ¬SixResidual.OnLine x (e i) v
  rw [S.twelve] at this
  omega

/-! ### 2. Line 45 -/

/-- **088, section 4**: not all components are paths with an even number of bases, or every second edge would give six ordinary rays, no two at a right angle, that meet all bases. -/
theorem no_even_paths (A : Earlier) (S : Covered x) (h2 : ∀ b, (graph 𝔾).degree b ≤ 2) (hp : ∀ C, ¬Closed (graph 𝔾) C) (he : ∀ C, Even (size (graph 𝔾) C)) : False := by
  have flat := fun v => (flat_mul A.basic S v).2
  have ex := fun C => exists_numbers h2 (hp C)
  choose f hf rf using ex
  let M := Finset.univ.filter fun v => ∃ C, ∃ i j : Fin (size (graph 𝔾) C), Even i.1 ∧ i.1 + 1 = j.1 ∧ v ∈ (f C i).1 ∧ v ∈ (f C j).1
  have mM : ∀ v, v ∈ M ↔ ∃ C, ∃ i j : Fin (size (graph 𝔾) C), Even i.1 ∧ i.1 + 1 = j.1 ∧ v ∈ (f C i).1 ∧ v ∈ (f C j).1 := fun v => by simp [M]
  have ne : ∀ C (i j : Fin (size (graph 𝔾) C)), i.1 + 1 = j.1 → f C i ≠ f C j := fun C i j h k => by have := congrArg Fin.val ((hf C).inj k); omega
  have m2 : ∀ v ∈ M, mul 𝔾 v = 2 := fun v hv => by
    obtain ⟨C, i, j, -, h, h1, h3⟩ := (mM v).1 hv
    exact le_antisymm (flat v) (OrdinaryInteriors.two_le (ne C i j h) h1 h3)
  have only : ∀ {v C} {i j : Fin (size (graph 𝔾) C)}, i.1 + 1 = j.1 → v ∈ (f C i).1 → v ∈ (f C j).1 → ∀ t ∈ bases 𝔾, v ∈ t → t = (f C i).1 ∨ t = (f C j).1 := fun {v C i j} h h1 h3 t ht vt => by
    by_contra n
    push Not at n
    exact n.2 (OrdinaryMatching.third_base (flat v) (f C i).2 ht (f C j).2 h1 vt h3 (Ne.symm n.1) fun k => ne C i j h (Subtype.ext k))
  have ap : ∀ v ∈ M, ∀ w ∈ M, v ≠ w → ¬Together 𝔾 v w := fun v hv w hw n ⟨t, ht, vt, wt⟩ => by
    obtain ⟨C, i, j, ei, h, h1, h3⟩ := (mM v).1 hv
    obtain ⟨C', i', j', ei', h', h1', h3'⟩ := (mM w).1 hw
    obtain ⟨m, hm, k⟩ : ∃ m : Fin (size (graph 𝔾) C), (m = i ∨ m = j) ∧ t = (f C m).1 := by
      rcases only h h1 h3 t ht vt with k | k
      exacts [⟨i, Or.inl rfl, k⟩, ⟨j, Or.inr rfl, k⟩]
    obtain ⟨m', hm', k'⟩ : ∃ m : Fin (size (graph 𝔾) C'), (m = i' ∨ m = j') ∧ t = (f C' m).1 := by
      rcases only h' h1' h3' t ht wt with k | k
      exacts [⟨i', Or.inl rfl, k⟩, ⟨j', Or.inr rfl, k⟩]
    have e : f C m = f C' m' := Subtype.ext (k.symm.trans k')
    obtain rfl : C = C' := ((rf C _).2 ⟨m, rfl⟩).symm.trans ((rf C' _).2 ⟨m', e.symm⟩)
    have mm := (hf C).inj e
    have ii : i = i' := Fin.ext (by
      rw [Nat.even_iff] at ei ei'
      rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl
      · exact congrArg Fin.val mm
      · have := congrArg Fin.val mm; omega
      · have := congrArg Fin.val mm; omega
      · have := congrArg Fin.val mm; omega)
    subst ii
    have jj : j = j' := Fin.ext (by omega)
    subst jj
    exact ne C i j h (Subtype.ext (base_eq (noSquare S.ks) (f C i).2 (f C j).2 n h1 h1' h3 h3'))
  have cov : (bases 𝔾).filter (fun t => Disjoint t M) = ∅ := Finset.filter_eq_empty_iff.2 fun t ht d => by
    let C := (graph 𝔾).connectedComponentMk ⟨t, ht⟩
    obtain ⟨m, hm⟩ := (rf C ⟨t, ht⟩).1 rfl
    have sh : ∀ i j : Fin (size (graph 𝔾) C), Even i.1 → i.1 + 1 = j.1 → m = i ∨ m = j → False := fun i j ei h k => by
      obtain ⟨-, v, h1, h3⟩ := ((hf C).adj i j).2 (Or.inl h)
      refine Finset.disjoint_left.1 d ?_ ((mM v).2 ⟨C, i, j, ei, h, h1, h3⟩)
      have e : t = (f C m).1 := (congrArg Subtype.val hm).symm
      rw [e]; rcases k with rfl | rfl <;> assumption
    have eC := he C
    have lt := m.2
    rcases Nat.even_or_odd m.1 with h | h
    · have : m.1 + 1 < size (graph 𝔾) C := by rw [Nat.even_iff] at h eC; omega
      exact sh m ⟨m.1 + 1, this⟩ h rfl (Or.inl rfl)
    · have h' := h
      rw [Nat.odd_iff] at h'
      exact sh ⟨m.1 - 1, by omega⟩ m (by rw [Nat.even_iff]; change (m.1 - 1) % 2 = 0; omega) (by change m.1 - 1 + 1 = m.1; omega) (Or.inr rfl)
  have c := hit_twice m2 ap
  rw [cov, S.twelve, Finset.card_empty] at c
  have := no_perfect S.ks S.twelve (A.private_end x S) m2 ap
  omega

/-! ### 3. The frame -/

/-- **A base with two neighbours as a frame**: one ray shared with each of them, the third ray private. -/
theorem frame_at (A : Earlier) (S : Covered x) {F U W : {t // t ∈ bases 𝔾}} (hU : (graph 𝔾).Adj F U) (hW : (graph 𝔾).Adj F W) (n : U ≠ W) (d : (graph 𝔾).degree F ≤ 2) :
    ∃ a b c, F.1 = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ U.1 ∧ b ∈ W.1 ∧ mul 𝔾 a = 2 ∧ mul 𝔾 b = 2 ∧ mul 𝔾 c = 1 := by
  have flat := flat_mul A.basic S
  have sq := noSquare S.ks
  obtain ⟨FU, a, aF, aU⟩ := hU
  obtain ⟨FW, b, bF, bW⟩ := hW
  have ab : a ≠ b := by
    rintro rfl
    exact n (Subtype.ext (OrdinaryMatching.third_base (flat a).2 F.2 U.2 W.2 aF aU bW (fun k => FU (Subtype.ext k)) fun k => FW (Subtype.ext k)))
  obtain ⟨c, cF, ca, cb⟩ := third F.2 a b
  refine ⟨a, b, c, ?_, ab, ca.symm, cb.symm, aU, bW, le_antisymm (flat a).2 (OrdinaryInteriors.two_le FU aF aU), le_antisymm (flat b).2 (OrdinaryInteriors.two_le FW bF bW), ?_⟩
  · symm
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
    · rw [(mem_bases.1 F.2).2, Finset.card_eq_three.2 ⟨a, b, c, ab, ca.symm, cb.symm, rfl⟩]
  · by_contra c1
    obtain ⟨t, ht, ct, tF⟩ := OrdinaryMatching.other_base (show mul 𝔾 c = 2 by have := flat c; omega) F.1
    let T : {t // t ∈ bases 𝔾} := ⟨t, ht⟩
    have TU : T ≠ U := fun k => tF (base_eq sq ht F.2 ca ct (by rw [show t = U.1 from congrArg Subtype.val k]; exact aU) cF aF)
    have TW : T ≠ W := fun k => tF (base_eq sq ht F.2 cb ct (by rw [show t = W.1 from congrArg Subtype.val k]; exact bW) cF bF)
    have : ({T, U, W} : Finset {t // t ∈ bases 𝔾}).card ≤ (graph 𝔾).degree F := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun z hz => (SimpleGraph.mem_neighborFinset _ _ _).2 ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [⟨fun k => tF (congrArg Subtype.val k).symm, c, cF, ct⟩, ⟨FU, a, aF, aU⟩, ⟨FW, b, bF, bW⟩]
    rw [Finset.card_eq_three.2 ⟨T, U, W, TU, TW, n, rfl⟩] at this
    omega

/-- **087c, section 1**: with a ring there is a form rooted on it. -/
theorem ring_form (A : Earlier) (S : Covered x) {R P : Multiset ℕ} (h : Pattern (graph 𝔾) R P) (hR : R ≠ 0) :
    ∃ (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), Rules 𝔾 place p l ∧ OnRing 𝔾 p := by
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hR
  rw [← h.rings] at hr
  obtain ⟨C, hC, -⟩ := Multiset.mem_map.1 hr
  have cl := (Finset.mem_filter.1 hC).2
  obtain ⟨F, hF⟩ := Finset.card_pos.1 (size_pos C)
  rw [mem_comp] at hF
  obtain ⟨U, W, n, hU, hW, -⟩ := two_neighbours (cl F hF)
  obtain ⟨a, b, c, e, ab, ac, bc, -, -, ha, hb, hc⟩ := frame_at A S hU hW n (h.two F)
  obtain ⟨place, l, r, -⟩ := rules_of A S (e ▸ F.2) ab ac bc ha hb hc
  exact ⟨place, _, l, r, F, by rw [image_three, e], by rw [hF]; exact cl⟩

/-- **087e, section 1**: without a ring there is a form rooted at a middle base of a longest path, chosen with the largest sum of `k`; with the two additional tests. -/
theorem middle_form (A : Earlier) (S : Covered x) {P : Multiset ℕ} (h : Pattern (graph 𝔾) 0 P) (h5 : Multiset.card P = 5) :
    ∃ (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), Rules 𝔾 place p l ∧ OnPath 𝔾 p ∧ Fifteen place ∧ Matching 𝔾 p := by
  have c12 := graph_card S
  have N := A.private_end x S
  have ne : Nonempty {t // t ∈ bases 𝔾} := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨F₀, hF₀⟩ := exists_middle h ne
  obtain ⟨F, hF, best⟩ := Finset.exists_max_image (Finset.univ.filter fun F => Middle (graph 𝔾) F) (fun F => ∑ v ∈ F.1, load 𝔾 v) ⟨F₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hF₀⟩⟩
  obtain ⟨n, f, h1, L, rfl⟩ := (Finset.mem_filter.1 hF).2
  have n3 := three_le h c12 h5 L.most
  have h0 : n / 2 - 1 < n := by omega
  have h2 : n / 2 + 1 < n := by omega
  have aU : (graph 𝔾).Adj (f ⟨n / 2, h1⟩) (f ⟨n / 2 - 1, h0⟩) := (L.adj _ _).2 (Or.inr (by change n / 2 - 1 + 1 = n / 2; omega))
  have aW : (graph 𝔾).Adj (f ⟨n / 2, h1⟩) (f ⟨n / 2 + 1, h2⟩) := (L.adj _ _).2 (Or.inl rfl)
  obtain ⟨a, b, c, e, ab, ac, bc, aU', bW', ha, hb, hc⟩ := frame_at A S aU aW (fun k => by have : n / 2 - 1 = n / 2 + 1 := congrArg Fin.val (L.inj k); omega) (h.two _)
  obtain ⟨place, l, r, ff⟩ := rules_of A S (e ▸ (f ⟨n / 2, h1⟩).2) ab ac bc ha hb hc
  have inj := p_inj r.placed
  have rows := fun (T : Finset V) a b c => matching_rows S.ks S.twelve N (S := T) a b c
  refine ⟨place, _, l, r, ⟨n, f, h0, h1, h2, n3, L, by rw [image_three, e], aU', bW'⟩, ff, ⟨⟨fun T a b c => (rows T a b c).1, fun T a b c => (rows T a b c).2⟩, fun F' hF' => ?_⟩⟩
  have k := best F' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF'⟩)
  refine k.trans (le_of_eq ?_)
  rw [e, ← image_three, Finset.sum_image fun i _ j _ q => inj q]

/-! ### 4. The theorems -/

/-- **087c: no ring.** -/
theorem no_ring (A : Earlier) (Q : Searches) (S : Covered x) {P R : Multiset ℕ} (hq : (R, P) ∈ patterns) (h : Pattern (graph 𝔾) R P) : R = 0 := by
  by_contra hR
  obtain ⟨place, p, l, r, o⟩ := ring_form A S h hR
  have u := unc S.ks
  simp only [patterns, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hq
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Q.line5 _ _ _ _ r o h u
  · exact Q.line6 _ _ _ _ r o h u
  · exact Q.line8 _ _ _ _ r o h u
  · exact Q.line17 _ _ _ _ r o h u
  all_goals exact hR h.1

/-- **THEOREM, first form (087f)**: no uncolourable family of 29 rays is covered by exactly twelve bases. -/
theorem no_twelve (A : Earlier) (Q : Searches) : NoTwelve := by
  intro V _ x S
  obtain ⟨⟨R, P⟩, hq, h⟩ := pattern A Q S
  obtain rfl : R = 0 := no_ring A Q S hq h
  have h5 : Multiset.card P = 5 := by have e := h.paths; simp only at e; rw [← e]; exact components (graph_card S) (graph_edges A S) h.two
  obtain ⟨place, p, l, r, o, ff, m⟩ := middle_form A S h h5
  have N := A.private_end x S
  have u := unc S.ks
  have s0 : ∀ n : ℕ, (0 : Multiset ℕ) ≠ {n} := fun n k => by simpa using congrArg Multiset.card k
  simp only [patterns, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, s0, false_and, true_and, false_or] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Q.line24 _ _ _ _ r o h u
  · exact Q.line25 _ _ _ _ r o h N m u
  · exact Q.line26 _ _ _ _ r o h N m u
  · exact Q.line32 _ _ _ _ r o h N m u
  · exact Q.line30 _ _ _ _ r o h u
  · exact Q.line31 _ _ _ _ r o h N m u
  · exact Q.line33 _ _ _ _ r o h u
  · exact Q.line40 _ _ _ _ r o h N ff u
  · exact Q.line41 _ _ _ _ r o h u
  · exact Q.line44 _ _ _ _ r o h N ff u
  · -- line 45: all paths have an even number of bases
    refine no_even_paths A S h.two (no_closed h) fun C => ?_
    have := size_mem h C
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
    rcases this with k | k | k | k | k <;> rw [k] <;> decide
  · exact Q.line49 _ _ _ _ r o h N ff u
  · exact Q.line53 _ _ _ _ r o h N ff u

/-- **THEOREM (087f): an uncolourable family of 29 rays, each in a base, has at least thirteen bases.** -/
theorem at_least_13 (A : Earlier) (Q : Searches) : AtLeast13 := by
  intro V _ x hx hn cov
  have h : 12 ≤ (bases (orthGraph x)).card := A.basic.twelve x hx (by rw [hn]; norm_num)
  by_contra k
  exact no_twelve A Q x ⟨hx, hn, by omega, cov⟩

/-- **The theorem of 087d.** -/
theorem nine_off (A : Earlier) (Q : Searches) : NineOff := fun _ S _ he => nine_off_of A Q S he

/-- The earlier results from what the libraries assume. -/
theorem Deep.earlier (D : Deep) : Earlier := by
  have t : TwelveThroughThirty.TwelveBases := TwelveThroughThirty.twelve_bases D.twelve D.path D.edge D.threes
  have b : OrdinaryMatching.Earlier := ⟨t, FlatTwelve.flat D.flat D.sides3 D.sides2, D.flat.interiors, D.flat.six, D.forcing⟩
  exact ⟨b, OrdinaryMatching.ordinaryMatching b D.pair D.link, D.private_end, OrdinaryInteriors.three D.ordinary ⟨t, D.flat.interiors, D.flat.six⟩⟩

/-- **The same theorem with the hypotheses of the earlier libraries written out.** -/
theorem at_least_13_deep (D : Deep) (Q : Searches) : AtLeast13 := at_least_13 D.earlier Q

end TwelveOff29
