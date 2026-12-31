import IntegralTurns.Colour
import IntegralTurns.Dyadic
import IntegralTurns.Rings
import DyadicAngles.Main

/-!
# Main theorems (math-model 080)

`x : V → E` are real rays: `IsRays x` (nonzero, on different lines), or `IsKS x` (also without a colouring).  `O` is any valuation ring of `ℝ`; a
valuation ring of a smaller field with the coordinates is the restriction of one of `ℝ` (`extend_place`).

* `ring_two_turns`, `cycle_two_turns`: every ring has two integral turns that do not follow each other; `ring_five`: it has at least five turns.
* `kept_forest`, `formula_one`, `inequality_two`: section 2.
* `ks_two_pivots`, `ks_three_trees`, `ks_count`: section 3.
* `turn_irrational`, `ks_count_irrational`, `rational_turns_forest`: section 4.
* `twelve_29`, `twelve_30`, `twelve_equality`: twelve bases, from the named results `TwentySix`, `TwentySeven`, `TwelveBases` of other texts.
-/

open scoped InnerProductSpace
open SimpleGraph TriangleRules BowTies FrameRings DyadicAngles

namespace IntegralTurns

variable {V : Type} {x : V → E} {O : ValuationSubring ℝ}

/-- **A valuation ring of any subfield of `ℝ`** is the restriction of a valuation ring of `ℝ`. -/
theorem extend_place (K : Subfield ℝ) (P : ValuationSubring K) : ∃ O : ValuationSubring ℝ, ∀ t : K, (t : ℝ) ∈ O ↔ t ∈ P := by
  obtain ⟨O, h, -⟩ := exists_extension K.subtype P
  exact ⟨O, h⟩

/-! ### Section 1 -/

/-- A ring of frames has at least five turns. -/
theorem ring_five (hx : IsRays x) {m : ℕ} {F : ZMod m → Frame (orthGraph x)} {v : ZMod m → V} (h : IsRing (fun v F => v ∈ F) m F v) : 5 ≤ m :=
  five_le hx h

/-- **Every ring of frames has two integral turns that do not follow each other**, at every valuation ring `O`. -/
theorem ring_two_turns (hx : IsRays x) (O : ValuationSubring ℝ) {m : ℕ} {F : ZMod m → Frame (orthGraph x)} {v : ZMod m → V}
    (h : IsRing (fun v F => v ∈ F) m F v) : ∃ j k, Separated j k ∧ Integral x O (v j) (F j) (F (j + 1)) ∧ Integral x O (v k) (F k) (F (k + 1)) := by
  obtain ⟨L⟩ := exists_axes hx
  have h5 := five_le hx h
  obtain ⟨j, k, a, b, c⟩ := (realSystem hx L).two_turns O (F := F) (v := v) ⟨h.two_le, h.frames, h.rays, h.left, h.right⟩ (by omega)
  exact ⟨j, k, a, (integral_iff_turn hx L _ _ _).2 b, (integral_iff_turn hx L _ _ _).2 c⟩

/-- The same for a simple cycle of the graph of rays and frames: it passes two different rays at which the turn is integral. -/
theorem cycle_two_turns (hx : IsRays x) (O : ValuationSubring ℝ) {a : V} (c : (rayFrameGraph (orthGraph x)).Walk (.inl a) (.inl a)) (hc : c.IsCycle) :
    ∃ m, c.length = 2 * m ∧ 5 ≤ m ∧ ∃ (F : ZMod m → Frame (orthGraph x)) (v : ZMod m → V), IsRing (fun v F => v ∈ F) m F v ∧
      (∀ k, .inl (v k) ∈ c.support) ∧ (∀ k, .inr (F k) ∈ c.support) ∧
      ∃ j k, Separated j k ∧ Integral x O (v j) (F j) (F (j + 1)) ∧ Integral x O (v k) (F k) (F (k + 1)) := by
  obtain ⟨m, e, F, v, h, h1, h2⟩ := ring_of_cycle c hc
  exact ⟨m, e, five_le hx h, F, v, h, h1, h2, ring_two_turns hx O h⟩

/-! ### Section 2 -/

/-- One incidence per class can be kept. -/
theorem exists_kept (hx : IsRays x) (O : ValuationSubring ℝ) : ∃ K, Selection (fun v (F : Frame (orthGraph x)) => v ∈ F) (Integral x O) K := by
  obtain ⟨L⟩ := exists_axes hx
  rw [integral_eq hx L]; exact (realSystem hx L).exists_selection O

/-- **The kept incidences form a forest.** -/
theorem kept_forest (hx : IsRays x) {K : V → Frame (orthGraph x) → Prop} (hK : Selection (fun v F => v ∈ F) (Integral x O) K) :
    (keptGraph K).IsAcyclic := by
  obtain ⟨L⟩ := exists_axes hx
  rw [integral_eq hx L] at hK
  exact (Selection.thin (S := (realSystem hx L).Rel O) ((realSystem hx L).agrees O) hK).acyclic ((realSystem hx L).rigid O)

variable [Fintype V]

/-- **Formula (1)**: `D = 2 T + E - n + t`. -/
theorem formula_one (hx : IsRays x) {K : V → Frame (orthGraph x) → Prop} (hK : Selection (fun v F => v ∈ F) (Integral x O) K) :
    total x O + Fintype.card V = 2 * numBases x + numExtra x + trees K := by
  obtain ⟨L⟩ := exists_axes hx
  have hK' := hK
  rw [integral_eq hx L] at hK'
  have h := ((realSystem hx L).forest O hK').2.1
  rw [← integral_eq hx L] at h
  obtain ⟨h1, h2⟩ := frames_count (x := x)
  change ∑ v, (framesAt (fun v (F : Frame (orthGraph x)) => v ∈ F) v).card + trees K = _ + _ + total x O at h
  omega

/-- **Inequality (2)**: `1 + ∑ δ_v ≤ t`, the sum over the rays `v` of any one frame `B`. -/
theorem inequality_two (hx : IsRays x) {K : V → Frame (orthGraph x) → Prop} (hK : Selection (fun v F => v ∈ F) (Integral x O) K)
    (B : Frame (orthGraph x)) : 1 + ∑ v ∈ B.1, del x O v ≤ trees K := by
  classical
  obtain ⟨L⟩ := exists_axes hx
  have hI := (realSystem hx L).agrees O
  rw [← integral_eq hx L] at hI
  have h := frame_bound ((realSystem hx L).rigid O) hI hK B
  convert h using 3
  · ext v; simp [realSystem, mem_frame]
  · rfl

/-- `D` different integral turns, without a cycle of comparisons at any one pivot. -/
theorem independent_turns (hx : IsRays x) (O : ValuationSubring ℝ) : ∃ Q ⊆ integralTurns x O, Q.card = total x O ∧ NoCycles Q := by
  classical
  obtain ⟨L⟩ := exists_axes hx
  obtain ⟨K, hK⟩ := exists_kept hx O
  have hI := (realSystem hx L).agrees O
  rw [← integral_eq hx L] at hI
  obtain ⟨Q, h1, h2, h3⟩ := exists_independent (realSystem hx L).rel_equiv hI hK
  exact ⟨Q, fun q hq => Finset.mem_filter.2 ⟨Finset.mem_univ _, h3 q hq⟩, h1, h2⟩

/-! ### Section 3 -/

omit [Fintype V] in
/-- **A family without a colouring has a base with two different pivots of integral turns** (also for infinitely many rays). -/
theorem ks_two_pivots (hx : IsKS x) (O : ValuationSubring ℝ) :
    ∃ t : Finset V, (orthGraph x).IsNClique 3 t ∧ ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ Positive x O a ∧ Positive x O b := by
  have hr : IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  by_contra hn
  refine (isKS_iff_not_colourable hr).1 hx (colourable (O := O) hr fun t ht a ha b hb pa pb => ?_)
  by_contra hab
  exact hn ⟨t, ht, a, ha, b, hb, hab, pa, pb⟩

/-- **`t ≥ 3`.** -/
theorem ks_three_trees (hx : IsKS x) {K : V → Frame (orthGraph x) → Prop} (hK : Selection (fun v F => v ∈ F) (Integral x O) K) : 3 ≤ trees K := by
  classical
  have hr : IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  obtain ⟨t, ht, a, ha, b, hb, hab, pa, pb⟩ := ks_two_pivots hx O
  have h := inequality_two hr hK ⟨t, Or.inl ht⟩
  have h1 := (positive_iff a hr).1 pa
  have h2 := (positive_iff b hr).1 pb
  have h3 : del x O a + del x O b ≤ ∑ v ∈ t, del x O v := by
    rw [← Finset.sum_pair hab]
    exact Finset.sum_le_sum_of_subset fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
  change 1 + ∑ v ∈ t, del x O v ≤ _ at h
  omega

/-- **A family without a colouring has at least `2 T + E - n + 3` integral turns, without a cycle of comparisons at any one pivot.** -/
theorem ks_count (hx : IsKS x) (O : ValuationSubring ℝ) : ∃ Q ⊆ integralTurns x O, NoCycles Q ∧ 2 * numBases x + numExtra x + 3 ≤ Q.card + Fintype.card V := by
  have hr : IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  obtain ⟨K, hK⟩ := exists_kept hr O
  obtain ⟨Q, h1, h2, h3⟩ := independent_turns hr O
  have := formula_one hr hK
  have := ks_three_trees hx hK
  exact ⟨Q, h1, h3, by omega⟩

/-! ### Section 4 -/

omit [Fintype V] in
/-- **At any place over 2 an integral turn is never a rational multiple of `π`.** -/
theorem turn_irrational (hx : IsRays x) (hO : OverTwo O) {v a b : V} {F G : Frame (orthGraph x)} (hne : F ≠ G) (h : Integral x O v F G) (ha : a ∈ F)
    (hav : a ≠ v) (hb : b ∈ G) (hbv : b ≠ v) : ¬RationalAngle (InnerProductGeometry.angle (x a) (x b)) :=
  irrational hx hO hne h ha hav hb hbv

/-- **At least `2 T + E - n + 3` turns are no rational multiples of `π`**, without a cycle of comparisons at any one pivot.  No place is mentioned:
one over 2 exists. -/
theorem ks_count_irrational (hx : IsKS x) : ∃ Q : Finset (V × Sym2 (Frame (orthGraph x))), NoCycles Q ∧
    2 * numBases x + numExtra x + 3 ≤ Q.card + Fintype.card V ∧
    ∀ q ∈ Q, ∃ F G, F ≠ G ∧ q.2 = s(F, G) ∧ q.1 ∈ F ∧ q.1 ∈ G ∧ ∀ a ∈ F, a ≠ q.1 → ∀ b ∈ G, b ≠ q.1 →
      ¬RationalAngle (InnerProductGeometry.angle (x a) (x b)) := by
  classical
  obtain ⟨O, hO⟩ := exists_overTwo
  obtain ⟨Q, h1, h2, h3⟩ := ks_count hx O
  refine ⟨Q, h2, h3, fun q hq => ?_⟩
  obtain ⟨F, G, hne, e, h⟩ := (Finset.mem_filter.1 (h1 hq)).2
  exact ⟨F, G, hne, e, h.1, h.2.1, fun a ha hav b hb hbv => irrational ⟨hx.ne_zero, hx.not_parallel⟩ hO hne h ha hav hb hbv⟩

omit [Fintype V] in
/-- **If all turns are rational multiples of `π`, the graph of rays and frames is a forest, and there is a proper three-colouring** (also for
infinitely many rays). -/
theorem rational_turns_forest (hx : IsRays x) (h : AllTurnsRational x) : (rayFrameGraph (orthGraph x)).IsAcyclic ∧ (orthGraph x).Colorable 3 := by
  obtain ⟨O, hO⟩ := exists_overTwo
  refine three_colours (O := O) hx ?_
  rintro v ⟨F, G, hne, hi⟩
  obtain ⟨a, ha, hav⟩ := F.exists_ne v
  obtain ⟨b, hb, hbv⟩ := G.exists_ne v
  exact irrational hx hO hne hi ha hav hb hbv (h F G v a b hne hi.1 hi.2.1 ha hav hb hbv)

/-! ### Twelve bases -/

/-- **Twelve bases on 29 rays, each in a base: at least 24 integral turns**, if `TwentySix` (066f) holds. -/
theorem twelve_29 (H : TwentySix) (hx : IsKS x) (hn : Fintype.card V = 29) (hc : Covered x) (hT : numBases x = 12) (O : ValuationSubring ℝ) :
    24 ≤ total x O ∧ ∃ Q ⊆ integralTurns x O, NoCycles Q ∧ 24 ≤ Q.card := by
  have hE := H V x hx hn hc hT
  have hr : IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  obtain ⟨K, hK⟩ := exists_kept hr O
  have h1 := formula_one hr hK
  have h2 := ks_three_trees hx hK
  obtain ⟨Q, h3, h4, h5⟩ := independent_turns hr O
  exact ⟨by omega, Q, h3, h5, by omega⟩

theorem numBases_eq [DecidableEq V] [DecidableRel (orthGraph x).Adj] : numBases x = ((orthGraph x).cliqueFinset 3).card := by
  unfold numBases; congr!

/-- With exactly twelve bases on at most 30 rays, each in a base, no ray can be left out, if `TwelveBases` (056x) holds. -/
theorem needed_of_twelve (H : TwelveBases) (hx : IsKS x) (hn : Fintype.card V ≤ 30) (hc : Covered x) (hT : numBases x = 12) (q : V) :
    Needed (orthGraph x) q := by
  classical
  let y : {v // v ≠ q} → E := fun v => x v.1
  have hy : ¬IsKS y := by
    intro hy
    have h1 := H _ y hy ((Fintype.card_subtype_le _).trans hn)
    obtain ⟨t, ht, hq⟩ := hc q
    have h2 : numBases y + 1 ≤ numBases x := by
      rw [numBases_eq, numBases_eq, ← Finset.card_erase_add_one ((mem_cliqueFinset_iff).2 ht)]
      refine Nat.add_le_add_right (Finset.card_le_card_of_injOn (fun s => s.map (Function.Embedding.subtype _)) (fun s hs => ?_)
        fun s _ s' _ e => Finset.map_injective _ e) 1
      have hs := (mem_cliqueFinset_iff).1 (Finset.mem_coe.1 hs)
      refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => ?_, (mem_cliqueFinset_iff).2 ⟨?_, by rw [Finset.card_map, hs.card_eq]⟩⟩)
      · rw [← e] at hq
        obtain ⟨u, -, hu⟩ := Finset.mem_map.1 hq
        exact u.2 hu
      · intro a ha b hb hab
        obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
        obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
        exact ⟨hab, (hs.isClique ha' hb' fun e => hab (e ▸ rfl)).2⟩
    omega
  have hr : IsRays y := ⟨fun v => hx.ne_zero v.1, fun v w h => hx.not_parallel v.1 w.1 fun e => h (Subtype.ext e)⟩
  have hcol := not_not.1 fun h => hy ((isKS_iff_not_colourable hr).2 h)
  obtain ⟨c, h1, h2⟩ := hcol
  refine ⟨Subtype.val '' c, ?_, ?_, fun t ht hqt => ?_⟩
  · rintro ⟨u, -, hu⟩; exact u.2 hu
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hvw
    exact h1 v hv w hw ⟨fun e => hvw.1 (e ▸ rfl), hvw.2⟩
  · have ht := (mem_cliqueFinset_iff).1 ht
    obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := is3Clique_iff.1 ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqt
    obtain ⟨v, hv, hvc⟩ := h2 {⟨a, Ne.symm hqt.1⟩, ⟨b, Ne.symm hqt.2.1⟩, ⟨d, Ne.symm hqt.2.2⟩} (is3Clique_iff.2 ⟨_, _, _,
      ⟨fun e => ab.1 (congrArg Subtype.val e), ab.2⟩, ⟨fun e => ad.1 (congrArg Subtype.val e), ad.2⟩, ⟨fun e => bd.1 (congrArg Subtype.val e), bd.2⟩, rfl⟩)
    refine ⟨v.1, ?_, v, hvc, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl <;> simp

/-- **Twelve bases on 30 rays, each in a base: at least 24 integral turns**, if `TwelveBases` (056x) and `TwentySeven` (056ay, 056w) hold. -/
theorem twelve_30 (H : TwelveBases) (H' : TwentySeven) (hx : IsKS x) (hn : Fintype.card V = 30) (hc : Covered x) (hT : numBases x = 12)
    (O : ValuationSubring ℝ) : 24 ≤ total x O ∧ ∃ Q ⊆ integralTurns x O, NoCycles Q ∧ 24 ≤ Q.card := by
  have hE := H' V x hx (needed_of_twelve H hx hn.le hc hT) hn hT
  have hr : IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  obtain ⟨K, hK⟩ := exists_kept hr O
  have h1 := formula_one hr hK
  have h2 := ks_three_trees hx hK
  obtain ⟨Q, h3, h4, h5⟩ := independent_turns hr O
  exact ⟨by omega, Q, h3, h5, by omega⟩

open Classical in
/-- **Equality for twelve bases**: 29 rays and `E ≥ 26`, or 30 rays and `E ≥ 27`, each ray in a base, and `D = 24`.  Then `t = 3` and `E` is 26
(27); `δ = 0` for every ray in two or more bases; and in every base `δ` is 2 at one ray and 0 at the others, or 1 at two rays and 0 at the third. -/
theorem twelve_equality (hx : IsKS x) (hc : Covered x) (hT : numBases x = 12)
    (hE : Fintype.card V = 29 ∧ 26 ≤ numExtra x ∨ Fintype.card V = 30 ∧ 27 ≤ numExtra x) (hD : total x O = 24) :
    (∀ K, Selection (fun v (F : Frame (orthGraph x)) => v ∈ F) (Integral x O) K → trees K = 3) ∧ numExtra x + 3 = Fintype.card V ∧
    (∀ v, 2 ≤ multiplicity x v → del x O v = 0) ∧
    ∀ t : Finset V, (orthGraph x).IsNClique 3 t → ∃ a b c, t = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (del x O a = 2 ∧ del x O b = 0 ∧ del x O c = 0 ∨ del x O a = 1 ∧ del x O b = 1 ∧ del x O c = 0) := by
  have hr : IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  have h3 : ∀ K, Selection (fun v (F : Frame (orthGraph x)) => v ∈ F) (Integral x O) K → trees K = 3 ∧ numExtra x + 3 = Fintype.card V := fun K hK => by
    have h1 := formula_one hr hK
    have h2 := ks_three_trees hx hK
    omega
  obtain ⟨K, hK⟩ := exists_kept hr O
  have le : ∀ t ∈ (orthGraph x).cliqueFinset 3, ∑ v ∈ t, del x O v ≤ 2 := fun t ht => by
    have h := inequality_two hr hK ⟨t, Or.inl ((mem_cliqueFinset_iff).1 ht)⟩
    rw [(h3 K hK).1] at h
    change 1 + ∑ v ∈ t, del x O v ≤ 3 at h
    omega
  have swap : ∑ t ∈ (orthGraph x).cliqueFinset 3, ∑ v ∈ t, del x O v = ∑ v, multiplicity x v * del x O v := by
    have : ∀ t ∈ (orthGraph x).cliqueFinset 3, ∑ v ∈ t, del x O v = ∑ v, if v ∈ t then del x O v else 0 := fun t _ => by
      rw [← Finset.sum_filter]; congr 1; ext; simp
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
  have card : ((orthGraph x).cliqueFinset 3).card = 12 := by rw [← hT, numBases_eq]
  have pos : ∀ v, 1 ≤ multiplicity x v := fun v => by
    obtain ⟨t, ht, hv⟩ := hc v
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨(mem_cliqueFinset_iff).2 ht, hv⟩⟩
  have up : ∑ t ∈ (orthGraph x).cliqueFinset 3, ∑ v ∈ t, del x O v ≤ 24 := by
    have := Finset.sum_le_card_nsmul _ _ 2 le; rw [card] at this; simpa using this
  have term : ∀ v ∈ Finset.univ, del x O v ≤ multiplicity x v * del x O v := fun v _ => Nat.le_mul_of_pos_left _ (pos v)
  have low : ∑ v, del x O v = 24 := hD
  have eqv := (Finset.sum_eq_sum_iff_of_le term).1 (le_antisymm (Finset.sum_le_sum term) (by rw [← swap, low]; exact up))
  have full : ∀ t ∈ (orthGraph x).cliqueFinset 3, ∑ v ∈ t, del x O v = 2 := by
    refine (Finset.sum_eq_sum_iff_of_le le).1 (le_antisymm (Finset.sum_le_sum le) ?_)
    rw [Finset.sum_const, card, swap, ← Finset.sum_congr rfl eqv, low]; norm_num
  refine ⟨fun K hK => (h3 K hK).1, (h3 K hK).2, fun v hv => ?_, fun t ht => ?_⟩
  · have := eqv v (Finset.mem_univ _)
    by_contra h0
    have h1 : 0 < del x O v := Nat.pos_of_ne_zero h0
    nlinarith
  · obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := is3Clique_iff.1 ht
    have h := full _ ((mem_cliqueFinset_iff).2 ht)
    rw [Finset.sum_insert (by simp [ab.1, ac.1]), Finset.sum_pair bc.1] at h
    have cases : ∀ p q r : ℕ, p + (q + r) = 2 → (p = 2 ∧ q = 0 ∧ r = 0) ∨ (q = 2 ∧ p = 0 ∧ r = 0) ∨ (r = 2 ∧ p = 0 ∧ q = 0) ∨
      (p = 1 ∧ q = 1 ∧ r = 0) ∨ (p = 1 ∧ r = 1 ∧ q = 0) ∨ (q = 1 ∧ r = 1 ∧ p = 0) := by omega
    have e1 : ({a, b, c} : Finset V) = {b, a, c} := Finset.insert_comm a b {c}
    have e2 : ({a, b, c} : Finset V) = {c, a, b} := by rw [Finset.pair_comm b c, Finset.insert_comm a c]
    have e3 : ({a, b, c} : Finset V) = {a, c, b} := by rw [Finset.pair_comm b c]
    have e4 : ({a, b, c} : Finset V) = {b, c, a} := by rw [Finset.insert_comm a b, Finset.pair_comm a c]
    rcases cases _ _ _ h with k | k | k | k | k | k
    · exact ⟨a, b, c, rfl, ab.1, ac.1, bc.1, Or.inl k⟩
    · exact ⟨b, a, c, e1, ab.1.symm, bc.1, ac.1, Or.inl k⟩
    · exact ⟨c, a, b, e2, ac.1.symm, bc.1.symm, ab.1, Or.inl k⟩
    · exact ⟨a, b, c, rfl, ab.1, ac.1, bc.1, Or.inr k⟩
    · exact ⟨a, c, b, e3, ac.1, ab.1, bc.1.symm, Or.inr k⟩
    · exact ⟨b, c, a, e4, bc.1, ab.1.symm, ac.1.symm, Or.inr k⟩

end IntegralTurns
