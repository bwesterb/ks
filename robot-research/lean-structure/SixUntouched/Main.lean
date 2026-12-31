import SixUntouched.External
import TwoRings.Lift
import SevenApart30.SevenMain
import TwoHighStars.Main

/-!
# Every direction leaves six bases untouched, at most thirty rays (math-model 057zg and 057zh)

`everyPlane`, `loadBound`, `pairBound`.  Hypotheses: `SixSearch` (the search), `Earlier` (earlier computer-assisted results) and, only for
perpendicular pairs, `SevenApart30.SevenSearch` (056e).  For every order: `five_absent`, `absent_order`.
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches
open Classical

namespace SixUntouched

open TwoThreefold (bases mul load free NoSquare mem_bases triangle mem_free third close base_eq Together)

variable {V : Type} [Fintype V] {x : V → E} {p : E}

/-- On the line of a ray the untouched bases are those of the ray. -/
theorem untouched_line {X : V} (hx : IsRays x) {r : ℝ} (h : x X = r • p) : untouched x (allBases x) p = free (orthGraph x) X := by
  have r0 : r ≠ 0 := by rintro rfl; exact hx.ne_zero X (by rw [h, zero_smul])
  rw [free_eq hx]
  ext t
  rw [mem_untouched, mem_untouched]
  refine and_congr_right fun _ => forall_congr' fun u => forall_congr' fun _ => not_congr ?_
  rw [h, real_inner_smul_left, mul_eq_zero, or_iff_right r0]

/-- **Any order**: a direction that is not a ray leaves at least five bases untouched. -/
theorem five_absent (hK : IsKS x) (hp : p ≠ 0) (no : Absent x p) : 5 ≤ (untouched x (allBases x) p).card := by
  have h4 := four_off hK hp no (exists_axes hp).choose_spec.choose_spec
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) h4)
  have ht := (Finset.mem_filter.1 ht).1
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < t.card by rw [(allBases_bases x t (mem_untouched.1 ht).1).2]; norm_num)
  have := mult_absent hK hp no u
  have : 0 < mult x (allBases x) p u := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hu⟩⟩
  omega

/-- The theorem for critical families. -/
theorem six_critical (S : SixSearch) (A : Earlier) (hc : OneCut.RayCritical x) (h30 : Fintype.card V ≤ 30) (hp : p ≠ 0) :
    6 ≤ (untouched x (allBases x) p).card := by
  have hx : IsRays x := ⟨hc.ks.ne_zero, hc.ks.not_parallel⟩
  by_cases h : ∃ X, ∃ r : ℝ, x X = r • p
  · obtain ⟨X, r, hr⟩ := h
    rw [untouched_line hx hr]
    have h1 := TwoThreefold.five_free hc.ks h30 X
    have h2 := not_five S A hc h30 X
    omega
  · push Not at h
    by_contra c
    have h1 := external hc hp h (by omega)
    have h2 : 12 ≤ (bases (orthGraph x)).card := A.twelve x hc.ks h30
    omega

theorem mem_clique {W : Type} [Fintype W] {H : SimpleGraph W} {t : Finset W} : t ∈ bases H ↔ H.IsNClique 3 t := by
  unfold TwoThreefold.bases; exact SimpleGraph.mem_cliqueFinset_iff

/-- Passing to a part can only lose untouched bases. -/
theorem untouched_part_le (hx : IsRays x) (P : V → Prop) [F : Fintype {v // P v}] (p : E) :
    (untouched (fun v : {v // P v} => x v) (allBases fun v : {v // P v} => x v) p).card ≤ (untouched x (allBases x) p).card := by
  obtain rfl : F = Subtype.fintype P := Subsingleton.elim _ _
  rw [← Finset.card_map (Finset.mapEmbedding (Function.Embedding.subtype P)).toEmbedding]
  refine Finset.card_le_card fun t ht => ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
  obtain ⟨h1, h2⟩ := mem_untouched.1 hs
  have h1 := allBases_bases _ s h1
  rw [(part_rays hx P).2] at h1
  exact mem_untouched.2 ⟨lift_bases.1 (mem_clique.2 h1), forall_lift.2 h2⟩

/-- **057zh.** -/
theorem everyPlane (S : SixSearch) (A : Earlier) : EveryPlane := by
  intro V _ x hK h30 p hp
  have hx : IsRays x := ⟨hK.ne_zero, hK.not_parallel⟩
  obtain ⟨s, hs⟩ := TwoRings.exists_critical_sub hK
  have c : Fintype.card {v // v ∈ s} ≤ 30 := (Fintype.card_subtype_le _).trans h30
  exact (six_critical S A hs c hp).trans (untouched_part_le hx (fun v => v ∈ s) p)

/-- The number of bases with a ray in the plane of `v` is `k(v) + r(v)`, any order. -/
theorem free_card_eq (hx : IsRays x) (v : V) : (free (orthGraph x) v).card + (load (orthGraph x) v + mul (orthGraph x) v) = (bases (orthGraph x)).card :=
  CommonMate.untouched_count hx v

/-- **`r(v) + k(v) ≤ T - 6`.** -/
theorem loadBound (S : SixSearch) (A : Earlier) : LoadBound := by
  intro V _ x hK h30 v
  have hx : IsRays x := ⟨hK.ne_zero, hK.not_parallel⟩
  have h := everyPlane S A x hK h30 (x v) (hK.ne_zero v)
  rw [← free_eq hx] at h
  have := free_card_eq hx v
  omega

/-- **Two rays in no common base**: `r(v) + r(w) ≤ T - 6`.  (For rays that are not perpendicular this is the new case of 057zg.) -/
theorem pair_apart (S : SixSearch) (A : Earlier) (hK : IsKS x) (h30 : Fintype.card V ≤ 30) {v w : V} (n : v ≠ w) (h : ¬Together (orthGraph x) v w) :
    mul (orthGraph x) v + mul (orthGraph x) w + 6 ≤ (bases (orthGraph x)).card := by
  have c := cross_orth (x v) (x w)
  have h6 := everyPlane S A x hK h30 (BowTies.cross (x v) (x w)) (ProjectedSigns.cross_ne (hK.ne_zero v) (hK.not_parallel v w n))
  have sub : untouched x (allBases x) (BowTies.cross (x v) (x w)) ⊆ (bases (orthGraph x)).filter fun t => ¬(v ∈ t ∨ w ∈ t) := fun t ht => by
    obtain ⟨h1, h2⟩ := mem_untouched.1 ht
    refine Finset.mem_filter.2 ⟨h1, ?_⟩
    rintro (k | k)
    · exact h2 v k (by rw [real_inner_comm]; exact c.1)
    · exact h2 w k (by rw [real_inner_comm]; exact c.2)
  have h1 := Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) fun t => v ∈ t ∨ w ∈ t
  have h2 : ((bases (orthGraph x)).filter fun t => v ∈ t ∨ w ∈ t).card = mul (orthGraph x) v + mul (orthGraph x) w := by
    rw [Finset.filter_or, Finset.card_union_of_disjoint, mul_eq, mul_eq]
    rw [Finset.disjoint_left]
    intro t a b
    exact h ⟨t, (Finset.mem_filter.1 a).1, (Finset.mem_filter.1 a).2, (Finset.mem_filter.1 b).2⟩
  have := Finset.card_le_card sub
  omega

/-- The hypotheses of 056e in the form of its library. -/
theorem remain (A : Earlier) (S₇ : SevenApart30.SevenSearch) (hK : IsKS x) (h30 : Fintype.card V ≤ 30) {e : Fin 3 → E} (he : Orthonormal ℝ e) :
    7 ≤ (SixResidual.residual x (allBases x) e).card :=
  SevenApart30.seven_remain (TwoHighStars.fourteen (by norm_num) A.interiors) S₇ ⟨hK.ne_zero, hK.not_parallel⟩ (SixResidual.ks_system hK).1
    (SixResidual.ks_system hK).2 h30 he

theorem times_eq (v : V) : SixResidual.times (allBases x) v = mul (orthGraph x) v := rfl

/-- The frame of two perpendicular rays. -/
theorem pair_frame (hK : IsKS x) {v w : V} (o : (orthGraph x).Adj v w) : ∃ e : Fin 3 → E, Orthonormal ℝ e ∧
    SixResidual.OnLine x (e 0) v ∧ SixResidual.OnLine x (e 1) w ∧
      (SixResidual.residual x (allBases x) e).card + (mul (orthGraph x) v + mul (orthGraph x) w + SixResidual.mult x (allBases x) (e 2)) =
        (bases (orthGraph x)).card + if SixResidual.Listed x (allBases x) e then 2 else 0 := by
  have hx : Cutting.IsRays x := ⟨hK.ne_zero, hK.not_parallel⟩
  have c := cross_orth (x v) (x w)
  have c0 : BowTies.cross (x v) (x w) ≠ 0 := ProjectedSigns.cross_ne (hK.ne_zero v) (hK.not_parallel v w o.1)
  let q : Fin 3 → E := ![x v, x w, BowTies.cross (x v) (x w)]
  have q0 : ∀ i, q i ≠ 0 := fun i => by fin_cases i; exacts [hK.ne_zero v, hK.ne_zero w, c0]
  have qo : ∀ i j, i ≠ j → ⟪q i, q j⟫_ℝ = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact o.2
      | exact c.1
      | exact c.2
      | (rw [real_inner_comm]; exact o.2)
      | (rw [real_inner_comm]; exact c.1)
      | (rw [real_inner_comm]; exact c.2)
  have he := SixResidual.unit_orthonormal q0 qo
  refine ⟨SixResidual.unit q, he, (SixResidual.unit_onLine q0).2 ⟨1, (one_smul _ _).symm⟩, (SixResidual.unit_onLine q0).2 ⟨1, (one_smul _ _).symm⟩, ?_⟩
  have h := SixResidual.residual_card (SixResidual.ks_system hK).1 hx he
  rw [Fin.sum_univ_three, SixResidual.unit_mult q0 (i := 0), SixResidual.unit_mult q0 (i := 1)] at h
  have m0 : SixResidual.mult x (SixResidual.allBases x) (q 0) = mul (orthGraph x) v := SixResidual.mult_eq hx v
  have m1 : SixResidual.mult x (SixResidual.allBases x) (q 1) = mul (orthGraph x) w := SixResidual.mult_eq hx w
  rw [m0, m1] at h
  convert h <;> rfl

/-- A frame that is a base has a ray on its third axis. -/
theorem listed_pos {e : Fin 3 → E} (h : SixResidual.Listed x (allBases x) e) (i : Fin 3) : 1 ≤ SixResidual.mult x (allBases x) (e i) := by
  obtain ⟨t, ht, k⟩ := h
  exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, k i⟩⟩

/-- **057zg: `r(v) + r(w) ≤ T - 6` for all pairs.**  Perpendicular pairs: 056e. -/
theorem pairBound (S : SixSearch) (A : Earlier) (S₇ : SevenApart30.SevenSearch) : PairBound := by
  intro V _ x hK h30 v w n
  by_cases h : Together (orthGraph x) v w
  · obtain ⟨t, ht, hv, hw⟩ := h
    obtain ⟨e, he, -, -, k⟩ := pair_frame hK ((mem_bases.1 ht).1 v hv w hw n)
    have h7 := remain A S₇ hK h30 he
    by_cases l : SixResidual.Listed x (allBases x) e
    · rw [ite_eq_left l] at k
      have := listed_pos l 2
      omega
    · rw [ite_eq_right l] at k; omega
  · exact pair_apart S A hK h30 n h

/-- **At thirteen bases at most one ray is in four bases.** -/
theorem one_fourfold (S : SixSearch) (A : Earlier) (S₇ : SevenApart30.SevenSearch) (hK : IsKS x) (h30 : Fintype.card V ≤ 30)
    (h13 : (bases (orthGraph x)).card = 13) : (Finset.univ.filter fun v => 4 ≤ mul (orthGraph x) v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro v hv w hw
  by_contra n
  have := pairBound S A S₇ x hK h30 v w n
  have := (Finset.mem_filter.1 hv).2
  have := (Finset.mem_filter.1 hw).2
  omega

/-- **A ray in `T - 9` bases leaves at most three for every other ray.** -/
theorem others_three (S : SixSearch) (A : Earlier) (S₇ : SevenApart30.SevenSearch) (hK : IsKS x) (h30 : Fintype.card V ≤ 30) {v w : V}
    (hv : mul (orthGraph x) v + 9 = (bases (orthGraph x)).card) (n : v ≠ w) : mul (orthGraph x) w ≤ 3 := by
  have := pairBound S A S₇ x hK h30 v w n
  omega

/-- **Any order**: a direction on no ray of a critical family leaves six bases untouched, or the family has at least `2 T + 7` rays. -/
theorem absent_order (hc : OneCut.RayCritical x) (hp : p ≠ 0) (no : Absent x p) :
    6 ≤ (untouched x (allBases x) p).card ∨ (untouched x (allBases x) p).card = 5 ∧ 2 * (bases (orthGraph x)).card + 7 ≤ Fintype.card V := by
  have h5 := five_absent hc.ks hp no
  by_cases h : 6 ≤ (untouched x (allBases x) p).card
  · exact Or.inl h
  · exact Or.inr ⟨by omega, external hc hp no (by omega)⟩

end SixUntouched
