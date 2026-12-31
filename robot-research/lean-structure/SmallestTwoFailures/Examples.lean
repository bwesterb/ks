import SmallestTwoFailures.Main

/-!
# Controls

`copy_minimal`: a copy of Yu-Oh is a minimal failure.  `attained`: the bound thirty is attained, so the hypotheses of `Least` can be met.  `not_covered`: with only 26 rays two failures are disjoint, if the bases
are not asked for: `AllCovered` is needed.  `sharp`: the hypotheses of `ThirtyOne` can be met, too, and its bound is attained: a covered
family with 31 rays, two disjoint copies and exactly three rays of degree two.
-/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy

namespace SmallestTwoFailures

theorem copy_minimal (U : E ≃ₗᵢ[ℝ] E) : Minimal (copy U) := by
  have ok : ∀ i, Good (whole (pz i)) ∧ InList YV (whole (pz i)) := by decide +kernel
  have ne : ∀ i j, i ≠ j → cross (whole (pz i)) (whole (pz j)) ≠ zero3 := by decide +kernel
  let f : Fin 13 → copy U := fun i => ⟨pt U (whole (pz i)), by
    obtain ⟨w, hw, z⟩ := (ok i).2
    rw [(pt_eq (ok i).1 (good_YV w hw)).2 z]; exact mem_rays.2 ⟨w, hw, rfl⟩⟩
  have inj : Function.Injective f := fun i j h => by_contra fun ij => ne i j ij ((pt_eq (ok i).1 (ok j).1).1 (congrArg Subtype.val h))
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨inj, by rw [Fintype.card_fin, Fintype.card_coe, card_copy]⟩
  have c : RigidFifteen.IsCopy (RigidFifteen.part rep (copy U)) RigidFifteen.thirteen := ⟨Equiv.ofBijective f bij, U, fun i => by
    obtain ⟨r, -, e⟩ := rep_pt (U := U) (ok i).1
    refine ⟨r, ?_⟩
    have : rep (f i).1 = r • U (RigidFifteen.thirteen i) := by
      rw [show (f i).1 = pt U (whole (pz i)) from rfl, e]; congr 2
      ext j; fin_cases j <;> simp [RigidFifteen.thirteen, RigidFifteen.rv, vec, whole, pz, Num.val]
    exact this⟩
  exact c.critical (real_part _) RigidFifteen.thirteen_critical

theorem two_failures_family (s : Bool) (c : Fin 4 → Fin 3) (g : E ≃ₗᵢ[ℝ] E) : TwoFailures (rays g (family s c)) := by
  obtain ⟨-, -, h1, h2, h3, -⟩ := families g s c
  exact ⟨_, h1, _, h2, h3, (copy_minimal _).1, (copy_minimal _).1⟩

/-- The bound thirty is attained. -/
theorem attained : ∃ X : Finset Ray, AllCovered rep X ∧ TwoFailures X ∧ X.card = 30 :=
  ⟨rays (.refl ℝ E) (family true 0), (families _ _ _).2.1, two_failures_family _ _ _, (families _ _ _).1⟩

/-- Without the bases 26 rays are enough. -/
theorem not_covered : ∃ X : Finset Ray, TwoFailures X ∧ X.card = 26 :=
  ⟨copy (.refl ℝ E) ∪ copy ((halfTurn true).trans (.refl ℝ E)), ⟨_, Finset.subset_union_left, _, Finset.subset_union_right, by rw [copy_halfTurn]; exact copies_disjoint, (copy_minimal _).1, (copy_minimal _).1⟩,
    by rw [copy_halfTurn, ← card_UT (g := .refl ℝ E) (s := true), ← union_UT]; rfl⟩

/-- **31 rays, and the bound three of `ThirtyOne` is attained**: a pair at the first body that touches the new ray of the second one. -/
theorem sharp : ∃ X : Finset Ray, AllCovered rep X ∧ X.card = 31 ∧ (degTwo X).card = 3 ∧ ∃ U V, copy U ⊆ X ∧ copy V ⊆ X ∧ Disjoint (copy U) (copy V) := by
  have good := many_good; have apart := many_apart; have cov := many_covered
  have u : ∀ g, rays g (UT true) ⊆ rays g many31 := fun g => by rw [many31, rays_append]; exact Finset.subset_union_left
  have two : degTwo (rays (.refl ℝ E) many31) = rays (.refl ℝ E) (many31.filter fun v => (many31.filter fun w => dot v w = zeroN).length = 2) := by
    ext p; simp only [degTwo, Finset.mem_filter, mem_rays, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, h⟩; exact ⟨v, ⟨hv, by rwa [degree_list good apart (good v hv)] at h⟩, rfl⟩
    · rintro ⟨v, ⟨hv, h⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, by rwa [degree_list good apart (good v hv)]⟩
  refine ⟨rays (.refl ℝ E) many31, fun p hp => ?_, by rw [card_rays good apart]; rfl, ?_, .refl ℝ E, (halfTurn true).trans (.refl ℝ E), ?_, ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := mem_rays.1 hp; exact (covered_list good (good v hv)).2 (cov v hv)
  · rw [two, card_rays (fun v hv => good v (List.mem_filter.1 hv).1) (apart.sublist List.filter_sublist)]; exact many_three
  · refine Finset.Subset.trans ?_ (u _); rw [← union_UT]; exact Finset.subset_union_left
  · rw [copy_halfTurn]; refine Finset.Subset.trans ?_ (u _); rw [← union_UT]; exact Finset.subset_union_right
  · rw [copy_halfTurn]; exact copies_disjoint

end SmallestTwoFailures
