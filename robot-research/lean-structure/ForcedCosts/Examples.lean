import ForcedCosts.Main
import CubicArrows.Examples

/-! # Controls

* With **eleven** bases on twenty rays 00 can be forbidden: `small_free_ten` fails for eleven bases (`eleven_forbid`).
* Twenty-one rays with a forced zero of degree **three**: `zero_degree` is sharp; its eleven bases miss the forced zero, so `ZeroBases 21 12` is false.
* None of the eleven bases can be left out (`eleven_needed`); the twenty rays satisfy the conclusion of `UniqueTwenty`.
* A ray-critical system in which a base takes part in two mutual pairs (22 bases, 41 rays): the condition on `T` and `n` in `no_two_mutual` is needed.
* Components: a path of three points is not a star, so the third condition of `component_star` cannot be left out. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets CubicArrows
open TwoZeros (twenty at21 ofMask masks upto)

namespace ForcedCosts.Examples

theorem rays20 : Cutting.IsRays twenty := ⟨TwoZeros.twenty_rays.ne_zero, TwoZeros.twenty_rays.not_parallel⟩

/-- The eleven bases as a list. -/
def eleven : Finset (Finset (Fin 20)) := Finset.univ.image tri

theorem eleven_facts : eleven.card = 11 ∧ (∀ k, (tri k).card = 3) ∧ ∀ k, ∀ i ∈ tri k, ∀ j ∈ tri k, i ≠ j → at21 i j = true := by decide +kernel

theorem eleven_base : ∀ t ∈ eleven, IsBase twenty t := by
  intro t ht
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
  refine ⟨fun i hi j hj hij => ⟨hij, (TwoZeros.twenty_orth i j).2 (eleven_facts.2.2 k i hi j hj hij)⟩, eleven_facts.2.1 k⟩

/-- **Eleven bases on twenty rays forbid 00 at the rays 17 and 18**; `small_free_ten` says that ten never do (for any two rays). -/
theorem eleven_forbid : eleven.card = 11 ∧ ∀ c, Colours (orthGraph twenty) eleven c → (17 : Fin 20) ∈ c ∨ (18 : Fin 20) ∈ c := by
  refine ⟨eleven_facts.1, fun c hc => TwoZeros.twenty_forbids c ⟨fun _ _ => trivial, fun v hv w hw hvw o => hc.indep v hv w hw ⟨hvw, o⟩, fun T hT _ => ?_⟩⟩
  have ne : ∀ i j, i ≠ j → T i ≠ T j := fun i j hij => TwoZeros.twenty_rays.ne_of_orth (hT i j hij)
  obtain ⟨m, hm⟩ := tri_of (s := {T 0, T 1, T 2}) (Finset.card_eq_three.2 ⟨_, _, _, ne 0 1 (by decide), ne 0 2 (by decide), ne 1 2 (by decide), rfl⟩) (by
    intro i hi j hj hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | exact (TwoZeros.twenty_orth _ _).1 (hT _ _ (by decide)))
  obtain ⟨z, hz, k⟩ := hc.meets (tri m) (Finset.mem_image_of_mem _ (Finset.mem_univ m))
  rw [hm] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  exacts [⟨0, k⟩, ⟨1, k⟩, ⟨2, k⟩]

/-- **All eleven bases are needed** (056bi, theorem): without any one of them 17 and 18 can both be 0, with all right angles in force. -/
theorem eleven_needed (k : Fin 11) : ∃ c, Colours (orthGraph twenty) (eleven.erase (tri k)) c ∧ (17 : Fin 20) ∉ c ∧ (18 : Fin 20) ∉ c := by
  obtain ⟨d1, d2, d3⟩ := dropBase_ok
  refine ⟨ofMask (dropBase k), ⟨fun i hi j hj o => ?_, fun t ht => ?_⟩, fun h => ?_, fun h => ?_⟩
  · exact Bool.false_ne_true ((d2 k i j hi hj).symm.trans ((TwoZeros.twenty_orth i j).1 o.2))
  · obtain ⟨hne, ht⟩ := Finset.mem_erase.1 ht
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨i, hi, h⟩ := d3 k k' (by rintro rfl; exact hne rfl)
    exact ⟨i, hi, h⟩
  · exact Bool.false_ne_true ((d1 k).1.symm.trans h)
  · exact Bool.false_ne_true ((d1 k).2.symm.trans h)

/-- The known twenty rays satisfy the conclusion of `UniqueTwenty`. -/
theorem unique_holds : ∃ (L : E ≃ₗᵢ[ℝ] E) (l : Fin 20 ≃ Fin 20), (∀ i, ∃ r : ℝ, r ≠ 0 ∧ twenty (l i) = r • L (twenty i)) ∧
    (((17 : Fin 20) = l 17 ∧ (18 : Fin 20) = l 18) ∨ ((17 : Fin 20) = l 18 ∧ (18 : Fin 20) = l 17)) :=
  ⟨.refl ℝ E, .refl _, fun i => ⟨1, one_ne_zero, by simp⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- The eleven bases in the 21 rays with the common perpendicular 20. -/
def eleven21 : Finset (Finset (Fin 21)) := eleven.image fun t => t.map Fin.castSuccEmb

theorem eleven21_facts : eleven21.card = 11 ∧ ∀ t ∈ eleven21, t.card = 3 ∧ (20 : Fin 21) ∉ t ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → at21 i j = true := by
  refine ⟨by unfold eleven21; rw [Finset.card_image_of_injective _ (Finset.map_injective _), eleven_facts.1], fun t ht => ?_⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
  refine ⟨by rw [Finset.card_map, eleven_facts.2.1], fun h => ?_, fun i hi j hj hij => ?_⟩
  · obtain ⟨i, -, e⟩ := Finset.mem_map.1 h
    exact absurd (congrArg Fin.val e) (by simpa using i.2.ne)
  · obtain ⟨i, hi', rfl⟩ := Finset.mem_map.1 hi
    obtain ⟨j, hj', rfl⟩ := Finset.mem_map.1 hj
    exact eleven_facts.2.2 k i hi' j hj' fun e => hij (e ▸ rfl)

/-- **A forced zero of degree three on 21 rays**, so `zero_degree` is sharp. -/
theorem degree_three : BowTies.IsRays (upto 21) ∧ (∀ c, BowTies.IsColouring (upto 21) Set.univ c → (20 : Fin 21) ∉ c) ∧ deg (upto 21) 20 = 3 := by
  refine ⟨TwoZeros.with_perpendicular.1, TwoZeros.with_perpendicular.2.2.1, ?_⟩
  have e : {w | (orthGraph (upto 21)).Adj 20 w} = ↑({17, 18, 19} : Finset (Fin 21)) := by
    ext w
    have k := TwoZeros.with_perpendicular.2.1 w
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← k]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rintro rfl; exact absurd (k.1 h) (by decide)
  unfold deg; rw [e, Set.ncard_coe_finset]; rfl

/-- **The eleven of 056bl cannot be twelve**: on 21 rays eleven bases that miss a ray can force it to 0. -/
theorem not_zeroBases : ¬ZeroBases 21 12 := fun h => by
  have hr := TwoZeros.with_perpendicular.1
  have hb : ∀ t ∈ eleven21, IsBase (upto 21) t ∧ (20 : Fin 21) ∉ t := fun t ht => by
    obtain ⟨k1, k2, k3⟩ := eleven21_facts.2 t ht
    exact ⟨⟨fun i hi j hj hij => ⟨hij, (TwoZeros.orth_iff i.2 j.2).2 (k3 i hi j hj hij)⟩, k1⟩, k2⟩
  have k := h (Fin 21) (upto 21) 20 eleven21 ⟨hr.ne_zero, hr.not_parallel⟩ (by simp) hb fun c hc h20 => by
    have o : ∀ i : Fin 20, i = 17 ∨ i = 18 → i.castSucc ∉ c := fun i hi hic => by
      refine hc.indep 20 h20 _ hic ⟨by rcases hi with rfl | rfl <;> decide, (TwoZeros.with_perpendicular.2.1 _).2 ?_⟩
      rcases hi with rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
    have k := eleven_forbid.2 (Fin.castSucc ⁻¹' c) ⟨fun i hi j hj k => hc.indep _ hi _ hj ⟨fun e => k.1 (Fin.castSucc_injective _ e), k.2⟩, fun t ht => by
      obtain ⟨z, hz, hzc⟩ := hc.meets _ (Finset.mem_image_of_mem _ ht)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hz
      exact ⟨i, hi, hzc⟩⟩
    exact k.elim (o 17 (Or.inl rfl)) (o 18 (Or.inr rfl))
  rw [eleven21_facts.1] at k
  omega

/-- **A ray-critical system with a base in two mutual pairs**: `no_two_mutual` is false without its conditions on the numbers of bases and rays. -/
theorem two_mutual_41 : ∃ x : Fin 41 → E, OneCut.RayCritical x ∧
    ∃ A B C, (mutualGraph x (bases x)).Adj A B ∧ (mutualGraph x (bases x)).Adj A C ∧ B ≠ C :=
  ⟨_, CubicArrows.Examples.x41_critical.1, _, _, _, CubicArrows.Examples.links41.1.symm, CubicArrows.Examples.links41.2, by decide⟩

/-! ### Components -/

/-- The path `0 → 1 → 2`. -/
def path (a b : Fin 3) : Prop := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

/-- **A path of three points has no loop and at most one arrow into each point, but is no star**: the condition on paths is needed. -/
theorem path_not_star : (∀ A, ¬path A A) ∧ (∀ A B C, path A C → path B C → A = B) ∧ ¬IsStar path (component path 0) := by
  refine ⟨by unfold path; decide, by unfold path; decide, ?_⟩
  have h01 : path 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : path 1 2 := Or.inr ⟨rfl, rfl⟩
  have m0 : (0 : Fin 3) ∈ component path 0 := .refl _
  have m1 : (1 : Fin 3) ∈ component path 0 := .rel _ _ h01
  have m2 : (2 : Fin 3) ∈ component path 0 := .trans _ _ _ (.rel _ _ h01) (.rel _ _ h12)
  rintro (⟨A, e, -⟩ | ⟨A, B, -, e, -, -, -⟩ | ⟨Z, -, -, h⟩)
  · rw [e] at m0 m1; exact absurd (m0.trans m1.symm) (by decide)
  · rw [e] at m0 m1 m2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m0 m1 m2
    omega
  · exact absurd ((h 0 m0 1 m1 h01).1.trans (h 1 m1 2 m2 h12).1.symm) (by decide)

/-- The star `0 → 1`, `0 → 2` is a star. -/
theorem star_holds : IsStar (fun a b : Fin 3 => a = 0 ∧ b ≠ 0) (component (fun a b : Fin 3 => a = 0 ∧ b ≠ 0) 1) :=
  component_star (by decide) (by decide) (by decide) 1

end ForcedCosts.Examples
