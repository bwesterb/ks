import ThreeForced.Delete

/-!
# 055d: through thirty rays
-/

open Classical TriangleRules

namespace ThreeForced

open EndPrices
open EndpointCaps (Sh)

variable {V : Type} [Fintype V] {x : V → E}

/-- **From a base with three private cubic rays to ten bases with three forced ones**, on at most `|V| - 3` rays. -/
theorem deleted_of_cubic (h : IsKS x) (h11 : (bases (orthGraph x)).card = 11) {t : Finset V} (ht : t ∈ bases (orthGraph x))
    (hp : ∀ v ∈ t, numBases (orthGraph x) v = 1) (hd : ∀ v ∈ t, (orthGraph x).degree v ≤ 3) :
    ∃ (W : Type) (_ : Fintype W) (y : W → E) (e : Fin 3 → E) (z : Fin 3 → W), Deleted y e z ∧ Fintype.card W + 3 ≤ Fintype.card V := by
  have S := covered_inBases h h11
  obtain ⟨s, hs, rfl⟩ := exists_part (U := inBases x) ht fun a ha => ⟨t, ht, ha⟩
  have p' : ∀ v ∈ s, numBases (orthGraph (part x (inBases x))) v = 1 := fun v hv => by
    rw [numBases_part closed_inBases]; exact hp v.1 (mem_map_inc.2 hv)
  have hx : BowTies.IsRays (part x (inBases x)) := isRays_part ⟨h.ne_zero, h.not_parallel⟩
  obtain ⟨h1, e, z, D⟩ := exists_deleted S hs p' fun v hv => by
    have h2 := degree_eq (TurnsHarmonic.noSq hx) v
    have h3 := (degree_part v).trans (hd v.1 (mem_map_inc.2 hv))
    rw [p' v hv] at h2
    omega
  have h2 := Fintype.card_le_of_injective (Subtype.val : {v // v ∈ inBases x} → V) Subtype.val_injective
  exact ⟨_, _, _, e, z, D, by omega⟩

/-- **Sections 3 and 4**: ten bases on at most 27 rays do not have three such forced ones. -/
theorem Deleted.not_27 {W : Type} [Fintype W] {y : W → E} {e : Fin 3 → E} {z : Fin 3 → W} (D : Deleted y e z) (h23 : TypeCosts.ForcedOneNeeds 23)
    (hF : PentagonCut.ForcedPair 27) (hn : Fintype.card W ≤ 27) : False := by
  have h1 := D.many h23
  have h2 := D.centres
  have h3 := D.joint_le fun i j hij => D.overlap hF hn hij
  exact ten_impossible D.bounded D.forced (fun v hv => forced_zz D.bounded le_rfl D.forced hv) rfl (by omega) (by omega) (by convert h3)

/-- **055d.** -/
theorem noCubicBase_30 (h23 : TypeCosts.ForcedOneNeeds 23) (hF : PentagonCut.ForcedPair 27) : NoCubicBase 30 := by
  intro V _ x h hn h11 t ht hp
  by_contra hcon
  push Not at hcon
  obtain ⟨W, _, y, e, z, D, hc⟩ := deleted_of_cubic h h11 ht hp fun v hv => by have := hcon v hv; omega
  exact D.not_27 h23 hF (by omega)

end ThreeForced
