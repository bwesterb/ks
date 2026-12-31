import TenDetermine.ExampleTrees
import SevenPairs.Closure
import ClosedNeighbourhood.Examples
import EssentialBases.Examples

/-!
# Controls: the systems of Conway and Kochen (31 rays) and of Peres (33 rays)

No system with at most thirty rays is known, so the theorem cannot be tried on one.  Here is what taking common perpendiculars gives in
the two best known systems, for **every** set that meets every base.  No search hypothesis.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations SevenPairs

namespace TenDetermine.Controls

/-! ### Conway and Kochen -/

open Exchange.Examples (ck)
/-- The system is ray-critical. -/
theorem ck_critical : OneCut.RayCritical ck := ClosedNeighbourhood.Examples.ck_critical

theorem ck_adj {i j : Fin 31} : (orthGraph ck).Adj i j ↔ (ClosedNeighbourhood.Examples.nb i).testBit j = true :=
  ⟨fun h => ClosedNeighbourhood.Examples.orth_nb.1 h.2, fun h => ⟨by
    rintro rfl
    have : ∀ i : Fin 31, (ClosedNeighbourhood.Examples.nb i).testBit i = false := by decide +kernel
    rw [this] at h; exact absurd h (by decide), ClosedNeighbourhood.Examples.orth_nb.2 h⟩⟩

theorem full31 : ∀ i : Fin 31, (2 ^ 31 - 1).testBit i = true := by decide +kernel

/-- **Conway and Kochen: every set of rays that meets every base determines the system.** -/
theorem ck_reached {Y : Set (Fin 31)} (hY : MeetsBases ck Y) : reached ck Y = Set.univ :=
  Set.eq_univ_of_forall fun i => Tree.sound (g := fun i => ClosedNeighbourhood.Examples.nbs.getD i 0) (goal := 2 ^ 31 - 1) (fun _ _ h => ck_adj.2 h) hY ckTree 0
    (by decide +kernel) (fun i hi => by rw [Nat.zero_testBit] at hi; exact absurd hi (by decide)) i (full31 i)

/-! ### Peres -/

open SixResidual (Peres.ray Peres.z Peres.tab Peres.od)

theorem peres_adj {i j : Fin 33} : (orthGraph Peres.ray).Adj i j ↔ (Peres.tab i).testBit j = true :=
  ⟨fun h => SixResidual.Peres.orth.1 h.2, fun h => ⟨SixResidual.Peres.od_ne h, SixResidual.Peres.orth.2 h⟩⟩

/-- The system is ray-critical. -/
theorem peres_critical : OneCut.RayCritical Peres.ray := by
  classical
  refine ⟨SixResidual.Peres.isKS, fun q => ?_⟩
  obtain ⟨c, h1, h2, h3⟩ := EssentialBases.Examples.peres_critical (T := SixResidual.Peres.T16) subset_rfl q
  refine ⟨c, h1, fun v hv w hw o => h2 v hv w hw o.1 o.2, fun t ht hq => h3 t ?_ hq⟩
  rw [← SixResidual.Peres.allBases_eq, SixResidual.mem_allBases]
  exact (@SimpleGraph.mem_cliqueFinset_iff _ _ _ (_) (_) _ _).1 ht

/-- The rays with a coordinate `p + q √2`, `q ≠ 0`. -/
def roots : Set (Fin 33) := {v | ∃ i, (Peres.z v i).2 ≠ 0}

/-- The neighbours of a ray as bits, for all numbers. -/
def pnb (i : ℕ) : ℕ := if h : i < 33 then Peres.tab ⟨i, h⟩ else 0

theorem pnb_adj (i j : Fin 33) (h : (pnb i).testBit j = true) : (orthGraph Peres.ray).Adj i j := by
  rw [pnb, dite_eq_left i.2] at h; exact peres_adj.2 h

/-- The rays without `√2`, as bits. -/
def plain : ℕ := 2235695273

theorem plain_iff : ∀ i : Fin 33, plain.testBit i = true ↔ ¬∃ k, (Peres.z i k).2 ≠ 0 := by decide +kernel

theorem full33 : ∀ i : Fin 33, (2 ^ 33 - 1).testBit i = true := by decide +kernel

/-- **Peres: every set of rays that meets every base determines the system, or exactly the rays with a square root of two are left out.** -/
theorem peres_reached {Y : Set (Fin 33)} (hY : MeetsBases Peres.ray Y) : reached Peres.ray Y = Set.univ ∨ (reached Peres.ray Y)ᶜ = roots := by
  have h1 := Tree.sound (g := pnb) (goal := plain) pnb_adj hY peresTree 0 (by decide +kernel) fun i hi => by
    rw [Nat.zero_testBit] at hi; exact absurd hi (by decide)
  by_cases h : ∃ w ∈ roots, w ∈ reached Peres.ray Y
  · obtain ⟨w, hr, hw⟩ := h
    have ok : ∀ w : Fin 33, plain.testBit w = true ∨ (peresMore.getD w .leaf).ok 33 pnb (2 ^ 33 - 1) (plain ||| 1 <<< w.1) = true := by decide +kernel
    have hw' : plain.testBit w = false := by
      rw [← Bool.not_eq_true, plain_iff, not_not]; exact hr
    exact Or.inl (Set.eq_univ_of_forall fun i => Tree.sound pnb_adj hY _ _ ((ok w).resolve_left (by rw [hw']; decide)) (fun j hj => by
      rcases (testBit_add _ _ _).1 hj with h | h
      exacts [h1 j h, Fin.ext h ▸ hw]) i (full33 i))
  · push Not at h
    refine Or.inr (Set.ext fun v => ⟨fun hv => ?_, fun hv => h v hv⟩)
    by_contra hr
    exact hv (h1 v ((plain_iff v).2 hr))

/-- **Both happen**: the nine rays without a square root meet every base and reach nothing else; the 24 rays left out are at least twenty, as in
the theorem. -/
theorem peres_left_out : MeetsBases Peres.ray rootsᶜ ∧ reached Peres.ray rootsᶜ = rootsᶜ ∧ roots.ncard = 24 := by
  refine ⟨fun a b c h1 h2 h3 => ?_, subset_antisymm (reached_least subset_rfl fun v a ha b hb hab h1 h2 => ?_) subset_reached, ?_⟩
  · have : ∀ a b : Fin 33, (Peres.tab a).testBit b = true → ∀ c : Fin 33, (Peres.tab a).testBit c = true → (Peres.tab b).testBit c = true →
        plain.testBit a = true ∨ plain.testBit b = true ∨ plain.testBit c = true := by decide +kernel
    have h := this a b (peres_adj.1 h1) c (peres_adj.1 h2) (peres_adj.1 h3)
    rw [plain_iff, plain_iff, plain_iff] at h
    exact h
  · have : ∀ v a : Fin 33, (Peres.tab v).testBit a = true → plain.testBit a = true → ∀ b : Fin 33, (Peres.tab v).testBit b = true →
        plain.testBit b = true → a ≠ b → plain.testBit v = true := by decide +kernel
    exact (plain_iff v).1 (this v a (peres_adj.1 h1) ((plain_iff a).2 ha) b (peres_adj.1 h2) ((plain_iff b).2 hb) hab)
  · have e : roots = ((Finset.univ.filter fun v : Fin 33 => plain.testBit v = false : Finset (Fin 33)) : Set (Fin 33)) := by
      ext v
      simp only [roots, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and, ← Bool.not_eq_true, plain_iff, not_not]
    rw [e, Set.ncard_coe_finset]; decide +kernel

/-- **One ray more**: the nine rays and any ray with a square root determine the system of Peres. -/
theorem peres_ten {Y : Set (Fin 33)} (hY : rootsᶜ ⊆ Y) (h : ∃ v ∈ Y, v ∈ roots) : reached Peres.ray Y = Set.univ := by
  obtain ⟨v, h1, h2⟩ := h
  refine (peres_reached (meets_mono peres_left_out.1 hY)).resolve_right fun e => ?_
  exact (e ▸ h2 : v ∈ (reached Peres.ray Y)ᶜ) (subset_reached h1)

end TenDetermine.Controls
