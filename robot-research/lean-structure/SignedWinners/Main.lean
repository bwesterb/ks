import SignedWinners.Count
import SeparatedTargets.Main

/-!
# Main theorems

`noCubicBase`: the theorem of 057l.  `noCubicBase_le`: the same in the form of `ThreeForced.NoCubicBase N`, for every `N`.  `fourOutgoing`: the form used in 057m.
`deleted_impossible`: the family of ten bases alone.  `threeForced`, `atMostTwo`, `counts`, `paths`: 055e, section 3, for any number of rays.
Proved on the way without a hypothesis: `signedContact` ((1), (2)), `signRule`, `threeWinners` ((3)), in `Sphere.lean`; `count` in `Count.lean`.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace SignedWinners

open EndPrices
open ThreeForced (Deleted deleted_of_cubic)

/-- The reduction to earlier statements: 037b, 057e, 057j and the bounds of 057i for the contacts of nine and ten disjoint bases. -/
theorem deleted_impossible_of (h037b : TypeCosts.ForcedOneNeeds 23) (h057e : PentagonCut.ForcedPair 28) (h057j : LowOverlap.TenBases)
    (h9 : TwoMoreLines.ContactBound 9 30) (h10 : TwoMoreLines.ContactBound 10 37) {W : Type} [Fintype W] {y : W → E} {e : Fin 3 → E} {z : Fin 3 → W} :
    ¬Deleted y e z := by
  intro D
  rcases Nat.lt_or_ge (Fintype.card W) 29 with h | h
  · exact D.not_28 h037b h057e (by omega)
  · exact not_29 D (fun i j hij => D.overlap (N := Fintype.card W) (fun V _ x a b hx _ hb _ hab fa fb => h057j V x a b hx hb hab fa fb) le_rfl hij) h9 h10 h

/-- **The family of ten bases alone**, any number of rays: three different rays that are 1 in every colouring are never at right angles to the three members of one
orthonormal base (one each).  (`Deleted` contains the bounds of 027c and 031 that come from eleven bases.) -/
theorem deleted_impossible (h037b : TypeCosts.ForcedOneNeeds 23) (h057e : PentagonCut.ForcedPair 28) (h057i : AlmostAllContacts.EightUnique)
    {W : Type} [Fintype W] {y : W → E} {e : Fin 3 → E} {z : Fin 3 → W} : ¬Deleted y e z :=
  deleted_impossible_of h037b h057e (LowOverlap.tenBases h057e h057i) (AlmostAllContacts.nineTenTheorem h057i).1 (AlmostAllContacts.nineTenTheorem h057i).2

/-- **057l**: a Kochen-Specker system with exactly eleven bases, any number of rays: every base of three private rays has a ray of degree at least four. -/
theorem noCubicBase (h037b : TypeCosts.ForcedOneNeeds 23) (h057e : PentagonCut.ForcedPair 28) (h057i : AlmostAllContacts.EightUnique) : NoCubicBase := by
  intro V _ x h h11 t ht hp
  by_contra hcon
  push Not at hcon
  obtain ⟨W, _, y, e, z, D, -⟩ := deleted_of_cubic h h11 ht hp fun v hv => by have := hcon v hv; omega
  exact deleted_impossible h037b h057e h057i D

/-- In the form of 055d and 055f, for every number of rays. -/
theorem noCubicBase_le (h037b : TypeCosts.ForcedOneNeeds 23) (h057e : PentagonCut.ForcedPair 28) (h057i : AlmostAllContacts.EightUnique) (N : ℕ) :
    ThreeForced.NoCubicBase N := fun x h _ => noCubicBase h037b h057e h057i x h

/-- **The form used in 057m**: at least four right angles leave a base of three private rays. -/
theorem fourOutgoing (h037b : TypeCosts.ForcedOneNeeds 23) (h057e : PentagonCut.ForcedPair 28) (h057i : AlmostAllContacts.EightUnique) : FourOutgoing := by
  intro V _ x h h11 t ht hp
  -- each ray has an extra neighbour (036)
  have three : ∀ v ∈ t, 3 ≤ (orthGraph x).degree v := by
    have S := ThreeForced.covered_inBases h h11
    obtain ⟨s, hs, rfl⟩ := ThreeForced.exists_part (U := ThreeForced.inBases x) ht fun a ha => ⟨t, ht, ha⟩
    have p' : ∀ v ∈ s, numBases (orthGraph (ThreeForced.part x (ThreeForced.inBases x))) v = 1 := fun v hv => by
      rw [ThreeForced.numBases_part ThreeForced.closed_inBases]; exact hp v.1 (ThreeForced.mem_map_inc.2 hv)
    obtain ⟨By, ext⟩ := ThreeForced.rest_of_private S hs p'
    have := TenRequired.ten_graph (orthGraph (ThreeForced.part (ThreeForced.part x (ThreeForced.inBases x)) (ThreeForced.off s))) _ _ By.rays.ne_zero (fun v w h => h.2) (fun t ht => mem_bases.1 ht) By.card.le
    unfold GraphUncolourable at this
    push Not at this
    obtain ⟨c, c1, c2⟩ := this
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨u, -, hu⟩ := ext c c1 c2 a ha
    have h1 : 1 ≤ mm (orthGraph (ThreeForced.part x (ThreeForced.inBases x))) a := Finset.card_pos.2 ⟨_, hu⟩
    have h2 := degree_eq (TurnsHarmonic.noSq (ThreeForced.isRays_part (U := ThreeForced.inBases x) ⟨h.ne_zero, h.not_parallel⟩)) a
    rw [p' a ha] at h2
    have h3 := ThreeForced.degree_part (x := x) a
    show 3 ≤ (orthGraph x).degree a.1
    omega
  refine ⟨three, ?_⟩
  obtain ⟨w, hw, h4⟩ := noCubicBase h037b h057e h057i x h h11 t ht hp
  have := Finset.sum_lt_sum three ⟨w, hw, h4⟩
  rw [Finset.sum_const, (mem_bases.1 ht).card_eq, smul_eq_mul] at this
  exact this

/-! ### 055e, section 3, for any number of rays -/

/-- The hypothesis of `SeparatedTargets`, for every number of rays. -/
theorem threeForced (h037b : TypeCosts.ForcedOneNeeds 23) (h057e : PentagonCut.ForcedPair 28) (h057i : AlmostAllContacts.EightUnique) (N : ℕ) :
    SeparatedTargets.ThreeForced N := by
  intro V _ x h _ h11 _ t ht hp
  have e : Cutting.bases x = bases (orthGraph x) := ThreeForced.cut_bases
  rw [e] at h11 ht hp
  obtain ⟨v, hv, h4⟩ := noCubicBase h037b h057e h057i x h h11 t ht fun v hv => by
    have := hp v hv; unfold SeparatedTargets.mult at this; rw [← this]; unfold numBases SharedWinner.basesAt; congr
  refine ⟨v, hv, h4.trans_eq ?_⟩
  unfold SeparatedTargets.deg
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
  congr 1; ext w; simp

section targets
open SeparatedTargets (numSources numLoose numCentreTargets numDouble numMutual numExceptional numPrivate targetGraph)
variable {V : Type} [Fintype V] {x : V → E} (S : SeparatedTargets.Eleven x) (h037b : TypeCosts.ForcedOneNeeds 23) (h057e : PentagonCut.ForcedPair 28)
  (h057i : AlmostAllContacts.EightUnique)
include S h037b h057e h057i

/-- At most two sources in a base. -/
theorem atMostTwo : SeparatedTargets.AtMostTwo x (Cutting.bases x) := S.atMostTwo (threeForced h037b h057e h057i _) le_rfl

/-- The three inequalities, with the correction `numExceptional` of `SeparatedTargets` (gap in 055e at centre targets). -/
theorem counts :
    numSources x (Cutting.bases x) ≤ numLoose (Cutting.bases x) + numCentreTargets x (Cutting.bases x) ∧
    2 * numSources x (Cutting.bases x) + numCentreTargets x (Cutting.bases x) ≤
      11 + numDouble x (Cutting.bases x) + 2 * numMutual x (Cutting.bases x) + numExceptional x (Cutting.bases x) ∧
    4 * numSources x (Cutting.bases x) + 2 * numCentreTargets x (Cutting.bases x) ≤
      numPrivate (Cutting.bases x) + numDouble x (Cutting.bases x) + 2 * numMutual x (Cutting.bases x) + numExceptional x (Cutting.bases x) :=
  S.counts (threeForced h037b h057e h057i _) le_rfl

/-- The graph on the targets consists of paths on at most four vertices. -/
theorem paths :
    (targetGraph x (Cutting.bases x)).IsAcyclic ∧
    (∀ v p q r, (targetGraph x (Cutting.bases x)).Adj v p → (targetGraph x (Cutting.bases x)).Adj v q → (targetGraph x (Cutting.bases x)).Adj v r →
      p = q ∨ p = r ∨ q = r) ∧
    ∀ v w (p : (targetGraph x (Cutting.bases x)).Walk v w), p.IsPath → p.length ≤ 3 :=
  S.paths (threeForced h037b h057e h057i _) le_rfl

end targets

end SignedWinners
