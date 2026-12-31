import SeparatedTargets.Four
import ClosedNeighbourhood.Examples

/-! # Controls

* `source_iff_pointsTo`: sources are the rays that *point to* another one in `ClosedNeighbourhood` (math-model 058).
* `ck_source`, `ck_forced`: in the system of 31 rays and 17 bases of Conway and Kochen there are sources, so the theorems for any number of
  bases speak about something.
* `eleven_needed_private`, `eleven_needed_disjoint`: in that system a target has neighbours in two bases, and two targets of sources in
  different bases are private and have a common neighbour: "eleven bases" is needed in sections 1 and 2.
* `uncolourable_needed`: without "no colouring" the deletion of the source base does not force the target.
No system with exactly eleven bases is known, so `Eleven` itself has no example. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts Classical
open Exchange.Examples (ck ck_isKS tris)
open ClosedNeighbourhood (PointsTo)
open ClosedNeighbourhood.Examples (sets bases_eq nb orth_nb)

namespace SeparatedTargets.Examples

theorem source_iff_pointsTo {V : Type} [Fintype V] {x : V → E} (h : IsKS x) {a v : V} :
    (∃ A, Source x (bases x) A a v) ↔ PointsTo x a v := by
  have hL := listed_of h
  have ne : ∀ {p q : V}, ⟪x p, x q⟫_ℝ = 0 → p ≠ q := by
    rintro p _ o rfl; exact h.ne_zero p (inner_self_eq_zero.1 o)
  have e1 : (through x a).card = mult (bases x) a := by unfold through mult; congr
  have e2 : (OneSide.horizontal x a).ncard = deg x a := by
    unfold deg; congr 1; ext w; exact ⟨fun o => ⟨ne o, o⟩, fun k => k.2⟩
  constructor
  · rintro ⟨A, s⟩
    refine ⟨by rw [e1, s.mult], by rw [e2, source_deg hL s], s.adj.2, fun t ht hv => ?_⟩
    obtain ⟨k1, k2⟩ := mem_through.1 ht
    exact s.out (s.only t (mem_bases.2 k1) k2 ▸ hv)
  · intro p
    obtain ⟨A, hA⟩ := Finset.card_eq_one.1 p.priv
    have m : A ∈ through x a := by rw [hA]; simp
    obtain ⟨k1, k2⟩ := mem_through.1 m
    exact ⟨A, (source_iff hL).2 ⟨mem_bases.2 k1, k2, by rw [← e1, p.priv], by rw [← e2, p.three], ⟨ne p.orth, p.orth⟩, p.extra A m⟩⟩

theorem ck_adj {i j : Fin 31} (h : (nb i).testBit j = true) (hij : i ≠ j) : (orthGraph ck).Adj i j := ⟨hij, orth_nb.2 h⟩

/-- A source of the system, from a kernel computation. -/
theorem ck_mk {A : Finset (Fin 31)} {a v : Fin 31} (h1 : A ∈ sets) (h2 : a ∈ A) (h3 : (sets.filter fun t => a ∈ t).card = 1)
    (h4 : (nb a).testBit v = true) (h5 : a ≠ v) (h6 : v ∉ A) (h7 : ∀ w : Fin 31, (nb a).testBit w = true → w ∈ A ∨ w = v) :
    Source ck (bases ck) A a v := by
  have hb := bases_eq
  refine ⟨hb ▸ h1, h2, ?_, ck_adj h4 h5, h6, fun w hw => h7 w (orth_nb.1 hw.2)⟩
  rw [hb]
  intro t ht hat
  exact only_of_le (F := sets) (by unfold mult; exact le_of_eq (by convert h3)) h1 h2 ht hat

/-- **The rays 5 = `(0,1,2)` and 1 = `(0,1,-2)` are sources**, with targets 23 = `(1,2,-1)` and 25 = `(1,2,1)`. -/
theorem ck_source : Source ck (bases ck) {5, 6, 15} 5 23 ∧ Source ck (bases ck) {1, 7, 15} 1 25 :=
  ⟨ck_mk (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel),
    ck_mk (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)⟩

/-- An instance of `forced` and of `not_both_zero` with 17 bases. -/
theorem ck_forced : (bases ck).card = 17 ∧ (∀ c, Colours (orthGraph ck) ((bases ck).erase {5, 6, 15}) c → 23 ∈ c) ∧
    ∀ c, Colours (orthGraph ck) (((bases ck).erase {5, 6, 15}).erase {1, 7, 15}) c → 23 ∈ c ∨ 25 ∈ c := by
  have hL := listed_of ck_isKS
  obtain ⟨s, s'⟩ := ck_source
  refine ⟨ClosedNeighbourhood.Examples.bases_card, fun c hc => forced hL s (by convert hc),
    fun c hc => not_both_zero hL s s' (by decide) (fun k => ?_) (by convert hc)⟩
  have : (nb 5).testBit 1 = true := orth_nb.1 k.2
  exact absurd this (by decide +kernel)

/-- **"All neighbours of a target are private" is false for 17 bases.** -/
theorem eleven_needed_private : ∃ w, (orthGraph ck).Adj 23 w ∧ mult (bases ck) w = 2 := by
  refine ⟨9, ck_adj (by decide +kernel) (by decide), ?_⟩
  have : (sets.filter fun t => (9 : Fin 31) ∈ t).card = 2 := by decide +kernel
  unfold mult; rw [bases_eq]; convert this

/-- **"Targets of sources in different bases have no common neighbour" is false for 17 bases**, also for private targets. -/
theorem eleven_needed_disjoint : ({5, 6, 15} : Finset (Fin 31)) ≠ {1, 7, 15} ∧ mult (bases ck) 23 = 1 ∧ mult (bases ck) 25 = 1 ∧
    (orthGraph ck).Adj 23 27 ∧ (orthGraph ck).Adj 25 27 := by
  have h1 : (sets.filter fun t => (23 : Fin 31) ∈ t).card = 1 := by decide +kernel
  have h2 : (sets.filter fun t => (25 : Fin 31) ∈ t).card = 1 := by decide +kernel
  refine ⟨by decide, ?_, ?_, ck_adj (by decide +kernel) (by decide), ck_adj (by decide +kernel) (by decide)⟩
  · unfold mult; rw [bases_eq]; convert h1
  · unfold mult; rw [bases_eq]; convert h2

/-- **"No colouring" is needed**: with the one base `{5, 6, 15}` as list, 5 is a source, but deleting the base forces nothing. -/
theorem uncolourable_needed : Source ck {{5, 6, 15}} {5, 6, 15} 5 23 ∧
    ∃ c, Colours (orthGraph ck) (({{5, 6, 15}} : Finset (Finset (Fin 31))).erase {5, 6, 15}) c ∧ 23 ∉ c := by
  have s := ck_source.1
  exact ⟨⟨by simp, s.mem, fun t ht _ => by simpa using ht, s.adj, s.out, s.near⟩, ∅, ⟨by simp, by simp⟩, by simp⟩

end SeparatedTargets.Examples
