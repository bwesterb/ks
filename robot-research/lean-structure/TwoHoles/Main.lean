import TwoHoles.Eleven
import TwoHoles.Twelve
import TwoHoles.Trees
import TwoHoles.NoFive

/-!
# Main theorems (math-model 052d and 052e)
-/

open Classical TriangleRules OddHoles

namespace TwoHoles
variable {V : Type} [Fintype V] {c : Fin 5 → V} {x : V → E}

lemma decide_few (h : IsKS x) (hT : (bases (orthGraph x)).card ≤ 30) : HolesDecide (orthGraph x) := decide_small (ks_rays h) (.inr (.inl hT))

/-- **052d, section 3, without any further hypothesis.**  A finite Kochen-Specker system with exactly eleven bases, any number of rays: for every
pentagon there is another odd hole without a common ray. -/
theorem eleven_bases (h : IsKS x) (h11 : (bases (orthGraph x)).card = 11) (hc : Ring (orthGraph x) c) :
    ∃ C, IsOddHole (orthGraph x) C ∧ ∀ i, c i ∉ C := by
  have := no_transversal_eleven (decide_few h (by omega)) h h11 hc
  unfold Meets at this
  push Not at this
  exact this

/-- **052d, section 4, with the integer check in the kernel.**  A Kochen-Specker system with exactly twelve bases on at least 29 rays, every ray in a base,
with a pentagon: there are two odd holes without a common ray, one of them a pentagon `c'` (perhaps not the given one).  027c is not used. -/
theorem twelve_bases (h : IsKS x) (h12 : (bases (orthGraph x)).card = 12) (hn : 29 ≤ Fintype.card V)
    (cov : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) (hc : Ring (orthGraph x) c) :
    ∃ c', Ring (orthGraph x) c' ∧ ∃ C, IsOddHole (orthGraph x) C ∧ ∀ i, c' i ∉ C := by
  have := no_all_twelve (decide_few h (by omega)) h h12 hn (fun v => covered_iff.1 (cov v)) hc
  unfold Meets at this
  push Not at this
  exact this

/-! ### 052e -/

/-- **052e, section 5**: what the checker leaves over is impossible. -/
theorem no_leftover {G : SimpleGraph V} (h4 : NoFourCycle G) (nr : ∀ c, ¬Ring G c) (hG : GraphUncolourable G (bases G))
    (hc : ReflectedRepairs.RayCritical G (bases G)) (cov : ∀ v, 1 ≤ r G v) (h12 : (bases G).card = 12) : ¬Leftover G := by
  rintro ⟨two, priv, h | h⟩
  · exact (Thin.mk ⟨h4, nr, hG, cov, two, h12⟩ priv).no29 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  · exact (Thin.mk ⟨h4, nr, hG, cov, two, h12⟩ priv).no30 (active_of h4 hG hc) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- **The second integer check holds** (as a statement about ray systems; the program run by the kernel is `Check.second`, not the program of the text). -/
theorem second_check : SecondCheck := fun x h hc cov hn h12 nr => by
  obtain ⟨c, hr⟩ := has_ring h hc cov hn h12
  exact absurd hr (nr c)

/-- **The theorem of 052e, without any further hypothesis**: a ray-critical Kochen-Specker system with exactly twelve bases on 29 or 30 rays, every ray in a
base, contains a pentagon; hence (052d) two odd holes without a common ray, one of them a pentagon. -/
theorem pentagon_of_twelve (h : IsKS x) (hc : ReflectedRepairs.RayCritical (orthGraph x) (bases (orthGraph x)))
    (cov : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) (h12 : (bases (orthGraph x)).card = 12) :
    ∃ c, Ring (orthGraph x) c ∧ ∃ C, IsOddHole (orthGraph x) C ∧ ∀ i, c i ∉ C := by
  obtain ⟨c, hr⟩ := has_ring h hc (fun v => covered_iff.1 (cov v)) hn h12
  exact twelve_bases h h12 (by omega) cov hr

end TwoHoles
