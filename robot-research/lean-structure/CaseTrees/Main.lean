import CaseTrees.Statement
import CaseTrees.Eights
import CaseTrees.EightAAll
import CaseTrees.EightBAll

/-! # The extreme eights in at most 29 rays

READ THIS.  `eight_colourable` and `no_extreme_eight`: nothing is assumed.  `at_most_25`: from the two named computer results of 056bp29 (`EighthFour`, `EightSearch`: eight bases with 26 contacts are A or B).
The proof is a list of 2721 (A) and 3109 (B) lemmas about at most five further rays, each checked by the kernel with the lemmas before it (`EightACert…`, `EightBCert…`; `checks_good`). -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks

namespace CaseTrees

/-- **24 rays of pattern A or B and at most five more are colourable.** -/
theorem eight_colourable : EightColourable 29 := fun V _ x e m hx ex c => by
  suffices ∃ S : V → Prop, (∀ u v, S u → S v → ¬⟪x u, x v⟫_ℝ = 0) ∧ ∀ u v w, ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → S u ∨ S v ∨ S w by
    obtain ⟨S, h1, h2⟩ := this; exact ⟨{v | S v}, fun u hu v hv => h1 u v hu hv, h2⟩
  obtain ⟨X, C, p⟩ := placed hx ex
  match m, ex, p with
  | 0, ex, p => exact (patternA.frame tablesA (by decide) hx ex p).colouring tablesA EightA.all (by decide) EightA.no_rays.1 EightA.no_rays.2 c
  | 1, ex, p => exact (patternB.frame tablesB (by decide) hx ex p).colouring tablesB EightB.all (by decide) EightB.no_rays.1 EightB.no_rays.2 c

theorem not_ks {V : Type} {x : V → E} (ks : IsKS x) : ¬Colourable x := fun ⟨S, h1, h2⟩ => by
  obtain ⟨p, q, r, -, -, -, o1, o2, o3, n1, n2, n3⟩ := ks.uncolourable S fun a ha b hb _ => h1 a ha b hb
  rcases h2 p q r o1 o2 o3 with k | k | k; exacts [n1 k, n2 k, n3 k]

/-- **No Kochen-Specker set of at most 29 rays contains pattern A or B.** -/
theorem no_extreme_eight : NoExtremeEight 29 := fun V _ x ks c ⟨e, m, ex⟩ => not_ks ks (eight_colourable V x e m ⟨ks.ne_zero, ks.not_parallel⟩ ex c)

/-- **At most 25 contacts on eight bases** of a Kochen-Specker set with at most 29 rays, with the two computer results of 056bp29. -/
theorem at_most_25 (H1 : EighthFour) (H2 : EightSearch) : AtMost25 29 := fun V _ x ks c e h => by
  have b := eightBases H1 H2 V x e h
  by_contra lt
  obtain ⟨-, m, σ, τ, ex⟩ := b.2.2 (by have := b.1; have := b.2.1; omega)
  exact no_extreme_eight V x ks c ⟨_, m, ex⟩

end CaseTrees
