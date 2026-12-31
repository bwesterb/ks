import TenAway.Statement
import FlatTwelve.General
import TwentyFiveExtra.Main
import SavingsProof.General
import IntegralTurns.Main

/-!
# Every ray misses ten bases, at most thirty rays (math-model 056ay): the theorems

* `flat_thirty`: section 1 and 2, no ray in three bases at 30 rays;  `rule_of_ten`: the theorem;  `six_ordinary`: its consequence;
* `twenty_seven_listed`: 056w from 056r and its own two cases;
* `twentySeven`: the hypothesis `IntegralTurns.TwentySeven` of the libraries `IntegralTurns` and `FourTrees`.
-/

open Classical TriangleRules
open TwoThreefold (bases mul Twelve mem_bases)

namespace TenAway

variable {V : Type} [Fintype V] {x : V → E}

/-! ### 1. The last case -/

/-- **Sections 1 and 2**: 30 rays, twelve bases, no ray can be left out: every ray is in one or two bases, six in two. -/
theorem flat_thirty (Q : FourCalculations) (A : FlatTwelve.Earlier) (h : Twelve x) (hn : Fintype.card V = 30) :
    (∀ v, mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2) ∧ (Finset.univ.filter fun v => mul (orthGraph x) v = 2).card = 6 := by
  have := FlatTwelve.flat_general A h (by omega) fun H b hH hb => by
    rw [hn]; exact Q H b (by omega) hb
  exact ⟨this.1, by omega⟩

theorem six_ordinary (Q : FourCalculations) (A : FlatTwelve.Earlier) : SixOrdinary := by
  intro V _ x h hn
  obtain ⟨h1, h2⟩ := flat_thirty Q A h hn
  refine ⟨h1, h2, ?_⟩
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (fun v => mul (orthGraph x) v = 2)
  have e : (Finset.univ.filter fun v => ¬mul (orthGraph x) v = 2) = Finset.univ.filter fun v => mul (orthGraph x) v = 1 := by
    ext v; have := h1 v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [e, h2, Finset.card_univ, hn] at this
  omega

theorem mul_eq {W : Type} [Fintype W] (G : SimpleGraph W) (v : W) : mul G v = ((bases G).filter fun t => v ∈ t).card := rfl

/-- The bases of a part of the rays, as bases of the family; `mul` can only drop. -/
theorem part_bases (hx : IsKS x) (S : Finset V) :
    (bases (orthGraph fun v : {v // v ∈ S} => x v)).map (Finset.mapEmbedding (Function.Embedding.subtype (· ∈ S))).toEmbedding ⊆ bases (orthGraph x) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
  rw [(SixUntouched.part_rays ⟨hx.ne_zero, hx.not_parallel⟩ (· ∈ S)).2] at hs
  refine SixUntouched.lift_bases.1 ?_
  convert hs

/-- **The multiplicity bound**: `r(v) + 10 ≤ T`. -/
theorem mul_add_ten (A : Assumed) (hx : IsKS x) (hn : Fintype.card V ≤ 30) (v : V) : mul (orthGraph x) v + 10 ≤ (bases (orthGraph x)).card := by
  by_cases h : (bases (orthGraph x)).card = 12 ∧ Fintype.card V = 30
  swap; · exact A.last x hx hn h v
  -- pass to a part from which no ray can be left out; by 056x it keeps all twelve bases
  obtain ⟨S, hS⟩ := TwoRings.exists_critical_sub hx
  have c : Fintype.card {v // v ∈ S} ≤ 30 := (Fintype.card_subtype_le _).trans hn
  have sub := part_bases hx S
  have h12 := A.twelve _ hS.ks c
  have e := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_map, h.1]; exact h12)
  have cb : (bases (orthGraph fun v : {v // v ∈ S} => x v)).card = 12 := by rw [← h.1, ← e, Finset.card_map]
  by_cases hv : v ∈ S
  · have m : mul (orthGraph x) v = mul (orthGraph fun v : {v // v ∈ S} => x v) ⟨v, hv⟩ := by
      rw [mul_eq, mul_eq, ← e, Finset.filter_map, Finset.card_map]
      congr 1; ext t
      simp only [Finset.mem_filter, Function.comp_apply, and_congr_right_iff]
      intro _
      simp [Finset.mapEmbedding_apply, hv]
    rw [m, h.1]
    by_cases hc : Fintype.card {v // v ∈ S} = 30
    · have := (flat_thirty A.four A.earlier ⟨hS.ks, hS.needed, c, cb⟩ hc).1 ⟨v, hv⟩
      omega
    · have := A.last _ hS.ks c (fun k => hc k.2) ⟨v, hv⟩
      omega
  · have : mul (orthGraph x) v = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t ht k => ?_)
      rw [← e] at ht
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 ht
      obtain ⟨u, -, hu⟩ := Finset.mem_map.1 k
      exact hv (hu ▸ u.2)
    omega

/-- **The theorem of 056ay: every ray misses at least ten bases.** -/
theorem rule_of_ten (A : Assumed) : RuleOfTen := by
  intro V _ x hx hn v
  have h1 := mul_add_ten A hx hn v
  have h2 := Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) (fun t => v ∈ t)
  change mul (orthGraph x) v + _ = _ at h2
  omega

/-! ### 2. Twenty-seven right angles outside the bases -/

/-- 056r at 30 rays, from its two estimates that are not proved in Lean. -/
theorem thirty (N : Estimates) : BlockedCandidates.Thirty :=
  SavingsProof.rays_30_any TwentyFiveExtra.paired_marks N.turn N.winners BlockedCandidates.j_text

/-- **The theorem of 056w**, from 056r and its own two cases. -/
theorem twenty_seven_listed (N : Estimates) (C : TwoCases) : TwentySevenListed := by
  intro V _ x G T L
  have e : 27 ≤ FlatBudget.numExtra G T := by
    rcases thirty N x G T L.emb L.tri L.flat L.unc L.crit L.twelve L.rays with h | ⟨h, k | k⟩
    exacts [h, absurd k (C x G T L h).1, absurd k (C x G T L h).2]
  have := TwentyFiveExtra.all_right L.emb L.tri
  rw [L.twelve] at this
  exact ⟨e, by omega⟩

/-- A family without a colouring, with all its bases as the list. -/
theorem listed_of (h : Twelve x) (hn : Fintype.card V = 30) (h2 : ∀ v, mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2) :
    Listed x (orthGraph x) (bases (orthGraph x)) where
  emb := ⟨h.ks.ne_zero, h.ks.not_parallel, fun _ _ k => k.2⟩
  tri t ht := SixUntouched.mem_clique.1 ht
  flat v := by
    have := h2 v
    change mul (orthGraph x) v ≤ 2
    omega
  unc := TwoThreefold.unc h.ks
  crit v _ := by
    obtain ⟨c, -, h1, h3⟩ := h.critical v
    exact ⟨c, fun a ha b hb _ _ => h1 a ha b hb, fun t ht hv => h3 t (SimpleGraph.mem_cliqueFinset_iff.2 (SixUntouched.mem_clique.1 ht)) hv⟩
  twelve := h.twelve
  rays := by
    rw [← hn, ← Finset.card_univ]
    congr 1
    refine Finset.eq_univ_of_forall fun v => ?_
    have : 0 < mul (orthGraph x) v := by have := h2 v; omega
    obtain ⟨t, ht⟩ := Finset.card_pos.1 this
    exact Finset.mem_biUnion.2 ⟨t, (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩

/-- `E` for all bases is the number of right angles in no base. -/
theorem numExtra_eq (hc : ∀ v, 1 ≤ mul (orthGraph x) v) : FlatBudget.numExtra (orthGraph x) (bases (orthGraph x)) = IntegralTurns.numExtra x := by
  have e : FlatBudget.extraGraph (orthGraph x) (bases (orthGraph x)) = ThreeLoose.extraGraph (orthGraph x) := by
    have cov : ∀ v, NoFourfold.Covered (bases (orthGraph x)) v := fun v => by
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (hc v)
      exact ⟨t, (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩
    ext v w
    constructor
    · rintro ⟨⟨a, k⟩, -, -⟩
      refine ⟨a, fun ⟨z, h1, h2⟩ => ?_⟩
      exact k {v, w, z} (SixUntouched.mem_clique.2 (SimpleGraph.is3Clique_iff.2 ⟨v, w, z, a, h1, h2, rfl⟩)) (by simp) (by simp)
    · rintro ⟨a, k⟩
      refine ⟨⟨a, fun t ht hv hw => k ?_⟩, cov v, cov w⟩
      obtain ⟨z, hz, zv, zw⟩ := TwoThreefold.third ht v w
      have cl := (mem_bases.1 ht).1
      exact ⟨z, cl v hv z hz zv.symm, cl w hw z hz zw.symm⟩
  unfold FlatBudget.numExtra IntegralTurns.numExtra ThreeLoose.numExtra
  congr! 1
  ext p; simp [e]

/-- **30 rays, twelve bases, no ray can be left out: at least 27 right angles outside the bases, and at least 63 in all.** -/
theorem twenty_seven (Q : FourCalculations) (A : FlatTwelve.Earlier) (N : Estimates) (C : TwoCases) (h : Twelve x) (hn : Fintype.card V = 30) :
    27 ≤ IntegralTurns.numExtra x ∧ 63 ≤ (orthGraph x).edgeFinset.card := by
  obtain ⟨h2, -⟩ := flat_thirty Q A h hn
  obtain ⟨a, b⟩ := twenty_seven_listed N C x _ _ (listed_of h hn h2)
  rw [numExtra_eq fun v => by have := h2 v; omega] at a
  exact ⟨a, b.trans (Finset.card_le_card (Finset.filter_subset _ _))⟩

/-- **The hypothesis `TwentySeven` of `IntegralTurns` and `FourTrees`, exactly as it stands there.**  057zl and 056x are not needed for it. -/
theorem twentySeven (Q : FourCalculations) (A : FlatTwelve.Earlier) (N : Estimates) (C : TwoCases) : IntegralTurns.TwentySeven := by
  intro V _ x hx hc hn hT
  refine (twenty_seven Q A N C ⟨hx, hc, hn.le, ?_⟩ hn).1
  rw [IntegralTurns.numBases_eq] at hT
  unfold bases
  convert hT

end TenAway
