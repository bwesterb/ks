import TwoColumns.Pair
import EvenBases.Once
import IntegralRank.Components
import IntegralRank.Binary

/-!
# The theorems of 057zzbh

READ THIS.  `anyTwo`, `anyTwoBits`, `distinctLabels`, `threeLabels`, from `three_up` of `Pair.lean`.  The first proofs are those of `EqualPairs/Main.lean` with 31 for 30.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays NoSquare noSquare)
open EvenBases (mult used row)
open ParityBlocks
open EqualPairs (rowOff)

namespace TwoColumns

section
variable (I : PairInputs)
include I

theorem anyTwo : AnyTwo := fun V _ _ x T n h hT v w => by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra k
  push Not at k
  obtain ⟨t, ht⟩ := k
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have ne : (EvenBases.support c).Nonempty := ⟨t.1, (EvenBases.mem_support _ t).2 (one _ ht)⟩
  have sub : EvenBases.support c ⊆ T := fun t ht => by obtain ⟨s, -, rfl⟩ := mem_image.1 ht; exact s.2
  have l := three_up I h n (hT.sub sub) ne
  have : boundary (EvenBases.support c) ⊆ {v, w} := fun u hu => by
    by_contra m
    simp only [mem_insert, mem_singleton, not_or] at m
    have e := congrFun hc ⟨u, m⟩
    have k := EvenBases.mult_support c u
    rw [Fintype.linearCombination_apply, Finset.sum_apply] at k
    rw [Finset.sum_apply] at e
    have k : (mult (EvenBases.support c) u : ZMod 2) = 0 := k.trans e
    rw [ZMod.natCast_eq_zero_iff_even] at k
    exact Nat.not_even_iff_odd.2 (mem_boundary.1 hu) k
  have := (card_le_card this).trans card_le_two
  omega

theorem anyTwoBits : AnyTwoBits := fun V _ _ x n h c v w α β vw => by
  classical
  let A : Finset (Finset V) := univ.filter fun t => (orthGraph x).IsNClique 3 t
  have hA : Bases x A := fun t ht => (mem_filter.1 ht).2
  have ind := Fintype.linearIndependent_iff.1 (anyTwo I V x A n h hA v w)
  have li : LinearIndependent (ZMod 2) (Sum.elim (fun t : A => row t.1) ![Pi.single v (1 : ZMod 2), Pi.single w 1]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have eq : ∀ u, ∑ t : A, g (Sum.inl t) * row t.1 u + (g (Sum.inr 0) * (if u = v then 1 else 0) + g (Sum.inr 1) * (if u = w then 1 else 0)) = 0 := fun u => by
      have := congrFun hg u
      rw [Fintype.sum_sum_type] at this
      simpa [Fin.sum_univ_two, Pi.single_apply] using this
    have z := ind (fun t => g (Sum.inl t)) (by
      ext u
      have := eq u.1
      rw [ite_eq_right u.2.1, ite_eq_right u.2.2, mul_zero, mul_zero, add_zero, add_zero] at this
      rw [Finset.sum_apply]; exact this)
    have gv := eq v; have gw := eq w
    simp only [z, zero_mul, sum_const_zero, zero_add] at gv gw
    simp only [vw, vw.symm, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add] at gv gw
    rintro (t | i)
    · exact z t
    · fin_cases i
      · exact gv
      · exact gw
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Module.Basis.span li).constr (ZMod 2) (Sum.elim (fun t : A => c t.1) ![α, β]))
  have val : ∀ i, φ (Sum.elim (fun t : A => row t.1) ![Pi.single v (1 : ZMod 2), Pi.single w 1] i) = Sum.elim (fun t : A => c t.1) ![α, β] i := fun i => by
    have := LinearMap.congr_fun hφ (Module.Basis.span li i)
    rw [Module.Basis.constr_basis] at this
    rw [← this, LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply]
  refine ⟨fun u => φ (Pi.single u 1), fun t ht => ?_, by simpa using val (Sum.inr 0), by simpa using val (Sum.inr 1)⟩
  rw [← map_sum, ← show φ (row t) = c t from val (Sum.inl ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩⟩)]
  congr 1; ext u; simp [EvenBases.row, Finset.sum_apply, Pi.single_apply]

theorem triple_in {V : Type} [Fintype V] [DecidableEq V] {x : V → E} (h : IsKS x) (n : Fintype.card V ≤ 31) {T : Finset (Finset V)} (hT : Bases x T) (b : (boundary T).card = 3) {p q r : V}
    (hp : p ∈ boundary T) (hq : q ∈ boundary T) (ht : (orthGraph x).IsNClique 3 {p, q, r}) : boundary T = {p, q, r} := by
  obtain ⟨pq, pr, qr⟩ : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    have t3 := ht.card_eq
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have : ({p, q, r} : Finset V) ⊆ {q, r} := by rw [e]; simp
      have := (card_le_card this).trans card_le_two; omega
    · have : ({p, q, r} : Finset V) ⊆ {q, r} := by rw [e]; intro u; simp
      have := (card_le_card this).trans card_le_two; omega
    · have : ({p, q, r} : Finset V) ⊆ {p, r} := by rw [e]; simp
      have := (card_le_card this).trans card_le_two; omega
  obtain ⟨s, sp, sq, e⟩ : ∃ s, s ≠ p ∧ s ≠ q ∧ boundary T = {p, q, s} := by
    obtain ⟨a, c, ac, ap, cp, e⟩ := split3 b hp
    rw [e] at hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with k | k | k
    · exact absurd k.symm pq
    · exact ⟨c, cp, k ▸ ac.symm, by rw [e, k]⟩
    · exact ⟨a, ap, k ▸ ac, by rw [e, k, pair_comm]⟩
  by_contra k
  have sr : s ≠ r := fun e' => k (by rw [e, e'])
  obtain ⟨T', h1, h2⟩ := EqualPairs.boundary_toggle hT ht
  refine no_two I h n h1 ?_
  have : symmDiff (boundary T) {p, q, r} = {s, r} := by
    rw [e]; ext u
    simp only [mem_symmDiff, mem_insert, mem_singleton]
    by_cases u1 : u = p
    · subst u1; simp [sp.symm, pr]
    by_cases u2 : u = q
    · subst u2; simp [sq.symm, qr]
    by_cases u3 : u = s
    · subst u3; simp [u1, u2, sr]
    · simp [u1, u2, u3]
  rw [h2, this, card_pair sr]

/-- A boundary of three rays with a right angle is a basis, through 30 rays. -/
theorem triples {V : Type} [Fintype V] [DecidableEq V] {x : V → E} (h : IsKS x) (n : Fintype.card V ≤ 30) {T : Finset (Finset V)} (hT : Bases x T) (b : (boundary T).card = 3) {p q : V}
    (hp : p ∈ boundary T) (hq : q ∈ boundary T) (pq : (orthGraph x).Adj p q) : (orthGraph x).IsNClique 3 (boundary T) := by
  by_cases k : ∃ r, (orthGraph x).IsNClique 3 {p, q, r}
  · obtain ⟨r, hr⟩ := k
    rw [triple_in I h (by omega) hT b hp hq hr]; exact hr
  exfalso
  -- adjoin the common normal
  obtain ⟨m, m0, mp, mq⟩ := IntegralRank.normal (x p) (x q)
  let y : Option V → E := fun o => o.elim m x
  have rays := EqualPairs.ks_rays h
  have off : ∀ v : V, ∀ r : ℝ, x v ≠ r • m := fun v r e => by
    have r0 : r ≠ 0 := by rintro rfl; exact rays.1 v (by rw [e, zero_smul])
    have o : ∀ u, ⟪x u, m⟫_ℝ = 0 → (orthGraph x).Adj u v := fun u hu => by
      refine ⟨fun e' => ?_, by rw [e, real_inner_smul_right, hu, mul_zero]⟩
      subst e'
      rw [e, real_inner_smul_left] at hu
      exact m0 (inner_self_eq_zero (𝕜 := ℝ).1 ((mul_eq_zero.1 hu).resolve_left r0))
    exact k ⟨v, SimpleGraph.is3Clique_iff.2 ⟨p, q, v, pq, o p mp, o q mq, rfl⟩⟩
  have hy : IsKS y := by
    refine ⟨?_, ?_, fun c hc => ?_⟩
    · rintro (_ | v)
      exacts [m0, rays.1 v]
    · rintro (_ | v) (_ | w) vw r e
      · exact vw rfl
      · exact off w r e
      · have e : m = r • x v := e
        have r0 : r ≠ 0 := by rintro rfl; exact m0 (by rw [e, zero_smul])
        exact off v r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
      · exact rays.2 v w (fun e => vw (congrArg some e)) r e
    · obtain ⟨u, v, w, uv, uw, vw, h1⟩ := h.uncolourable (some ⁻¹' c) fun v hv w hw vw => hc _ hv _ hw fun e => vw (Option.some_injective _ e)
      exact ⟨some u, some v, some w, fun e => uv (Option.some_injective _ e), fun e => uw (Option.some_injective _ e), fun e => vw (Option.some_injective _ e), h1⟩
  have adj : ∀ v w, (orthGraph y).Adj (some v) (some w) ↔ (orthGraph x).Adj v w := fun v w => (EqualPairs.adj_comp (x := y) (Option.some_injective V) v w).symm
  let T' := T.image (Finset.image some)
  have hT' : Bases y T' := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 (hT s hs)
    exact SimpleGraph.is3Clique_iff.2 ⟨some a, some b, some c, (adj _ _).2 h1, (adj _ _).2 h2, (adj _ _).2 h3, by simp [image_insert]⟩
  have bd : boundary T' = (boundary T).image some := by
    ext o
    rcases o with _ | v
    · rw [mem_boundary]
      have : mult T' none = 0 := by
        rw [mult, card_eq_zero, filter_eq_empty_iff]
        intro t ht; obtain ⟨s, -, rfl⟩ := mem_image.1 ht; simp
      rw [this]; simp
    · rw [mem_boundary, IntegralRank.mult_image (Option.some_injective V), (Option.some_injective V).mem_finset_image, mem_boundary]
  have c3 : (orthGraph y).IsNClique 3 {some p, some q, none} := SimpleGraph.is3Clique_iff.2 ⟨some p, some q, none, (adj p q).2 pq, ⟨by simp, mp⟩, ⟨by simp, mq⟩, rfl⟩
  have := triple_in I hy (by rw [Fintype.card_option]; omega) hT' (by rw [bd, card_image_of_injective _ (Option.some_injective V)]; exact b) (by rw [bd]; exact mem_image_of_mem _ hp) (by rw [bd]; exact mem_image_of_mem _ hq) c3
  have m : (none : Option V) ∈ boundary T' := by rw [this]; simp
  rw [bd] at m; simp at m

end

section
open Classical
variable {V : Type} [Fintype V] {x : V → E}

/-- Labels of the rays `U` with sum zero: `U` is the boundary of a list of bases. -/
theorem relation (U : Finset V) : ∑ v ∈ U, SelectionCode.lam (TwoThreefold.bases (orthGraph x)) v = 0 ↔ ∃ S, Bases x S ∧ boundary S = U := by
  rw [SelectionCode.relation_iff]
  have o : ∀ (S : Finset (Finset V)) v, SelectionCode.Odds S v ↔ v ∈ boundary S := fun S v => by
    rw [mem_boundary, SelectionCode.Odds, mult]
  constructor
  · rintro ⟨S, sub, e⟩
    exact ⟨S, fun t ht => SelectionCode.tri_bases x t (sub ht), by ext v; rw [← o, e]⟩
  · rintro ⟨S, hS, e⟩
    exact ⟨S, fun t ht => SixUntouched.mem_clique.2 (hS t ht), fun v => by rw [o, e]⟩

variable (I : PairInputs)
include I

theorem relation_three (h : IsKS x) (n : Fintype.card V ≤ 31) {U : Finset V} (ne : U.Nonempty) (e : ∑ v ∈ U, SelectionCode.lam (TwoThreefold.bases (orthGraph x)) v = 0) : 3 ≤ U.card := by
  obtain ⟨S, hS, rfl⟩ := (relation U).1 e
  refine three_up I h n hS ?_
  by_contra m; rw [not_nonempty_iff_eq_empty] at m; subst m; simp [boundary, used] at ne

omit [Fintype V] in
theorem distinctLabels : DistinctLabels := fun V _ x n h => by
  refine ⟨fun v e => ?_, fun v w e => ?_⟩
  · have := relation_three I h n (singleton_nonempty v) (by rw [sum_singleton, e])
    simp at this
  · by_contra vw
    have := relation_three I h n (insert_nonempty v {w}) (by rw [sum_pair vw, e]; exact (two_smul (ZMod 2) _).symm.trans (by rw [show (2 : ZMod 2) = 0 from rfl, zero_smul]))
    rw [card_pair vw] at this; omega

omit [Fintype V] in
theorem threeLabels : ThreeLabels := fun V _ x n h p q r pq pr qr e => by
  have c3 : ({p, q, r} : Finset V).card = 3 := card_eq_three.2 ⟨p, q, r, pq, pr, qr, rfl⟩
  obtain ⟨S, hS, b⟩ := (relation (x := x) {p, q, r}).1 (by rw [sum_insert (by simp [pq, pr]), sum_pair qr, ← add_assoc]; exact e)
  have K : ∀ a ∈ ({p, q, r} : Finset V), ∀ b ∈ ({p, q, r} : Finset V), (orthGraph x).Adj a b → (orthGraph x).Adj p q ∧ (orthGraph x).Adj p r ∧ (orthGraph x).Adj q r := fun a ha c hc ac =>
    adj3 (b ▸ triples I h n hS (b ▸ c3) (b ▸ ha) (b ▸ hc) ac)
  by_cases k : (orthGraph x).Adj p q ∨ (orthGraph x).Adj p r ∨ (orthGraph x).Adj q r
  · left
    rcases k with k | k | k
    exacts [K _ (by simp) _ (by simp) k, K _ (by simp) _ (by simp) k, K _ (by simp) _ (by simp) k]
  · rw [not_or, not_or] at k; exact Or.inr k

end
end TwoColumns
