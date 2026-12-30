import Interval.Cos

/-!
# Five untouched bases (`A/ten/NINE/PROOF.md`, Lemmas 0, 6, 7)

The four bases of Lemma 6 come from `twoPlaneRule` (the frame lemma of `lean-rules`) for the frame
`p`, `q`, third direction.  "Residue of `a`" is the direction `p × a`.  Lemma 0 is not needed in angles:
only that the three directions `p × a` of an untouched base are neither equal nor orthogonal.

The same statement for graphs is `TriangleRules.rule1'` in `lean-rules/Bridge/Rules.lean`, proved there
from `Ring.rule_one_prime`; nothing of it is used here.
-/

open scoped InnerProductSpace

namespace Interval

open TriangleRules

theorem inner_cross_cross (p a b : E) :
    ⟪cross p a, cross p b⟫_ℝ = ⟪p, p⟫_ℝ * ⟪a, b⟫_ℝ - ⟪a, p⟫_ℝ * ⟪b, p⟫_ℝ := by
  simp only [inner_eq, cross0, cross1, cross2]; ring

/-- `p`, `a`, `b` in one plane and `c` orthogonal to `a` and `b`, which are not parallel: `c ⊥ p`. -/
theorem orth_of_coplanar {p a b c : E} (hp : p ≠ 0) (hb : b ≠ 0) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0)
    {t : ℝ} (h : cross p b = t • cross p a) : ⟪c, p⟫_ℝ = 0 := by
  -- `p × (b - t a) = 0`
  have h0 : cross p (b - t • a) = 0 := by
    ext i
    have := congrArg (fun v : E => v i) h
    fin_cases i <;>
      simp only [cross0, cross1, cross2, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at this ⊢ <;> linarith
  obtain ⟨r, hr⟩ := parallel_of_cross hp h0
  have r0 : r ≠ 0 := by
    rintro rfl
    have e : ⟪b, b - t • a⟫_ℝ = 0 := by rw [hr]; simp
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm a b, ab, mul_zero, sub_zero] at e
    exact hb (inner_self_eq_zero.1 e)
  have e : ⟪c, b - t • a⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm b c, real_inner_comm a c, ac, bc]
    ring
  rw [hr, real_inner_smul_right] at e
  exact (mul_eq_zero.1 e).resolve_left r0

theorem residueCount : ResidueCount := by
  classical
  intro V x T p q hT hU hp hq pq hno
  refine le_trans (Nat.add_le_add_left (twoPlaneRule x T p q hT hU hp hq pq hno) _) ?_
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun t ht => ?_
    simp only [Finset.mem_union, Finset.mem_filter] at ht ⊢
    rcases ht with ht | ht
    · exact ⟨ht.1, ht.2.1⟩
    · exact ⟨ht.1, fun v hv => (ht.2 v hv).1⟩
  · rw [Finset.disjoint_left]
    intro t ht ht'
    simp only [Finset.mem_filter] at ht ht'
    obtain ⟨-, -, v, hv, h | ⟨r, s, h⟩⟩ := ht
    · exact (ht'.2 v hv).2.1 h
    · exact (ht'.2 v hv).2.2 r s h

theorem fiveVectors : FiveVectors := by
  classical
  intro V x T p hT hU hp h2
  set A : Finset (Finset V) := {t ∈ T | ∃ v ∈ t, ∃ r : ℝ, x v = r • p} with hA
  -- an untouched triple
  obtain ⟨t0, ht0⟩ : ({t ∈ T | ∀ v ∈ t, ⟪x v, p⟫_ℝ ≠ 0} : Finset (Finset V)).Nonempty := by
    rw [← Finset.card_pos]
    have := planeRule x T p hT hU hp
    refine lt_of_lt_of_le (by norm_num) (this.trans (le_of_eq (by congr)))
  obtain ⟨t0T, t0p⟩ := Finset.mem_filter.1 ht0
  obtain ⟨c3, n0, o0⟩ := hT t0 t0T
  -- the directions `p × a` are not 0: the other two members would be orthogonal to `p`
  have hq : ∀ v ∈ t0, cross p (x v) ≠ 0 := by
    intro v hv h0
    obtain ⟨r, hr⟩ := parallel_of_cross hp h0
    obtain ⟨w, hw, wv, -⟩ := exists_third c3 v v
    apply t0p w hw
    have := o0 w hw v hv wv
    rw [hr, real_inner_smul_right] at this
    refine (mul_eq_zero.1 this).resolve_left ?_
    rintro rfl
    exact n0 v hv (by rw [hr, zero_smul])
  -- one member of `t0` has a residue that is not that of a mate
  obtain ⟨v, hv, hno⟩ : ∃ v ∈ t0, ¬∃ t ∈ T, (∃ u ∈ t, ∃ r : ℝ, x u = r • p) ∧
      ∃ w ∈ t, ∃ r : ℝ, x w = r • cross p (x v) := by
    by_contra hcon
    push Not at hcon
    choose! f hf using hcon
    have maps : ∀ v ∈ t0, f v ∈ A := fun v hv =>
      Finset.mem_filter.2 ⟨(hf v hv).1, (hf v hv).2.1⟩
    obtain ⟨a, ha, b, hb, hab, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by omega : A.card < t0.card) maps
    obtain ⟨fT, -, m, hm, r, hr⟩ := hf a ha
    obtain ⟨-, -, m', hm', r', hr'⟩ := hf b hb
    rw [← e] at hm'
    obtain ⟨-, fn, fo⟩ := hT _ fT
    have r0 : r ≠ 0 := by rintro rfl; exact fn m hm (by rw [hr, zero_smul])
    have r0' : r' ≠ 0 := by rintro rfl; exact fn m' hm' (by rw [hr', zero_smul])
    by_cases hmm : m = m'
    · -- the same residue
      subst hmm
      obtain ⟨c, hc, ca, cb⟩ := exists_third c3 a b
      refine t0p c hc (orth_of_coplanar (t := r'⁻¹ * r) hp (n0 b hb)
        (o0 a ha b hb hab) (o0 a ha c hc ca.symm) (o0 b hb c hc cb.symm) ?_)
      rw [mul_smul, ← hr, hr', smul_smul, inv_mul_cancel₀ r0', one_smul]
    · -- residues at a right angle
      have o := fo m hm m' hm' hmm
      rw [hr, hr', real_inner_smul_left, real_inner_smul_right, inner_cross_cross,
        o0 a ha b hb hab] at o
      have := (mul_eq_zero.1 ((mul_eq_zero.1 o).resolve_left r0)).resolve_left r0'
      rw [mul_zero, zero_sub, neg_eq_zero] at this
      exact (mul_eq_zero.1 this).elim (t0p a ha) (t0p b hb)
  have h := residueCount x T p (cross p (x v)) hT hU hp (hq v hv) (inner_cross_left _ _) hno
  refine le_trans ?_ (h.trans (le_of_eq (by congr)))
  rw [add_comm]
  refine Nat.add_le_add_left (Finset.card_pos.2 ⟨t0, ?_⟩) 4
  exact Finset.mem_filter.2 ⟨t0T, t0p, v, hv, Or.inl (inner_cross_right _ _)⟩

open Classical in
/-- For a graph: `x` embeds `G` (orthogonal pairs may be left out), `T` its triangles. -/
theorem fiveGraph {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E) (hx : IsEmbedding G x)
    (hU : GraphUncolourable G (G.cliqueFinset 3)) (v : V)
    (h2 : {t ∈ G.cliqueFinset 3 | v ∈ t}.card ≤ 2) :
    5 ≤ {t ∈ G.cliqueFinset 3 | v ∉ t ∧ ∀ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0}.card := by
  classical
  have h := fiveVectors x (G.cliqueFinset 3) (x v) (realizes_triangles hx) (hU.vector hx) (hx.ne_zero v) ?_
  · refine h.trans (Finset.card_le_card fun t ht => ?_)
    simp only [Finset.mem_filter] at ht ⊢
    refine ⟨ht.1, fun hv => ?_, fun u hu => by rw [real_inner_comm]; exact ht.2 u hu⟩
    have ht1 := SimpleGraph.mem_cliqueFinset_iff.1 ht.1
    obtain ⟨w, hw, wv, -⟩ := exists_third ht1.card_eq v v
    exact ht.2 w hw (hx.orth _ _ (ht1.isClique hw hv wv))
  · refine le_trans (Finset.card_le_card fun t ht => ?_) h2
    simp only [Finset.mem_filter] at ht ⊢
    obtain ⟨h1, u, hu, r, hr⟩ := ht
    refine ⟨h1, ?_⟩
    by_cases e : v = u
    · rw [e]; exact hu
    · exact absurd hr (hx.not_parallel v u e r)

theorem fiveUntouched : FiveUntouched := by
  classical
  intro V _ x hx v h2
  have h := fiveGraph (orthGraph x) x hx.embedding hx.uncol v h2
  refine h.trans (Finset.card_le_card fun t ht => ?_)
  simp only [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, ht.2.1, fun u hu ha => ht.2.2 u hu ha.2⟩

end Interval
