import EqualPairs.Extend
import EqualPairs.Shape
import EvenBases.Once
import IntegralRank.Components
import IntegralRank.Binary

/-!
# Two columns (057zzbf, the theorem and section 5)

READ THIS.  `three_up`: through 30 rays every nonempty list of bases has at least three rays in its boundary.  From it `twoColumns`, `twoBits`, `kernelSeparates`; then `triples`, and `covers28` for 31 rays.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays NoSquare noSquare)
open EvenBases (mult used row)
open ParityBlocks

namespace EqualPairs

section
variable {V : Type} [DecidableEq V] {x : V → E}

theorem ks_rays (h : IsKS x) : RealRays x := ⟨h.ne_zero, h.not_parallel⟩

theorem ks_none (h : IsKS x) : ¬(colourings x).Nonempty := fun ⟨S, hS⟩ => by
  obtain ⟨h1, h2⟩ := col_iff.1 hS
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable (S : Set V) fun v hv w hw vw o => h1 v hv w hw ⟨vw, o⟩
  rcases h2 u v w ⟨uv, o1⟩ ⟨uw, o2⟩ ⟨vw, o3⟩ with k | k | k
  exacts [n1 k, n2 k, n3 k]

theorem ks_uncol (h : IsKS x) {T : Finset (Finset V)} (all : ∀ t, (orthGraph x).IsNClique 3 t → t ∈ T) : IntegralRank.Uncolourable x T := fun c hc => by
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable c fun v hv w hw vw o => hc v hv w hw ⟨vw, o⟩
  refine ⟨{u, v, w}, all _ (SimpleGraph.is3Clique_iff.2 ⟨u, v, w, ⟨uv, o1⟩, ⟨uw, o2⟩, ⟨vw, o3⟩, rfl⟩), fun a ha => ?_⟩
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> assumption

/-- **No boundary is empty** (057zzaq, for any sublist of the bases of an uncolourable system). -/
theorem no_zero [Fintype V] (full : IntegralRank.FullBinary) (h : IsKS x) (n : Fintype.card V ≤ 31) {T : Finset (Finset V)} (hT : Bases x T) (ne : T.Nonempty) : boundary T ≠ ∅ := fun e => by
  classical
  let A : Finset (Finset V) := univ.filter fun t => (orthGraph x).IsNClique 3 t
  have ind := full V x A n (ks_rays h) (fun t ht => (mem_filter.1 ht).2) (ks_uncol h fun t ht => mem_filter.2 ⟨mem_univ _, ht⟩)
  obtain ⟨t, ht⟩ := ne
  have sub : T ⊆ A := fun t ht => mem_filter.2 ⟨mem_univ _, hT t ht⟩
  have := ind (fun t => if t ∈ T then 1 else 0) (fun v => ?_) t (sub ht)
  · simp [ht] at this
  · have ev : Even (mult T v) := by
      rw [← Nat.not_odd_iff_even, ← mem_boundary, e]; exact notMem_empty v
    rw [ModularRank.rel, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : ((A.filter fun t => v ∈ t).filter fun t => t ∈ T) = T.filter fun t => v ∈ t := by
      ext s; simp only [mem_filter (p := fun t => v ∈ t), mem_filter (p := fun t => t ∈ T)]; exact ⟨fun k => ⟨k.2, k.1.2⟩, fun k => ⟨⟨sub k.1, k.2⟩, k.1⟩⟩
    rw [this]; exact (ZMod.natCast_eq_zero_iff_even).2 ev

/-- A list in the family that is rigid is a copy. -/
theorem copy_of {i : Fin 8} {f : Fin 25 → V} (h : ListIn (config i) x f) : Copy (config i) x f := ⟨h.1, eightRigid i _ h.2⟩

/-- Adding a member to a list, or taking it away, changes the boundary at its rays. -/
theorem boundary_toggle {T : Finset (Finset V)} (hT : Bases x T) {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) : ∃ T', Bases x T' ∧ boundary T' = symmDiff (boundary T) t := by
  by_cases h : t ∈ T
  · exact ⟨T.erase t, fun s hs => hT s (mem_of_mem_erase hs), boundary_erase h⟩
  · refine ⟨insert t T, fun s hs => ?_, ?_⟩
    · rcases mem_insert.1 hs with rfl | hs
      exacts [ht, hT s hs]
    · have := boundary_erase (mem_insert_self t T)
      rw [erase_insert h] at this
      rw [this, symmDiff_assoc, symmDiff_self]; exact (symmDiff_bot _).symm

end

section
variable (cb : ComponentBound)
include cb

/-- **No boundary has two rays**, through 30 rays. -/
theorem no_two (lp : LargePairs) {V : Type} [Fintype V] [DecidableEq V] {x : V → E} (h : IsKS x) (n : Fintype.card V ≤ 30) {T : Finset (Finset V)} (hT : Bases x T) : (boundary T).card ≠ 2 := fun b => by
  obtain ⟨i, f, k⟩ := lp V x T h n hT b
  exact ks_none h (sixMore cb V x (ks_rays h) (by omega) ⟨i, f, copy_of k⟩)

theorem covers28 (fp : FirstPairs) : Covers28 := fun V _ _ x T n h hT b => by
  by_contra k
  obtain ⟨i, f, k⟩ := fp V x T (ks_rays h) (by omega) hT b
  exact ks_none h (sixMore cb V x (ks_rays h) n ⟨i, f, copy_of k⟩)

theorem three_up (full : IntegralRank.FullBinary) (ns : NoSingleton) (lp : LargePairs) {V : Type} [Fintype V] [DecidableEq V] {x : V → E} (h : IsKS x) (n : Fintype.card V ≤ 30) {T : Finset (Finset V)} (hT : Bases x T) (ne : T.Nonempty) :
    3 ≤ (boundary T).card := by
  have a := no_zero full h (by omega) hT ne
  have b := ns V x T h (by omega) hT
  have c := no_two cb lp h n hT
  have := card_pos.2 (nonempty_iff_ne_empty.2 a)
  omega

theorem twoColumns (full : IntegralRank.FullBinary) (ns : NoSingleton) (lp : LargePairs) : TwoColumns := fun V _ _ x T n h hT v w => by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra k
  push Not at k
  obtain ⟨t, ht⟩ := k
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have ne : (EvenBases.support c).Nonempty := ⟨t.1, (EvenBases.mem_support _ t).2 (one _ ht)⟩
  have sub : EvenBases.support c ⊆ T := fun t ht => by obtain ⟨s, -, rfl⟩ := mem_image.1 ht; exact s.2
  have l := three_up cb full ns lp h n (hT.sub sub) ne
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

/-- The rows of all bases and two unit rows are independent; so everything can be prescribed. -/
theorem twoBits (full : IntegralRank.FullBinary) (ns : NoSingleton) (lp : LargePairs) : TwoBits := fun V _ _ x n h c v w α β vw => by
  classical
  let A : Finset (Finset V) := univ.filter fun t => (orthGraph x).IsNClique 3 t
  have hA : Bases x A := fun t ht => (mem_filter.1 ht).2
  have ind := Fintype.linearIndependent_iff.1 (twoColumns cb full ns lp V x A n h hA v w)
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

theorem kernelSeparates (full : IntegralRank.FullBinary) (ns : NoSingleton) (lp : LargePairs) : KernelSeparates := fun V _ _ x n h v w vw => by
  obtain ⟨g, a, b, c⟩ := twoBits cb full ns lp V x n h (fun _ => 0) v w 1 0 vw
  exact ⟨⟨g, a, by rw [b]; decide⟩, g, a, by rw [b, c]; decide⟩

/-- The case of a right angle with its third ray in the system. -/
theorem triple_in (lp : LargePairs) {V : Type} [Fintype V] [DecidableEq V] {x : V → E} (h : IsKS x) (n : Fintype.card V ≤ 30) {T : Finset (Finset V)} (hT : Bases x T) (b : (boundary T).card = 3) {p q r : V}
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
  obtain ⟨T', h1, h2⟩ := boundary_toggle hT ht
  refine no_two cb lp h n h1 ?_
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

theorem triples (lp : LargePairs) : Triples := fun V _ _ x T p q h hT b hp hq pq n => by
  by_cases k : ∃ r, (orthGraph x).IsNClique 3 {p, q, r}
  · obtain ⟨r, hr⟩ := k
    rw [triple_in cb lp h (by omega) hT b hp hq hr]; exact hr
  have n : Fintype.card V ≤ 29 := n.resolve_right fun m => k m.2
  exfalso
  -- adjoin the common normal
  obtain ⟨m, m0, mp, mq⟩ := IntegralRank.normal (x p) (x q)
  let y : Option V → E := fun o => o.elim m x
  have rays := ks_rays h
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
  have adj : ∀ v w, (orthGraph y).Adj (some v) (some w) ↔ (orthGraph x).Adj v w := fun v w => (adj_comp (x := y) (Option.some_injective V) v w).symm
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
  have := triple_in cb lp hy (by rw [Fintype.card_option]; omega) hT' (by rw [bd, card_image_of_injective _ (Option.some_injective V)]; exact b) (by rw [bd]; exact mem_image_of_mem _ hp) (by rw [bd]; exact mem_image_of_mem _ hq) c3
  have m : (none : Option V) ∈ boundary T' := by rw [this]; simp
  rw [bd] at m; simp at m

end
end EqualPairs
