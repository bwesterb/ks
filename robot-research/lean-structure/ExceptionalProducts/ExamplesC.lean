import ExceptionalProducts.Examples
import ExceptionalProducts.Incidence
/-!
# Controls for 050c

* `ck_meets_c`: the 31 rays of Conway and Kochen in the standard frame satisfy all hypotheses, every ray is needed, and there is no exceptional right
  angle: 30 cannot be replaced by 31 in `two_exceptions` (that is why `outside_nonempty` has a second case).
* `needed_needed`: the same rays with the superfluous ray `(3, 5, 11)`: all hypotheses but "every ray is needed"; one component, no exceptional right angle:
  inequality (2) is false.
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

theorem ck_same : ck = Exchange.Examples.ck := by
  funext v
  have e : ∀ v i, zf v i = ck31 v i := by decide +kernel
  apply co_eq std; ext i
  have h1 : co std (ck v) i = ck31 v i := co_ckRays std v i
  have h2 : co std (Exchange.Examples.ck v) i = ck31 v i := by unfold co; rw [std_inner, ck_apply, e]
  rw [h1, h2]

theorem needed_of {V : Type} [Fintype V] {G : SimpleGraph V} {q : V} (c : Set V) (qc : q ∉ c) (h1 : ∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w)
    (h2 : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → q ≠ u → q ≠ v → q ≠ w → u ∈ c ∨ v ∈ c ∨ w ∈ c) : Needed G q := by
  classical
  refine ⟨c, qc, h1, fun t ht nq => ?_⟩
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at nq
  rcases h2 u v w uv uw vw nq.1 nq.2.1 nq.2.2 with h | h | h
  · exact ⟨u, by simp, h⟩
  · exact ⟨v, by simp, h⟩
  · exact ⟨w, by simp, h⟩

/-- Every ray of the 31 is needed. -/
theorem ck_needed : ∀ q, Needed (orthGraph ck) q := by
  intro q
  have ex : ∀ q : Fin 31, ∃ e ∈ ckEdges, e.1 = q.val ∨ e.2.1 = q.val := by
    have : ∀ q : Fin 31, ckEdges.any (fun e => e.1 == q.val || e.2.1 == q.val) = true := by decide +kernel
    intro q
    obtain ⟨e, h1, h2⟩ := List.any_eq_true.1 (this q)
    exact ⟨e, h1, by simpa using h2⟩
  obtain ⟨⟨a, c, m⟩, he, hq⟩ := ex q
  obtain ⟨m1, m2⟩ := masks_ok _ he
  have oz : ∀ {k l : Fin 31}, ⟪ck k, ck l⟫_ℝ = 0 → ckd k l = 0 := fun h => by rw [ck_inner] at h; exact_mod_cast h
  have pair : ∀ k l : Fin 31, k < l → m.testBit k = true → m.testBit l = true → ckd k l = 0 → k ≠ q → l ≠ q → False := by
    intro k l lt hk hl h nk nl
    obtain ⟨m', h'⟩ := edges_all k l lt h
    obtain ⟨e1, e2⟩ := m1 _ h' hk hl
    rcases hq with hq | hq
    · exact nk (Fin.ext (e1.trans hq))
    · exact nl (Fin.ext (e2.trans hq))
  refine needed_of {k | m.testBit k = true ∧ k ≠ q} (fun h => h.2 rfl) ?_ ?_
  · rintro k ⟨hk, nk⟩ l ⟨hl, nl⟩ ⟨ne, o⟩
    have o := oz o
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact pair k l lt hk hl o nk nl
    · exact pair l k lt hl hk (by rw [ckd_comm]; exact o) nl nk
  · rintro u v w ⟨uv, o1⟩ ⟨uw, o2⟩ ⟨vw, o3⟩ qu qv qw
    set c := {k : Fin 31 | m.testBit k = true ∧ k ≠ q}
    have key : ∀ k l r : Fin 31, k < l → l < r → k ≠ q → l ≠ q → r ≠ q → ckd k l = 0 → ckd k r = 0 → ckd l r = 0 →
        k ∈ c ∨ l ∈ c ∨ r ∈ c := by
      intro k l r kl lr hk hl hr o1 o2 o3
      rcases m2 _ (bases_all k l r kl lr o1 o2 o3) with h | h | h | ⟨h1, h2⟩
      · exact .inl ⟨h, hk⟩
      · exact .inr (.inl ⟨h, hl⟩)
      · exact .inr (.inr ⟨h, hr⟩)
      · exfalso
        rcases hq with hq | hq
        · rcases h1 with e | e | e
          · exact hk (Fin.ext (e.symm.trans hq))
          · exact hl (Fin.ext (e.symm.trans hq))
          · exact hr (Fin.ext (e.symm.trans hq))
        · rcases h2 with e | e | e
          · exact hk (Fin.ext (e.symm.trans hq))
          · exact hl (Fin.ext (e.symm.trans hq))
          · exact hr (Fin.ext (e.symm.trans hq))
    have o1 := oz o1; have o2 := oz o2; have o3 := oz o3
    have c1 := (ckd_comm v u).trans o1; have c2 := (ckd_comm w u).trans o2; have c3 := (ckd_comm w v).trans o3
    have mu := Ne.symm qu; have mv := Ne.symm qv; have mw := Ne.symm qw
    rcases lt_or_gt_of_ne uv with a | a <;> rcases lt_or_gt_of_ne uw with b | b <;> rcases lt_or_gt_of_ne vw with d | d
    · have := key u v w a d mu mv mw o1 o2 o3; tauto
    · have := key u w v b d mu mw mv o2 o1 c3; tauto
    · exact absurd (a.trans d) (not_lt.2 b.le)
    · have := key w u v b a mw mu mv c2 c3 o1; tauto
    · have := key v u w a b mv mu mw c1 o3 o2; tauto
    · exact absurd (b.trans d) (not_lt.2 a.le)
    · have := key v w u d b mv mw mu o3 c1 c2; tauto
    · have := key w v u d a mw mv mu c3 c2 c1; tauto

theorem ck_equal : TwoEqual std ck := by rw [ck_same]; exact ck_twoEqual

theorem ck_actual : ActualBasis std ck := by
  have k : ∀ i : Fin 3, ∃ v : Fin 31, ∀ j, ck31 v j = if j = i then 1 else 0 := by decide +kernel
  intro i
  obtain ⟨v, hv⟩ := k i
  refine ⟨v, 1, one_ne_zero, co_eq std (funext fun j => ?_)⟩
  have h1 : co std (ck v) j = ck31 v j := co_ckRays std v j
  rw [h1, hv, one_smul]; unfold co; rw [std.inner_eq_ite]; push_cast; rfl

/-- **The hypotheses are met, with 31 rays**, and there is no exceptional right angle. -/
theorem ck_meets_c : IsKS ck ∧ (∀ q, Needed (orthGraph ck) q) ∧ ActualBasis std ck ∧ EqualInBases std ck ∧ excEdges std ck = ∅ ∧
    ∀ v, Standard std (ck v) := by
  have he : EqualInBases std ck := fun v w _ hv hw h _ _ => ck_equal v w hv hw h
  have ee : excEdges std ck = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨v, w, -, h⟩; exact h.2.2.2 (ck_equal v w h.1 h.2.1 h.2.2.1)
  refine ⟨ck_ks std, ck_needed, ck_actual, he, ee, fun v => ?_⟩
  by_contra q
  have := components_lt (x := ck) std (ck_ks std) ck_needed he ⟨v, q⟩
  rw [ee, Set.ncard_empty] at this; omega

/-- `3/5` is not a power of `√2`. -/
theorem three_fifth (m : ℤ) : |(3 : ℝ)| / |5| ≠ 2 ^ ((m : ℝ) / 2) := by
  intro h
  have h2 : (9 / 25 : ℝ) = 2 ^ m := by
    have := congrArg (· ^ 2) h
    beta_reduce at this
    rw [← Real.rpow_natCast (2 ^ ((m : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)] at this
    rw [← Real.rpow_intCast, show (m : ℝ) = (m : ℝ) / 2 * ((2 : ℕ) : ℝ) by push_cast; ring, ← this]
    rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
  by_cases q : -1 ≤ m
  · have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) q
    rw [← h2] at this; norm_num at this
  · have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show m ≤ -2 by omega)
    rw [← h2] at this; norm_num at this

/-- **"Every ray is needed" cannot be left out** in inequality (2). -/
theorem needed_needed : IsKS ckPlus ∧ ActualBasis std ckPlus ∧ EqualInBases std ckPlus ∧
    ∃ W : Set (Comp std ckPlus), W.Nonempty ∧ ¬W.ncard + 1 ≤ {e ∈ excEdges std ckPlus | Touches std ckPlus W e}.ncard := by
  have no : ∀ k, 3 * ck31 k 0 + 5 * ck31 k 1 + 11 * ck31 k 2 ≠ 0 := by decide +kernel
  have cs : ∀ k i, co std (ckPlus (some k)) i = ck31 k i := fun k i => co_ckRays std k i
  have o1 : ∀ k, ⟪ckPlus none, ckPlus (some k)⟫_ℝ ≠ 0 := by
    intro k h
    rw [orth_iff std] at h; unfold dot at h; rw [co_plus, co_plus, co_plus, cs, cs, cs] at h
    apply no k; simp at h
    have h : ((3 * ck31 k 0 + 5 * ck31 k 1 + 11 * ck31 k 2 : ℤ) : ℝ) = 0 := by push_cast; exact h
    exact_mod_cast h
  have K := stiff_needed.1
  have all : ∀ v w, Interior std (ckPlus v) → Interior std (ckPlus w) → ⟪ckPlus v, ckPlus w⟫_ℝ = 0 → EqualPair std (ckPlus v) (ckPlus w) := by
    rintro (_ | k) (_ | l) hv hw h
    · exact absurd rfl (ne_of_orth K.ne_zero h)
    · exact absurd h (o1 l)
    · exact absurd (by rw [real_inner_comm]; exact h) (o1 k)
    · exact ck_equal k l hv hw h
  have ns : ¬Standard std (ckPlus none) := by
    intro h
    obtain ⟨m, hm⟩ := h 0 1 (by rw [co_plus]; norm_num) (by rw [co_plus]; norm_num)
    rw [co_plus, co_plus] at hm
    exact three_fifth m (by simpa using hm)
  refine ⟨K, fun i => ?_, fun v w _ hv hw h _ _ => all v w hv hw h, {(outGraph std ckPlus).connectedComponentMk ⟨none, ns⟩}, Set.singleton_nonempty _, ?_⟩
  · obtain ⟨v, h⟩ := ck_actual i; exact ⟨some v, h⟩
  · have : {e ∈ excEdges std ckPlus | Touches std ckPlus {(outGraph std ckPlus).connectedComponentMk ⟨none, ns⟩} e} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨v, w, -, h⟩, -⟩; exact h.2.2.2 (all v w h.1 h.2.1 h.2.2.1)
    rw [this, Set.ncard_empty]; omega

end ExceptionalProducts
