import NoSmallCompletion.Main

/-! # Nearby systems (056ao4, section 4) -/

open scoped InnerProductSpace
open TriangleRules NineTriples Filter Topology

namespace NoSmallCompletion

/-- A colouring of a list of vectors in which rays may occur more than once. -/
def Col {ι : Type} (z : ι → E) (c : Set ι) : Prop := (∀ i ∈ c, ∀ j ∈ c, ⟪z i, z j⟫_ℝ ≠ 0) ∧
  ∀ i j k, ⟪z i, z j⟫_ℝ = 0 → ⟪z i, z k⟫_ℝ = 0 → ⟪z j, z k⟫_ℝ = 0 → i ∈ c ∨ j ∈ c ∨ k ∈ c

lemma Par.rfl' (u : E) : NineTriples.Par u u := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

lemma isColouring_iff {V : Type} {x : V → E} (hx : Cutting.IsRays x) {c : Set V} : Cutting.IsColouring x Set.univ c ↔ Col x c := by
  classical
  have ne : ∀ {u v : V}, ⟪x u, x v⟫_ℝ = 0 → u ≠ v := fun h e => by rw [e] at h; exact hx.ne_zero _ (inner_self_eq_zero.1 h)
  have ad : ∀ {a b : V}, ⟪x a, x b⟫_ℝ = 0 → (TriangleRules.orthGraph x).Adj a b := fun e => by simpa [TriangleRules.orthGraph] using ⟨ne e, e⟩
  have og : ∀ {a b}, (TriangleRules.orthGraph x).Adj a b → ⟪x a, x b⟫_ℝ = 0 := fun {a b} h => (by simpa [TriangleRules.orthGraph] using h : ¬a = b ∧ ⟪x a, x b⟫_ℝ = 0).2
  constructor
  · rintro ⟨-, c1, c2⟩
    refine ⟨fun i hi j hj k => c1 i hi j hj (ne k) k, fun i j k a b d => ?_⟩
    obtain ⟨t, ⟨t1, t2⟩, -⟩ := c2 {i, j, k} (SimpleGraph.is3Clique_iff.2 ⟨i, j, k, ad a, ad b, ad d, rfl⟩) (fun _ _ => trivial)
    simp only [Finset.coe_insert, Finset.coe_singleton, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at t1
    rcases t1 with e | e | e <;> subst e <;> simp [t2]
  · rintro ⟨c1, c2⟩
    refine ⟨Set.subset_univ _, fun v hv w hw _ => c1 v hv w hw, fun t ht _ => ?_⟩
    obtain ⟨p, q, r, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    have mem : ∃ a, a ∈ ({p, q, r} : Finset V) ∧ a ∈ c := by
      rcases c2 p q r (og h1) (og h2) (og h3) with h | h | h
      exacts [⟨p, by simp, h⟩, ⟨q, by simp, h⟩, ⟨r, by simp, h⟩]
    obtain ⟨a, a1, a2⟩ := mem
    refine ⟨a, ⟨a1, a2⟩, fun b hb => ?_⟩
    by_contra n
    exact c1 b hb.2 a a2 (og (ht.isClique hb.1 a1 n))

/-- **Merge equal rays.** -/
lemma merge {ι : Type} [Fintype ι] (z : ι → E) (h : ∀ i, z i ≠ 0) :
    ∃ (V : Type) (_ : Fintype V) (x : V → E) (s : ι → V), Fintype.card V ≤ Fintype.card ι ∧ Cutting.IsRays x ∧ Function.Surjective s ∧ ∀ i, NineTriples.Par (z i) (x (s i)) := by
  classical
  let R : Setoid ι := ⟨fun i j => NineTriples.Par (z i) (z j), fun i => Par.rfl' _, fun h => h.symm, fun h h' => h.trans h'⟩
  have p : ∀ i, NineTriples.Par (z i) (z (Quotient.out (Quotient.mk R i))) := fun i => (Quotient.exact (Quotient.out_eq (Quotient.mk R i))).symm
  refine ⟨Quotient R, inferInstance, fun q => z q.out, Quotient.mk R, Fintype.card_quotient_le R, ⟨fun q => h _, fun q q' n r e => n ?_⟩, Quotient.mk_surjective, p⟩
  have r0 : r ≠ 0 := fun k => h q'.out (by rw [e, k, zero_smul])
  have : NineTriples.Par (z q'.out) (z q.out) := ⟨r, r0, e⟩
  rw [← Quotient.out_eq q, ← Quotient.out_eq q']
  exact Quotient.sound this.symm

lemma Col.pull {ι κ : Type} {z : ι → E} {x : κ → E} {c : Set κ} (h : Col x c) (s : ι → κ) (hs : ∀ i, NineTriples.Par (z i) (x (s i))) : Col z {i | s i ∈ c} :=
  ⟨fun i hi j hj e => h.1 _ hi _ hj (((hs i).orth (hs j)).1 e), fun i j k a b d => h.2 _ _ _ (((hs i).orth (hs j)).1 a) (((hs i).orth (hs k)).1 b) (((hs j).orth (hs k)).1 d)⟩

/-- The theorem for a list of at most 31 vectors with repetitions, if each ray of the placement `y` occurs. -/
lemma col_of_mem {ι : Type} [Fintype ι] (h31 : Fintype.card ι ≤ 31) (z : ι → E) (hz : ∀ i, z i ≠ 0) {y : Fin 26 → E} (hy : IsEmbedding G26 y)
    (h : ∀ a, ∃ i, NineTriples.Par (y a) (z i)) : ∃ c, Col z c := by
  obtain ⟨V, _, x, s, cV, hx, -, hs⟩ := merge z hz
  choose i hi using h
  have p : ∀ a, NineTriples.Par (y a) (x (s (i a))) := fun a => (hi a).trans (hs _)
  obtain ⟨c, hc⟩ := colourable hx (fun a => s (i a)) (fun a b e => by
    by_contra n
    have e' : s (i a) = s (i b) := e
    have q := p b; rw [← e'] at q
    obtain ⟨r, -, k⟩ := q.trans (p a).symm
    exact hy.not_parallel a b n r k) (fun a b h => ((p a).orth (p b)).1 (hy.orth a b h)) (cV.trans h31)
  exact ⟨_, ((isColouring_iff hx).1 hc).pull s hs⟩

lemma par_of_eq {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : 1 ≤ ⟪u, v⟫_ℝ ^ 2) : NineTriples.Par v u := by
  have uu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have vv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  refine ⟨⟪u, v⟫_ℝ, fun e => by rw [e] at h; norm_num at h, ?_⟩
  have : ⟪v - ⟪u, v⟫_ℝ • u, v - ⟪u, v⟫_ℝ • u⟫_ℝ ≤ 0 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, uu, vv, real_inner_comm u v]
    nlinarith
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (le_antisymm this real_inner_self_nonneg))

/-- **056ao4, section 4.**  For each placement `y` of the graph there is `ε > 0` such that every set of at most 31 rays with a ray near each of the 26 is colourable.
Near means: the squared cosine of the angle exceeds `1 - ε`, that is, the squared sine is below `ε`.  Nothing is said about right angles between the nearby rays. -/
theorem stable {y : Fin 26 → E} (hy : IsEmbedding G26 y) : ∃ ε : ℝ, 0 < ε ∧ ∀ (V : Type) [Fintype V] (x : V → E), Cutting.IsRays x → Fintype.card V ≤ 31 →
    (∀ a, ∃ v, (1 - ε) * (⟪x v, x v⟫_ℝ * ⟪y a, y a⟫_ℝ) < ⟪x v, y a⟫_ℝ ^ 2) → ∃ c, Cutting.IsColouring x Set.univ c := by
  classical
  by_contra H
  push Not at H
  let w : Fin 26 → E := fun a => ‖y a‖⁻¹ • y a
  have w1 : ∀ a, ‖w a‖ = 1 := fun a => norm_smul_inv_norm (𝕜 := ℝ) (hy.ne_zero a)
  -- counterexamples as lists of 31 unit vectors
  have key : ∀ n : ℕ, ∃ z : Fin 31 → E, (∀ i, z i ∈ Metric.sphere (0 : E) 1) ∧ (¬∃ c, Col z c) ∧ ∀ a, ∃ i, 1 - 1 / ((n : ℝ) + 1) < ⟪z i, w a⟫_ℝ ^ 2 := by
    intro n
    obtain ⟨V, _, x, hx, cV, near, bad⟩ := H (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨v0, -⟩ := near 0
    haveI : Nonempty V := ⟨v0⟩
    obtain ⟨e⟩ : Nonempty (V ↪ Fin 31) := Function.Embedding.nonempty_of_card_le (by simpa using cV)
    let s := Function.invFun e
    have hs : ∀ v, s (e v) = v := Function.leftInverse_invFun e.injective
    have nz := hx.ne_zero
    refine ⟨fun i => ‖x (s i)‖⁻¹ • x (s i), fun i => by rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm (𝕜 := ℝ) (nz _), ?_, fun a => ?_⟩
    · rintro ⟨c, hc⟩
      refine bad _ ((isColouring_iff hx).2 (hc.pull e fun v => ⟨‖x v‖, norm_ne_zero_iff.2 (nz v), ?_⟩))
      simp only [hs]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (nz v)), one_smul]
    · obtain ⟨v, hv⟩ := near a
      refine ⟨e v, ?_⟩
      have p1 := norm_pos_iff.2 (nz v); have p2 := norm_pos_iff.2 (hy.ne_zero a)
      simp only [hs, w, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hv
      have : (‖y a‖⁻¹ * (‖x v‖⁻¹ * ⟪x v, y a⟫_ℝ)) ^ 2 = ⟪x v, y a⟫_ℝ ^ 2 / (‖x v‖ ^ 2 * ‖y a‖ ^ 2) := by field_simp
      rw [this, lt_div_iff₀ (by positivity)]; exact hv
  choose z z1 z2 z3 using key
  obtain ⟨l, hl, φ, mono, lim⟩ := (isCompact_univ_pi fun _ : Fin 31 => isCompact_sphere (0 : E) 1).tendsto_subseq fun n => Set.mem_univ_pi.2 (z1 n)
  have l1 : ∀ i, ‖l i‖ = 1 := fun i => mem_sphere_zero_iff_norm.1 (Set.mem_univ_pi.1 hl i)
  have li : ∀ i, Tendsto (fun n => z (φ n) i) atTop (𝓝 (l i)) := fun i => (tendsto_pi_nhds.1 lim) i
  -- each ray of the placement is a limit
  have old : ∀ a, ∃ i, NineTriples.Par (y a) (l i) := by
    intro a
    by_contra n
    push Not at n
    have lt : ∀ i, ⟪l i, w a⟫_ℝ ^ 2 < 1 := fun i => by
      by_contra k
      refine n i (NineTriples.Par.trans ⟨‖y a‖, norm_ne_zero_iff.2 (hy.ne_zero a), ?_⟩ (par_of_eq (l1 i) (w1 a) (not_lt.1 k)))
      simp only [w]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hy.ne_zero a)), one_smul]
    have t1 : Tendsto (fun n : ℕ => 1 - 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp mono.tendsto_atTop)
    have ev : ∀ᶠ n in atTop, ∀ i, ⟪z (φ n) i, w a⟫_ℝ ^ 2 < 1 - 1 / (((φ n : ℕ) : ℝ) + 1) :=
      eventually_all.2 fun i => (((li i).inner tendsto_const_nhds).pow 2).eventually_lt t1 (lt i)
    obtain ⟨n, hn⟩ := ev.exists
    obtain ⟨i, hi⟩ := z3 (φ n) a
    exact lt_asymm hi (hn i)
  obtain ⟨c, hc⟩ := col_of_mem (by simp) l (fun i e => by have := l1 i; rw [e, norm_zero] at this; exact zero_ne_one this) hy old
  -- rays that are not orthogonal in the limit are not orthogonal late in the sequence
  have ev : ∀ᶠ n in atTop, ∀ i j, ⟪l i, l j⟫_ℝ ≠ 0 → ⟪z (φ n) i, z (φ n) j⟫_ℝ ≠ 0 :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases h : ⟪l i, l j⟫_ℝ = 0
      · exact Eventually.of_forall fun _ k => (k h).elim
      · exact (((li i).inner (li j)).eventually_ne h).mono fun _ k _ => k
  obtain ⟨n, hn⟩ := ev.exists
  have o : ∀ {i j}, ⟪z (φ n) i, z (φ n) j⟫_ℝ = 0 → ⟪l i, l j⟫_ℝ = 0 := fun {i j} h => by by_contra k; exact hn i j k h
  exact z2 (φ n) ⟨c, fun i hi j hj => hn i j (hc.1 i hi j hj), fun i j k a b d => hc.2 i j k (o a) (o b) (o d)⟩

end NoSmallCompletion
