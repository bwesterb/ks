import StrongLinks.Count

/-!
# 056bp25 to 056bp29: main theorems

READ THIS.  Nothing is assumed in `extend_five`, `clash_five` (056bp26, section 1, with 057n, section 1), `some_colour` (056bp25, section 1), `restore`, `two_fail`, `three_right_angles` (056bp28), `placed`,
`rigid`, `atMostFive`, `fifty` (056bp29, sections 4 and 5).
From named computer results: `fourMore`, `fiveMore`, `twoWithPole`, their consequences for lists of bases, `twoMarks`, `eightBases`, `nineBases`.
-/

open scoped InnerProductSpace
open TriangleRules Finset SevenAndThree

namespace StrongLinks

variable {V : Type} {x : V → E}

/-! ### A complete seven -/

/-- **056bp26**: five more bases. -/
theorem fiveMore (H : OnePattern) (C : SphereSeven) : MoreBases 5 := fun V x e hx he N hN bN => by
  obtain ⟨σ, τ, s⟩ := H V x e hx he
  have ex := exactly_full hx (he.permute σ τ) s
  obtain ⟨c, S, h1, h2, h3⟩ := five_more hx ex fits_full C hN bN
  exact ⟨S, (colours_full hx ex h1 h2 h3).permute⟩

/-- **056bp25**: four more bases, by its own search. -/
theorem fourMore (H : OnePattern) (L : LowSearch) : MoreBases 4 := fun V x e hx he N hN bN => by
  obtain ⟨σ, τ, s⟩ := H V x e hx he
  have ex := exactly_full hx (he.permute σ τ) s
  obtain ⟨c, S, h1, h2, h3⟩ := four_more L hx ex hN bN
  exact ⟨S, (colours_full hx ex h1 h2 h3).permute⟩

/-- **056bp28**: two more bases and any ray at one. -/
theorem twoWithPole (H : OnePattern) (L : NoCover) : TwoWithPole := fun V x e hx he v N hN bN => by
  obtain ⟨σ, τ, s⟩ := H V x e hx he
  have ex := exactly_full hx (he.permute σ τ) s
  obtain ⟨c, S, h1, hv, h2, h3⟩ := pole_more L hx ex v hN bN
  exact ⟨S, (colours_full hx ex h1 h2 h3).permute, hv⟩

theorem SevenContacts.inj {e : Fin 7 → Fin 3 → V} (he : SevenContacts x e) (i : Fin 7) : Function.Injective (e i) := fun _ _ k => (he.disjoint _ _ _ _ k).2

theorem SevenContacts.different {e : Fin 7 → Fin 3 → V} (he : SevenContacts x e) : Function.Injective (setOf e) := fun i j k => by
  have : e i 0 ∈ setOf e j := k ▸ mem_setOf.2 ⟨0, rfl⟩
  obtain ⟨b, hb⟩ := mem_setOf.1 this
  exact (he.disjoint _ _ _ _ hb).1.symm

/-- A colouring hits each of the seven bases. -/
theorem hits_seven (hx : RealRays x) {e : Fin 7 → Fin 3 → V} (he : SevenContacts x e) {N : Finset (Finset V)} {S : Set V} (h : Colours x e N S) (i : Fin 7) : ∃ v ∈ setOf e i, v ∈ S := by
  rcases h.triangle i i i 0 1 2 (adj_of hx (he.base i 0 1 (by decide))) (adj_of hx (he.base i 0 2 (by decide))) (adj_of hx (he.base i 1 2 (by decide))) with k | k | k
  exacts [⟨_, mem_setOf.2 ⟨0, rfl⟩, k⟩, ⟨_, mem_setOf.2 ⟨1, rfl⟩, k⟩, ⟨_, mem_setOf.2 ⟨2, rfl⟩, k⟩]

/-- The bases of a list other than the seven. -/
theorem rest_card {T : Finset (Finset V)} {f : Fin 7 → Finset V} (inj : Function.Injective f) (mem : ∀ i, f i ∈ T) {m : ℕ} (h : T.card ≤ m + 7) [DecidableEq (Finset V)] : (T \ univ.image f).card ≤ m := by
  have sub : univ.image f ⊆ T := fun B hB => by obtain ⟨i, -, rfl⟩ := mem_image.1 hB; exact mem i
  rw [card_sdiff_of_subset sub, card_image_of_injective _ inj, card_univ, Fintype.card_fin]; omega

/-- **Listed bases**: `k` more bases give the range `k + 7`. -/
theorem listed {k : ℕ} (M : MoreBases k) : ListedBound (k + 7) := fun V x T hx hT c un ⟨e, he, mem⟩ => by
  classical
  obtain ⟨S, h⟩ := M V x e hx he (T \ univ.image (setOf e)) (rest_card (SevenContacts.different he) mem c) fun B hB => hT B (mem_sdiff.1 hB).1
  obtain ⟨B, hB, no⟩ := un S h.independent
  by_cases o : B ∈ univ.image (setOf e)
  · obtain ⟨i, -, rfl⟩ := mem_image.1 o
    obtain ⟨v, hv, vS⟩ := hits_seven hx he h i
    exact no v hv vS
  · obtain ⟨v, hv, vS⟩ := h.new B (mem_sdiff.2 ⟨hB, o⟩); exact no v hv vS

/-- The orthogonal triples that are not on the 21 rays: all but at least eleven. -/
theorem outer_card (H : OnePattern) [Fintype V] (hx : RealRays x) {e : Fin 7 → Fin 3 → V} (he : SevenContacts x e) {k : ℕ} (c : (EndPrices.bases (orthGraph x)).card ≤ k + 11) :
    ∃ N : Finset (Finset V), N.card ≤ k ∧ (∀ B ∈ N, (orthGraph x).IsNClique 3 B) ∧ ∀ B, (orthGraph x).IsNClique 3 B → B ∈ N ∨ ∀ v ∈ B, ∃ i a, e i a = v := by
  classical
  obtain ⟨σ, τ, s⟩ := H V x e hx he
  obtain ⟨X, Y, Z, t, C, h⟩ := config_shown hx (he.permute σ τ) s
  set e' : Fin 7 → Fin 3 → V := fun i a => e (σ i) (τ i a)
  have mem : ∀ T, T ∈ EndPrices.bases (orthGraph x) ↔ (orthGraph x).IsNClique 3 T := fun T => by unfold EndPrices.bases; exact SimpleGraph.mem_cliqueFinset_iff
  let old := eleven.image fun T => T.image (rayOf e')
  have c11 : old.card = 11 := by rw [card_image_of_injective _ (image_injective h.injective), eleven_ok.1]
  have sub : old ⊆ EndPrices.bases (orthGraph x) := fun T hT => by
    obtain ⟨T', h', rfl⟩ := mem_image.1 hT
    obtain ⟨c, k⟩ := eleven_ok.2 T' h'
    rw [mem]
    refine ⟨fun v hv w hw vw => ?_, by rw [card_image_of_injective _ h.injective, c]⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv; obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
    exact (h.adj i j).2 (k i hi j hj fun e => vw (by rw [e]))
  refine ⟨EndPrices.bases (orthGraph x) \ old, by rw [card_sdiff_of_subset sub, c11]; omega, fun B hB => (mem B).1 (mem_sdiff.1 hB).1, fun B hB => ?_⟩
  by_cases o : B ∈ old
  · obtain ⟨T', h', rfl⟩ := mem_image.1 o
    refine Or.inr fun v hv => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv; exact ⟨_, _, rfl⟩
  · exact Or.inl (mem_sdiff.2 ⟨(mem B).2 hB, o⟩)

/-- A colouring that also hits the outer triples hits all of them. -/
theorem hits_all {e : Fin 7 → Fin 3 → V} {N : Finset (Finset V)} (out : ∀ B, (orthGraph x).IsNClique 3 B → B ∈ N ∨ ∀ v ∈ B, ∃ i a, e i a = v) {S : Set V} (h : Colours x e N S) {B : Finset V}
    (hB : (orthGraph x).IsNClique 3 B) : ∃ v ∈ B, v ∈ S := by
  classical
  rcases out B hB with k | k
  · exact h.new B k
  · obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := SimpleGraph.is3Clique_iff.1 hB
    obtain ⟨i, a, rfl⟩ := k u (by simp); obtain ⟨j, b, rfl⟩ := k v (by simp); obtain ⟨l, c, rfl⟩ := k w (by simp)
    rcases h.triangle i j l a b c uv uw vw with q | q | q
    exacts [⟨_, by simp, q⟩, ⟨_, by simp, q⟩, ⟨_, by simp, q⟩]

/-- **All orthogonal triples counted**: `k` more bases give the range `k + 11`. -/
theorem geometric (H : OnePattern) {k : ℕ} (M : MoreBases k) : GeometricBound (k + 11) := fun V _ x ks c ⟨e, he⟩ => by
  classical
  have hx : RealRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  obtain ⟨N, cN, bN, out⟩ := outer_card H hx he c
  obtain ⟨S, h⟩ := M V x e hx he N cN bN
  obtain ⟨u, v, w, uv, uw, vw, a1, a2, a3, nu, nv, nw⟩ := ks.uncolourable S fun v hv w hw ne z => h.independent v hv w hw ⟨ne, z⟩
  obtain ⟨z, hz, zS⟩ := hits_all out h (B := {u, v, w}) (SimpleGraph.is3Clique_iff.2 ⟨u, v, w, ⟨uv, a1⟩, ⟨uw, a2⟩, ⟨vw, a3⟩, rfl⟩)
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  exacts [nu zS, nv zS, nw zS]

/-- **056bp25, consequences**: at most 15 orthogonal triples, or at most 11 listed bases. -/
theorem ranges25 (H : OnePattern) (L : LowSearch) : GeometricBound 15 ∧ ListedBound 11 := ⟨geometric H (fourMore H L), listed (fourMore H L)⟩

/-- **056bp26, consequences**: at most 16 orthogonal triples, or at most 12 listed bases. -/
theorem ranges26 (H : OnePattern) (C : SphereSeven) : GeometricBound 16 ∧ ListedBound 12 := ⟨geometric H (fiveMore H C), listed (fiveMore H C)⟩

/-- **056bp28, nine listed bases.** -/
theorem nineListed (H : OnePattern) (L : NoCover) : NineListed := fun V x T e hx hT c he mem v => by
  classical
  obtain ⟨S, h, hv⟩ := twoWithPole H L V x e hx he v (T \ univ.image (setOf e)) (rest_card (SevenContacts.different he) mem c) fun B hB => hT B (mem_sdiff.1 hB).1
  refine ⟨S, hv, h.independent, fun B hB => ?_⟩
  by_cases o : B ∈ univ.image (setOf e)
  · obtain ⟨i, -, rfl⟩ := mem_image.1 o; exact hits_seven hx he h i
  · exact h.new B (mem_sdiff.2 ⟨hB, o⟩)

/-- **056bp28, thirteen bases**: both values. -/
theorem bothValues (H : OnePattern) (L : NoCover) : BothValues := fun V _ x e hx he c B hB v hv value => by
  classical
  have mem : ∀ T, T ∈ EndPrices.bases (orthGraph x) ↔ (orthGraph x).IsNClique 3 T := fun T => by unfold EndPrices.bases; exact SimpleGraph.mem_cliqueFinset_iff
  obtain ⟨N, cN, bN, out⟩ := outer_card H hx he (k := 2) c
  have get : ∀ w, ∃ S : Set V, w ∈ S ∧ Independent (orthGraph x) S ∧ ∀ B ∈ EndPrices.bases (orthGraph x), ∃ w ∈ B, w ∈ S := fun w => by
    obtain ⟨S, h, hw⟩ := twoWithPole H L V x e hx he w N cN bN
    exact ⟨S, hw, h.independent, fun B hB => hits_all out h ((mem B).1 hB)⟩
  by_cases p : value
  · obtain ⟨S, h1, h2⟩ := get v
    exact ⟨S, ⟨fun _ => p, fun _ => h1⟩, h2⟩
  · -- a mate of `v` at one
    obtain ⟨w, hw, wv⟩ := exists_mem_ne (by rw [((mem B).1 hB).card_eq]; norm_num) v
    obtain ⟨S, h1, h2⟩ := get w
    exact ⟨S, ⟨fun h => absurd (((mem B).1 hB).isClique hw hv wv) (h2.1 w h1 v h), fun h => absurd h p⟩, h2⟩

/-! ### One missing contact -/

/-- **056bp27**: at least two marked pairs. -/
theorem twoMarks (T2 : TwoTables) (C : SphereMissing) (S1 : SharingCase) : TwoMarks := fun V x T e h => by
  classical
  by_contra lt
  obtain ⟨i, j, ij, ns, m⟩ := S1 V x T e h (by omega)
  have m1 := pr_marks ij m
  have c1 : (marks x e).card = 1 := le_antisymm (by omega) (card_pos.2 ⟨_, m1⟩)
  -- no two of the seven share a ray
  have no : ∀ k l, k ≠ l → ¬Share e k l := fun k l kl s => by
    have q := card_le_one.1 c1.le _ m1 _ (pr_marks kl (Or.inl s))
    unfold pr at q
    split_ifs at q <;> simp only [Prod.mk.injEq] at q <;> obtain ⟨rfl, rfl⟩ := q
    · exact ns s
    · exact ns s.symm
    · exact ns s.symm
    · exact ns s
  have base : ∀ i a b, a ≠ b → ⟪x (e i a), x (e i b)⟫_ℝ = 0 := fun i a b ab =>
    ((h.bases _ (h.mem i)).isClique (mem_coe.2 (mem_setOf.2 ⟨a, rfl⟩)) (mem_coe.2 (mem_setOf.2 ⟨b, rfl⟩)) ((h.inj i).ne ab)).2
  obtain ⟨σ, τ, p, ex⟩ := T2 V x e h.rays base (fun i j a b q => by
    by_cases ij : i = j
    · subst ij; exact ⟨rfl, h.inj i q⟩
    · exact absurd ⟨a, b, q⟩ (no i j ij)) h.flat c1
  obtain ⟨c, S, h1, h2, h3⟩ := five_more h.rays ex (fits_missing p) (C p) (rest_card h.different h.mem h.card) fun B hB => h.bases B (mem_sdiff.1 hB).1
  obtain ⟨B, hB, none⟩ := h.uncol S h2
  by_cases o : B ∈ univ.image (setOf e)
  · obtain ⟨i, -, rfl⟩ := mem_image.1 o
    exact none (e i (τ (σ.symm i) (missingPal p c (σ.symm i)))) (mem_setOf.2 ⟨_, rfl⟩) (h1 ⟨σ.symm i, by simp⟩)
  · obtain ⟨v, hv, vS⟩ := h3 B (mem_sdiff.2 ⟨hB, o⟩); exact none v hv vS

/-! ### 056bp28, section 3: two inequalities -/

/-- **Inequality (1) of 056bp28**: unit vectors `a, b, c`, each at a right angle to another ray of one orthonormal base. -/
theorem three_right_angles (f : OrthonormalBasis (Fin 3) ℝ E) {a b c : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h0 : ⟪f 0, a⟫_ℝ = 0) (h1 : ⟪f 1, b⟫_ℝ = 0) (h2 : ⟪f 2, c⟫_ℝ = 0) :
    ⟪a, b⟫_ℝ ^ 2 + ⟪b, c⟫_ℝ ^ 2 + ⟪a, c⟫_ℝ ^ 2 + 2 * |⟪a, b⟫_ℝ| * |⟪b, c⟫_ℝ| * |⟪a, c⟫_ℝ| ≤ 1 := by
  have par : ∀ v w : E, ⟪v, w⟫_ℝ = ⟪f 0, v⟫_ℝ * ⟪f 0, w⟫_ℝ + ⟪f 1, v⟫_ℝ * ⟪f 1, w⟫_ℝ + ⟪f 2, v⟫_ℝ * ⟪f 2, w⟫_ℝ := fun v w => by
    rw [← f.sum_inner_mul_inner v w, Fin.sum_univ_three]
    simp only [real_inner_comm]
  have na := real_inner_self_eq_norm_sq a; have nb := real_inner_self_eq_norm_sq b; have nc := real_inner_self_eq_norm_sq c
  rw [par, ha, h0] at na; rw [par, hb, h1] at nb; rw [par, hc, h2] at nc
  rw [par a b, par b c, par a c, h0, h1, h2]
  generalize ⟪f 1, a⟫_ℝ = u at *; generalize ⟪f 2, a⟫_ℝ = v at *; generalize ⟪f 0, b⟫_ℝ = w at *; generalize ⟪f 2, b⟫_ℝ = s at *; generalize ⟪f 0, c⟫_ℝ = y at *; generalize ⟪f 1, c⟫_ℝ = z at *
  simp only [zero_mul, mul_zero, zero_add, add_zero, one_pow] at *
  have e : 1 - (v * s) ^ 2 - (w * y) ^ 2 - (u * z) ^ 2 = (u * s * y) ^ 2 + (v * w * z) ^ 2 := by
    have hu : u ^ 2 = 1 - v ^ 2 := by linarith
    have hw : w ^ 2 = 1 - s ^ 2 := by linarith
    have hy : y ^ 2 = 1 - z ^ 2 := by linarith
    simp only [mul_pow, hu, hw, hy]; ring
  have k := sq_nonneg (|u * s * y| - |v * w * z|)
  rw [sub_sq, sq_abs, sq_abs] at k
  have m : |u * s * y| * |v * w * z| = |v * s| * |w * y| * |u * z| := by simp only [abs_mul]; ring
  nlinarith

/-- **The two flexible triples of 056bp28**: `w` is at a right angle to one ray of a base, `v` to another, `f 0` is the third; if `(v·w)² > 1/2` then `(v·f 0)² > 1/2`; so two such rays `f 0` of two bases are not at
a right angle. -/
theorem half_projection (f : OrthonormalBasis (Fin 3) ℝ E) {v w : E} (hw : ‖w‖ = 1) (h1 : ⟪f 1, w⟫_ℝ = 0) (h2 : ⟪f 2, v⟫_ℝ = 0) (big : 1 / 2 < ⟪v, w⟫_ℝ ^ 2) : 1 / 2 < ⟪v, f 0⟫_ℝ ^ 2 := by
  have e : ⟪v, w⟫_ℝ = ⟪v, f 0⟫_ℝ * ⟪f 0, w⟫_ℝ := by
    rw [← f.sum_inner_mul_inner v w, Fin.sum_univ_three, h1, real_inner_comm (f 2) v, h2]; ring
  have le : ⟪f 0, w⟫_ℝ ^ 2 ≤ 1 := by
    have := abs_real_inner_le_norm (f 0) w
    rw [f.norm_eq_one, hw, one_mul] at this
    exact (sq_le_one_iff_abs_le_one _).2 this
  rw [e, mul_pow] at big
  nlinarith [sq_nonneg ⟪v, f 0⟫_ℝ]

/-- Two unit vectors on which a unit vector `v` has squared projection above one half are not at a right angle. -/
theorem not_both_half {v a b : E} (hv : ‖v‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h1 : 1 / 2 < ⟪v, a⟫_ℝ ^ 2) (h2 : 1 / 2 < ⟪v, b⟫_ℝ ^ 2) : ⟪a, b⟫_ℝ ≠ 0 := fun ab => by
  have n := real_inner_self_nonneg (x := v - ⟪v, a⟫_ℝ • a - ⟪v, b⟫_ℝ • b)
  have aa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have bb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have vv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have va : ⟪a, v⟫_ℝ = ⟪v, a⟫_ℝ := real_inner_comm _ _
  have vb : ⟪b, v⟫_ℝ = ⟪v, b⟫_ℝ := real_inner_comm _ _
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, aa, bb, vv, ab, ba, va, vb] at n
  nlinarith

/-! ### 056bp29, section 4 -/

/-- **Exactly 50 right angles** in each pattern. -/
theorem fifty (hx : RealRays x) {e : Fin 8 → Fin 3 → V} {m : Fin 2} (ex : Exactly x e (pattern m)) [DecidablePred fun p : Fin 24 × Fin 24 => p.1 < p.2 ∧ ⟪ray x e p.1, ray x e p.2⟫_ℝ = 0] :
    (univ.filter fun p : Fin 24 × Fin 24 => p.1 < p.2 ∧ ⟪ray x e p.1, ray x e p.2⟫_ℝ = 0).card = 50 := by
  have c : ∀ m, (univ.filter fun p : Fin 24 × Fin 24 => p.1 < p.2 ∧ edge8 (pattern m) p.1 p.2 = true).card = 50 := by decide +kernel
  rw [← c m]; congr 1; ext p; simp only [mem_filter, mem_univ, true_and, ray_edge hx ex]

/-- **Three transverse triples** in each pattern. -/
theorem three_triples (m : Fin 2) : (univ.filter fun p : Fin 8 × Fin 8 × Fin 8 => p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ pattern m p.1 p.2.1 ≠ none ∧ pattern m p.1 p.2.1 = pattern m p.1 p.2.2 ∧
    pattern m p.2.1 p.1 = pattern m p.2.1 p.2.2 ∧ pattern m p.2.2 p.1 = pattern m p.2.2 p.2.1).card = 3 := by revert m; decide +kernel

/-- **The side sentence of lines 32 to 34 is false for pattern A**: the slot 2 of the base 4 has no contact (it is the only such slot in the two patterns). -/
theorem unused_slot : ∀ (m : Fin 2) (i : Fin 8) (a : Fin 3), (∀ j, pattern m i j ≠ some a) ↔ m = 0 ∧ i = 4 ∧ a = 2 := by decide +kernel

/-- The orthonormal basis of the axes. -/
theorem Placed.basis {e : Fin 8 → Fin 3 → V} {m : Fin 2} {X : Fin 3 → E} {C : ℝ} (h : Placed m x e X C) : ∃ B : OrthonormalBasis (Fin 3) ℝ E, ∀ i, X i = √(C * metric m i) • B i := by
  have mp : ∀ m i, 0 < metric m i := by decide
  have pos : ∀ i, 0 < C * (metric m i : ℝ) := fun i => mul_pos h.pos (by exact_mod_cast mp m i)
  have s : ∀ i, √(C * metric m i) ≠ 0 := fun i => (Real.sqrt_pos.2 (pos i)).ne'
  have on : Orthonormal ℝ fun i => (√(C * metric m i))⁻¹ • X i := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [real_inner_smul_left, real_inner_smul_right, h.axes]
    split_ifs with ij
    · subst ij
      have := Real.mul_self_sqrt (pos i).le
      field_simp; rw [pow_two, this, div_self (pos i).ne']
    · ring
  refine ⟨OrthonormalBasis.mk on ?_, fun i => by rw [OrthonormalBasis.coe_mk, smul_inv_smul₀ (s i)]⟩
  exact (on.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge

/-- **Rigidity**: two sets of rays with the same pattern are images of each other under an orthogonal map. -/
theorem rigid {V' : Type} {x' : V' → E} (hx : RealRays x) (hx' : RealRays x') {e : Fin 8 → Fin 3 → V} {e' : Fin 8 → Fin 3 → V'} {m : Fin 2} (ex : Exactly x e (pattern m)) (ex' : Exactly x' e' (pattern m)) :
    ∃ L : E ≃ₗᵢ[ℝ] E, ∀ i a, ∃ r : ℝ, r ≠ 0 ∧ L (x (e i a)) = r • x' (e' i a) := by
  obtain ⟨X, C, h⟩ := placed hx ex
  obtain ⟨X', C', h'⟩ := placed hx' ex'
  obtain ⟨B, hB⟩ := h.basis
  obtain ⟨B', hB'⟩ := h'.basis
  have pC := Real.sqrt_pos.2 h.pos; have pC' := Real.sqrt_pos.2 h'.pos
  refine ⟨B.equiv B' (Equiv.refl _), fun i a => ?_⟩
  obtain ⟨r, r0, k⟩ := h.ray i a
  obtain ⟨r', r0', k'⟩ := h'.ray i a
  refine ⟨r * (√C / √C') * r'⁻¹, mul_ne_zero (mul_ne_zero r0 (div_pos pC pC').ne') (inv_ne_zero r0'), ?_⟩
  rw [k, k', smul_smul, inv_mul_cancel_right₀ r0', map_smul, map_sum, mul_smul, smul_sum (r := √C / √C')]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, hB, hB', map_smul, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, Real.sqrt_mul h.pos.le, Real.sqrt_mul h'.pos.le, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

end StrongLinks
