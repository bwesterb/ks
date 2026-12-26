import TriangleRules.Rules
import RuleB.Base

/-! Rule B, from the base lemma. -/

open scoped InnerProductSpace

namespace TriangleRules

section
variable {V : Type} {G : SimpleGraph V} {x : V → E}

/-- A vertex whose vector is orthogonal to neither of two joined vertices is neither of them
and is joined to neither. -/
theorem far_of (hx : IsEmbedding G x) {q r v : V} (hqr : G.Adj q r)
    (h1 : ⟪x v, x q⟫_ℝ ≠ 0) (h2 : ⟪x v, x r⟫_ℝ ≠ 0) :
    v ≠ q ∧ v ≠ r ∧ ¬G.Adj q v ∧ ¬G.Adj r v := by
  refine ⟨?_, ?_, fun h => h1 ?_, fun h => h2 ?_⟩
  · rintro rfl; exact h2 (hx.orth _ _ hqr)
  · rintro rfl; exact h1 (by rw [real_inner_comm]; exact hx.orth _ _ hqr)
  · rw [real_inner_comm]; exact hx.orth _ _ h
  · rw [real_inner_comm]; exact hx.orth _ _ h

/-- A triple of kind (ii) at an axis where the graph is full passes through a vertex of `U`. -/
theorem side_of_kind2 (hx : IsEmbedding G x) {T : Finset (Finset V)}
    (hc : ∀ t ∈ T, G.IsNClique 3 t) {p q r : V} (hpq : G.Adj p q) (hqr : G.Adj q r)
    (hF : FullAt G x p) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) {s : ℝ}
    (h : Kind2 x T (α • x p) (β • x q) (γ • x r) s) :
    ∃ u ∈ side G p q r, 0 < s * tp x u q r := by
  obtain ⟨t, ht, u, hu, h1, h2, h3⟩ := h
  simp only [OffPlanes, real_inner_smul_right] at h1 h2 h3
  have up : ⟪x u, x p⟫_ℝ = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hα.ne'
    · exact h
  have tpos : 0 < s * tp x u q r := by
    have e : s * (β * ⟪x u, x q⟫_ℝ * (γ * ⟪x u, x r⟫_ℝ)) = (β * γ) * (s * tp x u q r) := by
      unfold tp; ring
    rw [e] at h2
    exact (mul_pos_iff_of_pos_left (mul_pos hβ hγ)).1 h2
  have uq : ⟪x u, x q⟫_ℝ ≠ 0 := by intro h; simp [tp, h] at tpos
  have ur : ⟪x u, x r⟫_ℝ ≠ 0 := by intro h; simp [tp, h] at tpos
  have hne : u ≠ p := by
    rintro rfl; exact hx.ne_zero u (inner_self_eq_zero.1 up)
  have off : ∀ v ∈ t, v ≠ u → ⟪x v, x p⟫_ℝ ≠ 0 ∧ ⟪x v, x q⟫_ℝ ≠ 0 ∧ ⟪x v, x r⟫_ℝ ≠ 0 := by
    intro v hv hvu
    obtain ⟨o1, o2, o3⟩ := h3 v hv hvu
    exact ⟨right_ne_zero_of_mul o1, right_ne_zero_of_mul o2, right_ne_zero_of_mul o3⟩
  refine ⟨u, ⟨hF u hne (by rw [real_inner_comm]; exact up), t, hc t ht, hu, ?_, ?_⟩, tpos⟩
  · intro hp
    exact (off p hp hne.symm).2.1 (hx.orth _ _ hpq)
  · intro v hv
    by_cases hvu : v = u
    · subst hvu; exact far_of hx hqr uq ur
    · obtain ⟨-, o2, o3⟩ := off v hv hvu
      exact far_of hx hqr o2 o3

theorem realizes_of_cliques (hx : IsEmbedding G x) {T : Finset (Finset V)}
    (hc : ∀ t ∈ T, G.IsNClique 3 t) : Realizes x T := fun t ht =>
  ⟨(hc t ht).card_eq, fun v _ => hx.ne_zero v,
    fun v hv w hw h => hx.orth v w ((hc t ht).isClique hv hw h)⟩

variable [Fintype V]

theorem mem_away {p q r : V} {t : Finset V} : t ∈ away G p q r ↔ G.IsNClique 3 t ∧
    ∀ v ∈ t, v ≠ p ∧ v ≠ q ∧ v ≠ r ∧ ¬G.Adj p v ∧ ¬G.Adj q v ∧ ¬G.Adj r v := by
  simp only [away, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]

/-- The twelve cells, for any set `T` of triangles that leaves no colouring. -/
theorem cells_aux (hx : IsEmbedding G x) {T : Finset (Finset V)} (hU : GraphUncolourable G T)
    (hc : ∀ t ∈ T, G.IsNClique 3 t) {p q r : V} (hpq : G.Adj p q) (hpr : G.Adj p r)
    (hqr : G.Adj q r) :
    ∃ m : Finset V → Fin 4, ∀ k,
      (FullAt G x p → (∃ t ∈ away G p q r, m t = k) ∨
        ∃ u ∈ side G p q r, 0 < sg k 1 * sg k 2 * tp x u q r) ∧
      (FullAt G x q → (∃ t ∈ away G p q r, m t = k) ∨
        ∃ u ∈ side G q p r, 0 < sg k 0 * sg k 2 * tp x u p r) ∧
      (FullAt G x r → (∃ t ∈ away G p q r, m t = k) ∨
        ∃ u ∈ side G r p q, 0 < sg k 0 * sg k 1 * tp x u p q) := by
  classical
  have np := norm_ne_zero_iff.2 (hx.ne_zero p)
  have nq := norm_ne_zero_iff.2 (hx.ne_zero q)
  have nr := norm_ne_zero_iff.2 (hx.ne_zero r)
  obtain ⟨α, β, γ, hα, hβ, hγ, hf⟩ : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧
      IsFrame (α • x p) (β • x q) (γ • x r) := by
    refine ⟨‖x p‖⁻¹, ‖x q‖⁻¹, ‖x r‖⁻¹, inv_pos.2 (norm_pos_iff.2 (hx.ne_zero p)),
      inv_pos.2 (norm_pos_iff.2 (hx.ne_zero q)), inv_pos.2 (norm_pos_iff.2 (hx.ne_zero r)),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [norm_smul, np]
    · simp [norm_smul, nq]
    · simp [norm_smul, nr]
    · simp [real_inner_smul_left, real_inner_smul_right, hx.orth _ _ hpq]
    · simp [real_inner_smul_left, real_inner_smul_right, hx.orth _ _ hpr]
    · simp [real_inner_smul_left, real_inner_smul_right, hx.orth _ _ hqr]
  have hT := realizes_of_cliques hx hc
  have hV := hU.vector hx
  let m : Finset V → Fin 4 := fun t =>
    if h : ∃ k, ∀ v ∈ t, ¬InClass (α • x p) (β • x q) (γ • x r) k (x v) then h.choose else 0
  have gen : ∀ k, Kind1 x T (α • x p) (β • x q) (γ • x r) k → ∃ t ∈ away G p q r, m t = k := by
    rintro k ⟨t, ht, ho, hm⟩
    refine ⟨t, mem_away.2 ⟨hc t ht, fun v hv => ?_⟩, ?_⟩
    · obtain ⟨o1, o2, o3⟩ := ho v hv
      simp only [real_inner_smul_right] at o1 o2 o3
      have o1 := right_ne_zero_of_mul o1
      have o2 := right_ne_zero_of_mul o2
      have o3 := right_ne_zero_of_mul o3
      obtain ⟨e1, e2, e3, e4⟩ := far_of hx hqr o2 o3
      obtain ⟨f1, -, f3, -⟩ := far_of hx hpq o1 o2
      exact ⟨f1, e1, e2, f3, e3, e4⟩
    · have hex : ∃ k, ∀ v ∈ t, ¬InClass (α • x p) (β • x q) (γ • x r) k (x v) := ⟨k, hm⟩
      have hmt : m t = hex.choose := by simp only [m, hex, ↓reduceDIte]
      rw [hmt]
      by_contra hne
      have hm' := hex.choose_spec
      obtain ⟨c3, -, hoo⟩ := hT t ht
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 c3
      exact miss_unique hf (ho u (by simp)) (ho v (by simp)) (ho w (by simp))
        (hoo u (by simp) v (by simp) huv) (hoo u (by simp) w (by simp) huw)
        (hoo v (by simp) w (by simp) hvw) hne (hm u (by simp)) (hm v (by simp)) (hm w (by simp))
        (hm' u (by simp)) (hm' v (by simp)) (hm' w (by simp))
  refine ⟨m, fun k => ?_⟩
  obtain ⟨B1, B2, B3⟩ := baseLemma x T _ _ _ hT hV hf k
  exact ⟨fun hF => B1.imp (gen k) fun h2 => side_of_kind2 hx hc hpq hqr hF hα hβ hγ h2,
    fun hF => B2.imp (gen k) fun h2 => side_of_kind2 hx hc hpq.symm hpr hF hβ hα hγ h2,
    fun hF => B3.imp (gen k) fun h2 => side_of_kind2 hx hc hpr.symm hpq hF hγ hα hβ h2⟩

end

theorem ruleBCells : RuleBCells := by
  intro V _ G x hx hU p q r hpq hpr hqr
  classical
  exact cells_aux hx hU (by intro t ht; exact SimpleGraph.mem_cliqueFinset_iff.1 ht) hpq hpr hqr

/-! ### Counting -/

theorem card2 : ∀ S : Finset (Fin 4), (0 ∈ S ∧ 1 ∈ S ∨ 2 ∈ S ∧ 3 ∈ S) → 2 ≤ S.card := by decide

theorem card3 : ∀ S : Finset (Fin 4), (0 ∈ S ∧ 1 ∈ S ∨ 2 ∈ S ∧ 3 ∈ S) →
    (0 ∈ S ∧ 2 ∈ S ∨ 1 ∈ S ∧ 3 ∈ S) → 3 ≤ S.card := by decide

/-- If the cells `i, j` have one sign and the cells `k, l` the other, and the vertices found
cannot have opposite signs, then `i, j` or `k, l` are served by triangles. -/
theorem pair_of {S : Finset (Fin 4)} {Q : ℝ → Prop} (s : Fin 4 → ℝ) (hc : ∀ k, k ∈ S ∨ Q (s k))
    (clash : ∀ a b, a * b < 0 → Q a → Q b → False) {i j k l : Fin 4} (h1 : s i * s k < 0)
    (h2 : s i * s l < 0) (h3 : s j * s k < 0) (h4 : s j * s l < 0) :
    (i ∈ S ∧ j ∈ S) ∨ (k ∈ S ∧ l ∈ S) := by
  have := hc i; have := hc j; have := hc k; have := hc l
  have := clash _ _ h1; have := clash _ _ h2; have := clash _ _ h3; have := clash _ _ h4
  tauto

theorem OneType.clash {V : Type} {G : SimpleGraph V} {x : V → E} {a b c : V}
    (h : OneType G x a b c) (s s' : ℝ) (hs : s * s' < 0)
    (h1 : ∃ u ∈ side G a b c, 0 < s * tp x u b c) (h2 : ∃ u ∈ side G a b c, 0 < s' * tp x u b c) :
    False := by
  obtain ⟨u, hu, pu⟩ := h1
  obtain ⟨u', hu', pu'⟩ := h2
  have h0 := h u hu u' hu'
  have h3 := mul_pos pu pu'
  have e : s * tp x u b c * (s' * tp x u' b c) = (s * s') * (tp x u b c * tp x u' b c) := by ring
  have := mul_nonpos_of_nonpos_of_nonneg hs.le h0
  linarith

theorem ruleB4 : RuleB4 := by
  intro V _ G x hx hU p q r hpq hpr hqr hF he
  classical
  obtain ⟨m, hm⟩ := ruleBCells G x hx hU p q r hpq hpr hqr
  have all : ∀ k, k ∈ (away G p q r).image m := by
    intro k
    rcases (hm k).1 hF with h | ⟨u, hu, -⟩
    · exact Finset.mem_image.2 h
    · rw [he] at hu; exact absurd hu (Set.notMem_empty u)
  have : (away G p q r).image m = Finset.univ := Finset.eq_univ_iff_forall.2 all
  calc 4 = ((away G p q r).image m).card := by rw [this]; simp
    _ ≤ _ := Finset.card_image_le

theorem ruleB2 : RuleB2 := by
  intro V _ G x hx hU p q r hpq hpr hqr hF h1
  classical
  obtain ⟨m, hm⟩ := ruleBCells G x hx hU p q r hpq hpr hqr
  have P := pair_of (S := (away G p q r).image m)
    (Q := fun a => ∃ u ∈ side G p q r, 0 < a * tp x u q r) (fun k => sg k 1 * sg k 2)
    (fun k => ((hm k).1 hF).imp_left Finset.mem_image.2) h1.clash
    (i := 0) (j := 1) (k := 2) (l := 3)
    (by norm_num [sg]) (by norm_num [sg]) (by norm_num [sg]) (by norm_num [sg])
  exact (card2 _ P).trans Finset.card_image_le

theorem ruleB3 : RuleB3 := by
  intro V _ G x hx hU p q r hpq hpr hqr hF hF' h1 h2
  classical
  obtain ⟨m, hm⟩ := ruleBCells G x hx hU p q r hpq hpr hqr
  have P := pair_of (S := (away G p q r).image m)
    (Q := fun a => ∃ u ∈ side G p q r, 0 < a * tp x u q r) (fun k => sg k 1 * sg k 2)
    (fun k => ((hm k).1 hF).imp_left Finset.mem_image.2) h1.clash
    (i := 0) (j := 1) (k := 2) (l := 3)
    (by norm_num [sg]) (by norm_num [sg]) (by norm_num [sg]) (by norm_num [sg])
  have Q := pair_of (S := (away G p q r).image m)
    (Q := fun a => ∃ u ∈ side G q p r, 0 < a * tp x u p r) (fun k => sg k 0 * sg k 2)
    (fun k => ((hm k).2.1 hF').imp_left Finset.mem_image.2) h2.clash
    (i := 0) (j := 2) (k := 1) (l := 3)
    (by norm_num [sg]) (by norm_num [sg]) (by norm_num [sg]) (by norm_num [sg])
  exact (card3 _ P Q).trans Finset.card_image_le

theorem oneType_of_subsingleton {V : Type} {G : SimpleGraph V} {x : V → E} {a b c : V}
    (h : (side G a b c).Subsingleton) : OneType G x a b c := by
  intro u hu u' hu'
  rw [h hu hu']
  exact mul_self_nonneg _

theorem ruleBCount : RuleBCount := by
  intro V _ G x hx hF hU p q r hpq hpr hqr
  exact ⟨ruleB4 G x hx hU p q r hpq hpr hqr (hF p),
    fun h => ruleB2 G x hx hU p q r hpq hpr hqr (hF p) (oneType_of_subsingleton h),
    fun h h' => ruleB3 G x hx hU p q r hpq hpr hqr (hF p) (hF q) (oneType_of_subsingleton h)
      (oneType_of_subsingleton h')⟩

theorem side_subset {V : Type} {F K : SimpleGraph V} (hK : ∀ v w, K.Adj v w → F.Adj v w)
    (a b c : V) : side F a b c ⊆ sideK F K a b c := by
  rintro u ⟨h1, t, ht, hu, ha, h⟩
  exact ⟨h1, t, ht, hu, ha, fun v hv => ⟨(h v hv).1, (h v hv).2.1,
    fun hc => (h v hv).2.2.1 (hK _ _ hc), fun hc => (h v hv).2.2.2 (hK _ _ hc)⟩⟩

theorem away_subset {V : Type} [Fintype V] {F K : SimpleGraph V}
    (hK : ∀ v w, K.Adj v w → F.Adj v w) (p q r : V) : away F p q r ⊆ awayK F K p q r := by
  intro t ht
  simp only [away, awayK, Finset.mem_filter] at ht ⊢
  refine ⟨ht.1, fun v hv => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht.2 v hv
  exact ⟨h1, h2, h3, fun hc => h4 (hK _ _ hc), fun hc => h5 (hK _ _ hc), fun hc => h6 (hK _ _ hc)⟩

theorem ruleBPartial : RuleBPartial := by
  intro V _ F K x hx hF hU hK p q r hpq hpr hqr
  obtain ⟨h4, h2, h3⟩ := ruleBCount F x hx hF hU p q r hpq hpr hqr
  have hc := Finset.card_le_card (away_subset hK p q r)
  refine ⟨fun h => (h4 ?_).trans hc, fun h => (h2 (h.anti (side_subset hK _ _ _))).trans hc,
    fun h h' => (h3 (h.anti (side_subset hK _ _ _)) (h'.anti (side_subset hK _ _ _))).trans hc⟩
  exact Set.subset_empty_iff.1 (h ▸ side_subset hK p q r)

end TriangleRules
