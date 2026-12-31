import LoopSeries.Plane

/-!
# Main theorems for rays in space (083, sections 1 and 3; 083b, section 3)

For abstract families: `exact_formula` (`Exact.lean`), `Z_eq_zero_iff`, `Z_pos_of_without` (`Positive.lean`), `separate`, `negative_loop`,
`odd_sites_two` (`Loops.lean`), `coefficient_ratio`, `pair_coefficient`, `local_identity` (`Open.lean`).
-/

open Finset
open scoped InnerProductSpace
open TriangleRules Cutting

namespace LoopSeries

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

open Classical in
/-- **083, section 1, for rays**: with `p = 1/3`, or with `p` the squared projections of a generic unit vector `u`, the signed sum over all
subgraphs is zero exactly if there is no colouring. -/
theorem signed_sum_zero_iff (hT : Realizes x T) {p : V → ℝ} (hp : (ofRays x T).Admissible p) (h0 : ∀ v, 0 < p v) :
    ∑ L ∈ subgraphs (ofRays x T) univ univ, weight p L = 0 ↔ VectorUncolourable x T := by
  rw [← exact_formula _ p univ univ (fun v _ => (h0 v).ne') (fun v _ => (hp.lt_one v).ne), Z_eq_zero_iff hp h0, uncolourable_iff hT]

open Classical in
/-- **083, section 3, for rays**: no colouring, but one after the deletion of any ray.  Then every ray lies in a connected subgraph of negative
weight without vertices of degree one, for every admissible positive `p`; if all `p ≤ 1/2`, it has an odd number of sites of degree two. -/
theorem critical_loop (hT : Realizes x T) (hunc : VectorUncolourable x T) (hdel : ∀ a, ∃ c, RayColouringWithout x T a c) {p : V → ℝ}
    (hp : (ofRays x T).Admissible p) (h0 : ∀ v, 0 < p v) (a : V) :
    ∃ L ∈ subgraphs (ofRays x T) univ univ, ConnectedThrough L a ∧ NoLeaf L ∧ weight p L < 0 ∧
      ((∀ v, p v ≤ 1 / 2) → Odd ({F | siteDegree L F = 2} : Finset {F : Finset V // IsSite x T F}).card) := by
  obtain ⟨L, hL, h1, h2, h3⟩ := negative_loop hp h0
    ⟨(uncolourable_iff hT).2 hunc, fun a => (hdel a).imp fun c hc => (colouringWithout_iff hT a c).2 hc⟩ a
  exact ⟨L, hL, h1, h2, h3, fun half => odd_sites_two (site_card hT) hp.nonneg half hL h3⟩

/-- The theorem of 083b, section 3, for a given unit vector `u` in general position whose probabilities at the extra neighbours are small. -/
theorem private_loop_of (hx : IsRays x) (hT : Realizes x T) (hunc : VectorUncolourable x T) {a : V} (hpriv : ∃! t, t ∈ T ∧ a ∈ t)
    {u : E} (hu : ‖u‖ = 1) (ha : ∀ r : ℝ, u ≠ r • x a)
    (h2 : ∀ v w, v ≠ w → ⟪x v, x w⟫_ℝ = 0 → (∀ t ∈ T, v ∈ t → w ∉ t) → ⟪u, x v⟫_ℝ ≠ 0 ∨ ⟪u, x w⟫_ℝ ≠ 0)
    {c : Set V} (hc : RayColouringWithout x T a c) (pc : ∀ v ∈ c, ∀ r : ℝ, u ≠ r • x v)
    (N : Finset V) (hN : ∀ y, y ∈ N ↔ ExtraNeighbour x T a y) (hs : ∑ y ∈ N, (1 - proj u (x y)) / 2 < 1) :
    ∃ y ∈ N, (∃ c', RayColouringWithout x T a c' ∧ y ∈ c') ∧ ∃ L, PrivateLoop x T a y L ∧ (∀ v, (∃ r : ℝ, u = r • x v) → L v = ∅) ∧
      ∀ v, ⟪u, x v⟫_ℝ = 0 → Even (L v).card := by
  classical
  let p : V → ℝ := fun v => (1 - proj u (x v)) / 2
  have hp : (ofRays x T).Admissible p := half_admissible hx hT hu h2
  have pos : ∀ v, 0 < p v ↔ ∀ r : ℝ, u ≠ r • x v := by
    intro v
    constructor
    · rintro h r e
      have hn : ⟪x v, x v⟫_ℝ ≠ 0 := inner_self_ne_zero.2 (hx.ne_zero v)
      have h1 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      have : proj u (x v) = 1 := by
        rw [← h1]; unfold proj; rw [e]
        simp only [real_inner_smul_left, real_inner_smul_right]; field_simp
      simp only [p, this] at h; norm_num at h
    · intro h
      have : proj u (x v) < 1 := lt_of_le_of_ne (proj_le_one hu) fun e => by
        obtain ⟨r, hr⟩ := proj_eq_one hu (hx.ne_zero v) e; exact h r hr
      simp only [p]; linarith
  let U : Finset V := {v | 0 < p v}
  have hU : ∀ v, v ∈ U ↔ 0 < p v := fun v => by simp [U]
  obtain ⟨t, ⟨ht, hat⟩, huniq⟩ := hpriv
  let F : {F : Finset V // IsSite x T F} := ⟨t, Or.inl ht⟩
  have hF : (ofRays x T).Private a F := ⟨hat, ht, fun G hG haG => Subtype.ext (huniq G.1 ⟨hG, haG⟩)⟩
  have extra : ∀ y G, (ofRays x T).ExtraPair a y G → ExtraNeighbour x T a y := by
    rintro y ⟨G, hG⟩ ⟨hay, hnb, hr⟩
    rcases hG with hG | ⟨v, w, hvw, h0, hr', hs⟩
    · exact absurd hG hnb
    · change ∀ v, v ∈ G ↔ v = a ∨ v = y at hr
      refine ⟨hay.symm, ?_, fun t' ht' h1 h2 => hs t' ht' fun z hz => ?_⟩
      · have h1 := (hr' a).1 ((hr a).2 (Or.inl rfl))
        have h2 := (hr' y).1 ((hr y).2 (Or.inr rfl))
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hay
        · rw [h1, h2]; exact h0
        · rw [h1, h2, real_inner_comm]; exact h0
        · exact absurd (h1.trans h2.symm) hay
      · rcases (hr z).1 hz with rfl | rfl <;> assumption
  have pairs : ∀ G, a ∈ (ofRays x T).rays G → G = F ∨ ∃ y, (ofRays x T).ExtraPair a y G := by
    intro G haG
    by_cases hGT : G.1 ∈ T
    · exact Or.inl (hF.2.2 G hGT haG)
    · right
      obtain ⟨G, hG⟩ := G
      rcases hG with hG | ⟨v, w, hvw, h0, hr, hs⟩
      · exact absurd hG hGT
      · rcases (hr a).1 haG with e | e
        · exact ⟨w, e ▸ hvw, hGT, fun z => by rw [e]; exact hr z⟩
        · exact ⟨v, e ▸ hvw.symm, hGT, fun z => by rw [e, or_comm]; exact hr z⟩
  have hY : ∀ y, y ∈ N ↔ ∃ G, (ofRays x T).ExtraPair a y G := by
    intro y
    rw [hN]
    refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨G, hG⟩ => extra y G hG⟩
    refine ⟨⟨{a, y}, Or.inr ⟨a, y, h1.symm, h2, by simp, fun t' ht' hs => h3 t' ht' (hs (by simp)) (hs (by simp))⟩⟩, h1.symm, fun hT' => ?_, fun v => ?_⟩
    · exact h3 {a, y} hT' (by simp) (by simp)
    · change v ∈ ({a, y} : Finset V) ↔ _; simp
  obtain ⟨y, G, hG, ⟨c', hc', hyc⟩, L, hL, hLa, hconn, hleaf, hodd, heven, -⟩ := private_loop hp
    (fun v => by simp only [p]; linarith [proj_nonneg u (x v)]) hU (site_card hT) ((uncolourable_iff hT).2 hunc)
    ((hU a).2 ((pos a).2 ha)) hF pairs ((colouringWithout_iff hT a c).2 hc) (fun v hv => (pos v).2 (pc v hv)) N hY hs
  rw [mem_subgraphs] at hL
  refine ⟨y, (hY y).2 ⟨G, hG⟩, ⟨c', (colouringWithout_iff hT a c').1 hc', hyc⟩, L, ⟨fun v K hK => ((hL v).2 K hK).2, hconn, hleaf, fun K => ?_, ?_⟩, ?_, ?_⟩
  · rw [hLa]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl ⟨ht, hat⟩
      · exact Or.inr hG.2.2
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inl (hF.2.2 K h1 h2)
      · refine Or.inr (Subtype.ext ?_)
        ext v; rw [h v]; exact (hG.2.2 v).symm
  · convert hodd
  · rintro v ⟨r, hr⟩
    exact (hL v).1 fun hv => (pos v).1 ((hU v).1 hv) r hr
  · intro v hv
    refine heven v ?_
    simp only [p, (proj_eq_zero (hx.ne_zero v)).2 hv]; norm_num

/-- **083b, section 3, under condition (4).**  `a` lies in exactly one listed basis; the listed bases have no colouring, but one after the
deletion of `a`; `e, f` is an orthonormal basis of the plane at a right angle to `a`, `N` the set of the extra neighbours of `a`, and `α y` the
angle of `y ∈ N` in that plane.  Not all bases have to be listed. -/
theorem private_loop_angles (hx : IsRays x) (hT : Realizes x T) (hunc : VectorUncolourable x T) {a : V} (hpriv : ∃! t, t ∈ T ∧ a ∈ t)
    (hdel : ∃ c, RayColouringWithout x T a c) (N : Finset V) (hN : ∀ y, y ∈ N ↔ ExtraNeighbour x T a y)
    {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ef : ⟪e, f⟫_ℝ = 0) {α r : V → ℝ} (hr : ∀ y ∈ N, x y = r y • dir e f (α y))
    (h4 : (N.card : ℝ) - ‖∑ y ∈ N, Complex.exp (2 * α y * Complex.I)‖ < 4) :
    ∃ y ∈ N, (∃ c, RayColouringWithout x T a c ∧ y ∈ c) ∧ ∃ L, PrivateLoop x T a y L := by
  obtain ⟨θ, h1, h2, h3⟩ := exists_small he hf ef hx N hr h4
  obtain ⟨c, hc⟩ := hdel
  obtain ⟨y, hy, hc', L, hL, -⟩ := private_loop_of hx hT hunc hpriv (dir_norm he hf ef θ) (h2 a) (fun v w hvw h0 _ => h3 v w hvw h0) hc
    (fun v _ => h2 v) N hN h1
  exact ⟨y, hy, hc', L, hL⟩

/-- **083b, section 3, at most four extra neighbours.**  Here all orthogonal triples are listed. -/
theorem private_loop_four (hx : IsRays x) (hT : Realizes x T) (hall : AllBases x T) (hunc : VectorUncolourable x T) {a : V}
    (hpriv : ∃! t, t ∈ T ∧ a ∈ t) (hdel : ∃ c, RayColouringWithout x T a c) (N : Finset V) (hN : ∀ y, y ∈ N ↔ ExtraNeighbour x T a y)
    (h4 : N.card ≤ 4) : ∃ y ∈ N, (∃ c, RayColouringWithout x T a c ∧ y ∈ c) ∧ ∃ L, PrivateLoop x T a y L := by
  classical
  -- an orthonormal basis of the plane from the two mates
  obtain ⟨t, ⟨ht, hat⟩, -⟩ := id hpriv
  obtain ⟨hcard, hn, ho⟩ := hT t ht
  obtain ⟨b, d, hbd, hte⟩ := card_eq_two.1 (show (t.erase a).card = 2 by rw [card_erase_of_mem hat, hcard])
  have hb : b ≠ a ∧ b ∈ t := mem_erase.1 (by rw [hte]; simp)
  have hd : d ≠ a ∧ d ∈ t := mem_erase.1 (by rw [hte]; simp)
  have ab := ho a hat b hb.2 hb.1.symm
  have ad := ho a hat d hd.2 hd.1.symm
  have bd := ho b hb.2 d hd.2 hbd
  have nb : ‖x b‖ ≠ 0 := norm_ne_zero_iff.2 (hx.ne_zero b)
  have nd : ‖x d‖ ≠ 0 := norm_ne_zero_iff.2 (hx.ne_zero d)
  set e : E := ‖x b‖⁻¹ • x b
  set f : E := ‖x d‖⁻¹ • x d
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (hx.ne_zero b)
  have hf : ‖f‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (hx.ne_zero d)
  have ef : ⟪e, f⟫_ℝ = 0 := by simp only [e, f, real_inner_smul_left, real_inner_smul_right, bd, mul_zero]
  have ang : ∀ y, ∃ r α : ℝ, y ∈ N → x y = r • dir e f α := by
    intro y
    by_cases hy : y ∈ N
    · obtain ⟨r, α, h⟩ := exists_angle e f (⟪x y, x b⟫_ℝ / ⟪x b, x b⟫_ℝ * ‖x b‖) (⟪x y, x d⟫_ℝ / ⟪x d, x d⟫_ℝ * ‖x d‖)
      refine ⟨r, α, fun _ => ?_⟩
      rw [← h]
      have ya : ⟪x y, x a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ((hN y).1 hy).2.1
      have P := parseval (u := x y) (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero d) ab ad bd
      rw [ya, zero_div, zero_smul, zero_add] at P
      simp only [e, f, smul_smul, mul_assoc, mul_inv_cancel₀ nb, mul_inv_cancel₀ nd, mul_one]
      exact P
    · exact ⟨0, 0, fun h => absurd h hy⟩
  choose r α hr using ang
  refine private_loop_angles hx hT hunc hpriv hdel N hN he hf ef hr ?_
  have key : ∀ y ∈ N, ∀ z ∈ N, y ≠ z → Complex.exp (2 * α y * Complex.I) = -Complex.exp (2 * α z * Complex.I) → False := by
    intro y hy z hz hyz h
    have o : ⟪x y, x z⟫_ℝ = 0 := by
      rw [hr y hy, hr z hz, real_inner_smul_left, real_inner_smul_right, orth_of_opposite he hf ef h, mul_zero, mul_zero]
    obtain ⟨y1, y2, y3⟩ := (hN y).1 hy
    obtain ⟨z1, z2, -⟩ := (hN z).1 hz
    obtain ⟨s, hs, hsm⟩ := hall a y z y1.symm z1.symm hyz y2 z2 o
    exact y3 s hs ((hsm a).2 (Or.inl rfl)) ((hsm y).2 (Or.inr (Or.inl rfl)))
  rcases h4.lt_or_eq with h | h
  · have h3 : (N.card : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 h
    linarith [norm_nonneg (∑ y ∈ N, Complex.exp (2 * α y * Complex.I))]
  · have : 0 < ‖∑ y ∈ N, Complex.exp (2 * α y * Complex.I)‖ := by
      rw [norm_pos_iff]
      intro h0
      obtain ⟨a', b', c', d', ab', ac', ad', bc', bd', cd', e4⟩ := card_eq_four.1 h
      have m1 : a' ∈ N := by rw [e4]; simp
      have m2 : b' ∈ N := by rw [e4]; simp
      have m3 : c' ∈ N := by rw [e4]; simp
      have m4 : d' ∈ N := by rw [e4]; simp
      rw [e4, sum_insert (by simp [ab', ac', ad']), sum_insert (by simp [bc', bd']), sum_pair cd', ← add_assoc, ← add_assoc] at h0
      rcases four_units (unit_exp _) (unit_exp _) (unit_exp _) (unit_exp _) h0 with k | k | k
      · exact key a' m1 b' m2 ab' k
      · exact key a' m1 c' m3 ac' k
      · exact key a' m1 d' m4 ad' k
    rw [h]; push_cast; linarith

/-- `L` avoids the ray `b` and has even degree at every ray at a right angle to `b`. -/
def Avoids (x : V → E) {ι : Type} (L : V → Finset ι) (b : V) : Prop := L b = ∅ ∧ ∀ v, ⟪x b, x v⟫_ℝ = 0 → Even (L v).card

/-- The version with a mate `b` of `a`: enough is that the probabilities `(1 - cos²(b, y))/2` of the extra neighbours add up to less than one. -/
theorem private_loop_mate_of (hx : IsRays x) (hT : Realizes x T) (hall : AllBases x T) (hunc : VectorUncolourable x T) {a b : V}
    {t : Finset V} (ht : t ∈ T) (hat : a ∈ t) (hbt : b ∈ t) (hab : a ≠ b) (hpriv : ∀ s ∈ T, a ∈ s → s = t)
    (hdel : ∃ c, RayColouringWithout x T a c) (N : Finset V) (hN : ∀ y, y ∈ N ↔ ExtraNeighbour x T a y)
    (hs : ∑ y ∈ N, (1 - proj (‖x b‖⁻¹ • x b) (x y)) / 2 < 1) :
    ∃ y ∈ N, (∃ c, RayColouringWithout x T a c ∧ y ∈ c) ∧ ∃ L, PrivateLoop x T a y L ∧ Avoids x L b := by
  have nb : ‖x b‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero b))
  have par : ∀ v, v ≠ b → ∀ r : ℝ, ‖x b‖⁻¹ • x b ≠ r • x v := fun v hv r h => by
    refine hx.not_parallel v b hv (‖x b‖ * r) ?_
    rw [mul_smul, ← h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hx.ne_zero b)), one_smul]
  obtain ⟨c, hc⟩ := hdel
  -- `b` is 0 in the colouring, since the basis of `a` is missed
  have hbc : b ∉ c := by
    intro hbc
    obtain ⟨s, hs, hm⟩ := hunc c hc.2.1
    by_cases has : a ∈ s
    · rw [hpriv s hs has] at hm; exact hm b hbt hbc
    · obtain ⟨v, hv, hvc⟩ := hc.2.2 s hs has; exact hm v hv hvc
  have gen : ∀ v w, v ≠ w → ⟪x v, x w⟫_ℝ = 0 → (∀ t ∈ T, v ∈ t → w ∉ t) → ⟪‖x b‖⁻¹ • x b, x v⟫_ℝ ≠ 0 ∨ ⟪‖x b‖⁻¹ • x b, x w⟫_ℝ ≠ 0 := by
    intro v w hvw h0 hl
    by_contra hn
    push Not at hn
    rw [real_inner_smul_left, real_inner_smul_left] at hn
    have b1 := (mul_eq_zero.1 hn.1).resolve_left nb
    have b2 := (mul_eq_zero.1 hn.2).resolve_left nb
    have hbv : b ≠ v := by rintro rfl; exact hx.ne_zero b (inner_self_eq_zero (𝕜 := ℝ).1 b1)
    have hbw : b ≠ w := by rintro rfl; exact hx.ne_zero b (inner_self_eq_zero (𝕜 := ℝ).1 b2)
    obtain ⟨s, hs, hsm⟩ := hall b v w hbv hbw hvw b1 b2 h0
    exact hl s hs ((hsm v).2 (Or.inr (Or.inl rfl))) ((hsm w).2 (Or.inr (Or.inr rfl)))
  obtain ⟨y, hy, hc', L, hL, h1, h2⟩ := private_loop_of hx hT hunc ⟨t, ⟨ht, hat⟩, fun s hs => hpriv s hs.1 hs.2⟩
    (u := ‖x b‖⁻¹ • x b) (norm_smul_inv_norm (𝕜 := ℝ) (hx.ne_zero b)) (par a hab) gen hc
    (fun v hv => par v fun e => hbc (e ▸ hv)) N hN hs
  refine ⟨y, hy, hc', L, hL, h1 b ⟨_, rfl⟩, fun v hv => h2 v ?_⟩
  rw [real_inner_smul_left, hv, mul_zero]

omit [Fintype V] in
/-- An extra neighbour of `a` is not at a right angle to a mate `b` of `a`. -/
theorem extra_not_orth (hx : IsRays x) (hT : Realizes x T) (hall : AllBases x T) {a b y : V} {t : Finset V} (ht : t ∈ T) (hat : a ∈ t)
    (hbt : b ∈ t) (hab : a ≠ b) (hy : ExtraNeighbour x T a y) : 0 < proj (‖x b‖⁻¹ • x b) (x y) := by
  refine lt_of_le_of_ne (proj_nonneg _ _) fun h => ?_
  have h' := (proj_eq_zero (hx.ne_zero y)).1 h.symm
  rw [real_inner_smul_left] at h'
  have h0 := (mul_eq_zero.1 h').resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero b)))
  obtain ⟨y1, y2, y3⟩ := hy
  have hby : b ≠ y := fun e => y3 t ht hat (e ▸ hbt)
  obtain ⟨s, hs, hsm⟩ := hall a b y hab y1.symm hby ((hT t ht).2.2 a hat b hbt hab) y2 h0
  exact y3 s hs ((hsm a).2 (Or.inl rfl)) ((hsm y).2 (Or.inr (Or.inr rfl)))

/-- **083b, section 3, avoiding a mate, at most two extra neighbours**: `b` is either mate of `a`. -/
theorem private_loop_mate_two (hx : IsRays x) (hT : Realizes x T) (hall : AllBases x T) (hunc : VectorUncolourable x T) {a b : V}
    {t : Finset V} (ht : t ∈ T) (hat : a ∈ t) (hbt : b ∈ t) (hab : a ≠ b) (hpriv : ∀ s ∈ T, a ∈ s → s = t)
    (hdel : ∃ c, RayColouringWithout x T a c) (N : Finset V) (hN : ∀ y, y ∈ N ↔ ExtraNeighbour x T a y) (h2 : N.card ≤ 2) :
    ∃ y ∈ N, (∃ c, RayColouringWithout x T a c ∧ y ∈ c) ∧ ∃ L, PrivateLoop x T a y L ∧ Avoids x L b := by
  refine private_loop_mate_of hx hT hall hunc ht hat hbt hab hpriv hdel N hN ?_
  rcases N.eq_empty_or_nonempty with rfl | hne
  · simp
  have h : ∑ y ∈ N, (1 - proj (‖x b‖⁻¹ • x b) (x y)) / 2 < ∑ _y ∈ N, (1 / 2 : ℝ) :=
    sum_lt_sum_of_nonempty hne fun y hy => by linarith [extra_not_orth hx hT hall ht hat hbt hab ((hN y).1 hy)]
  rw [sum_const, nsmul_eq_mul] at h
  have : (N.card : ℝ) ≤ 2 := by exact_mod_cast h2
  linarith

/-- **083b, section 3, avoiding a mate, at most three extra neighbours**: possible for at least one of the two mates `b, d` of `a`. -/
theorem private_loop_mate_three (hx : IsRays x) (hT : Realizes x T) (hall : AllBases x T) (hunc : VectorUncolourable x T) {a b d : V}
    {t : Finset V} (ht : t ∈ T) (hat : a ∈ t) (hbt : b ∈ t) (hdt : d ∈ t) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hpriv : ∀ s ∈ T, a ∈ s → s = t) (hdel : ∃ c, RayColouringWithout x T a c) (N : Finset V)
    (hN : ∀ y, y ∈ N ↔ ExtraNeighbour x T a y) (h3 : N.card ≤ 3) :
    ∃ m, (m = b ∨ m = d) ∧ ∃ y ∈ N, (∃ c, RayColouringWithout x T a c ∧ y ∈ c) ∧ ∃ L, PrivateLoop x T a y L ∧ Avoids x L m := by
  have o := (hT t ht).2.2
  have swap : ∀ m y, proj (‖x m‖⁻¹ • x m) (x y) = proj (‖x y‖⁻¹ • x y) (x m) := by
    intro m y
    have n1 : ‖x m‖ ≠ 0 := norm_ne_zero_iff.2 (hx.ne_zero m)
    have n2 : ‖x y‖ ≠ 0 := norm_ne_zero_iff.2 (hx.ne_zero y)
    unfold proj
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (x m) (x y)]
    field_simp
  have one : ∀ y ∈ N, proj (‖x b‖⁻¹ • x b) (x y) + proj (‖x d‖⁻¹ • x d) (x y) = 1 := by
    intro y hy
    have h := proj_sum (u := ‖x y‖⁻¹ • x y) (norm_smul_inv_norm (𝕜 := ℝ) (hx.ne_zero y)) (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero d)
      (o a hat b hbt hab) (o a hat d hdt had) (o b hbt d hdt hbd)
    have h0 : proj (‖x y‖⁻¹ • x y) (x a) = 0 := by
      rw [proj_eq_zero (hx.ne_zero a), real_inner_smul_left, real_inner_comm, ((hN y).1 hy).2.1, mul_zero]
    rw [swap b y, swap d y]; linarith
  have tot : ∑ y ∈ N, (1 - proj (‖x b‖⁻¹ • x b) (x y)) / 2 + ∑ y ∈ N, (1 - proj (‖x d‖⁻¹ • x d) (x y)) / 2 = N.card / 2 := by
    rw [← sum_add_distrib, sum_congr rfl fun y hy => show _ = (1 / 2 : ℝ) by linarith [one y hy]]
    rw [sum_const, nsmul_eq_mul]; ring
  have : (N.card : ℝ) ≤ 3 := by exact_mod_cast h3
  by_cases h : ∑ y ∈ N, (1 - proj (‖x b‖⁻¹ • x b) (x y)) / 2 < 1
  · exact ⟨b, Or.inl rfl, private_loop_mate_of hx hT hall hunc ht hat hbt hab hpriv hdel N hN h⟩
  · exact ⟨d, Or.inr rfl, private_loop_mate_of hx hT hall hunc ht hat hdt had hpriv hdel N hN (by linarith)⟩

end LoopSeries
