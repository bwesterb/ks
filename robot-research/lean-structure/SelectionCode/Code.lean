import SelectionCode.Statement

/-!
# The code and its labels (082b, section 1)
-/

namespace SelectionCode

lemma f2_cases : ∀ a : F2, a = 0 ∨ a = 1 := by decide
lemma f2_ne : ∀ a : F2, a ≠ 0 ↔ a = 1 := by decide
lemma f2_three (u v w : F2) (h1 : ¬(u = 0 ∧ v = 0)) (h2 : ¬(u = 0 ∧ w = 0)) (h3 : ¬(v = 0 ∧ w = 0)) (h4 : u = 0 ∨ v = 0 ∨ w = 0) : u + (v + w) = 0 ∧ ¬(u = 0 ∧ v = 0 ∧ w = 0) := by
  rcases f2_cases u with rfl | rfl <;> rcases f2_cases v with rfl | rfl <;> rcases f2_cases w with rfl | rfl <;> simp at h1 h2 h3 h4 ⊢ <;> decide

open Classical Module TriangleRules

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)}

omit [Fintype V] in
lemma mem_code {b : V → F2} : b ∈ code T ↔ ∀ t ∈ T, ∑ v ∈ t, b v = 0 := Iff.rfl

@[simp] lemma lam_apply (v : V) (b : code T) : lam T v b = b.1 v := rfl

lemma mem_extra {F : Finset V} : F ∈ extraPairs G T ↔ ∃ a b, G.Adj a b ∧ F = {a, b} ∧ ∀ t ∈ T, ¬(a ∈ t ∧ b ∈ t) := by
  unfold extraPairs; simp

lemma mem_sites {F : Finset V} : F ∈ sites G T ↔ F ∈ T ∨ F ∈ extraPairs G T := Finset.mem_union

omit [Fintype V] in
lemma mem_rays {A : Finset (Finset V)} {v : V} : v ∈ rays A ↔ ∃ F ∈ A, v ∈ F := by simp [rays]

omit [Fintype V] in
lemma rays_mono {A B : Finset (Finset V)} (h : A ⊆ B) : rays A ⊆ rays B := fun v hv => by
  obtain ⟨F, hF, hv⟩ := mem_rays.1 hv
  exact mem_rays.2 ⟨F, h hF, hv⟩

omit [Fintype V] in
lemma rays_union (A B : Finset (Finset V)) : rays (A ∪ B) = rays A ∪ rays B := by
  ext v; simp only [mem_rays, Finset.mem_union]
  constructor
  · rintro ⟨F, h | h, hv⟩
    exacts [Or.inl ⟨F, h, hv⟩, Or.inr ⟨F, h, hv⟩]
  · rintro (⟨F, h, hv⟩ | ⟨F, h, hv⟩)
    exacts [⟨F, Or.inl h, hv⟩, ⟨F, Or.inr h, hv⟩]

/-! ### Words and colourings -/

omit [Fintype V] in
/-- A triangle with its three members. -/
lemma three_of (hT : Tri G T) {t : Finset V} (ht : t ∈ T) : ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ t = {a, b, c} := by
  have := hT t ht
  rwa [SimpleGraph.is3Clique_iff] at this

omit [Fintype V] in
lemma sum_three {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (f : V → F2) : ∑ v ∈ ({a, b, c} : Finset V), f v = f a + (f b + f c) := by
  rw [Finset.sum_insert (by simp [ab, ac]), Finset.sum_insert (by simp [bc]), Finset.sum_singleton]

/-- **Words without a hole are colourings**: `{v | b v = 0}` is the set of selected rays. -/
theorem word_iff (hT : Tri G T) (b : V → F2) : (b ∈ code T ∧ ∀ F ∈ sites G T, ¬Hole b F) ↔ IsCol G T {v | b v = 0} := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha c hc ac => ?_, fun t ht => ?_⟩
    · by_cases h : ∃ t ∈ T, a ∈ t ∧ c ∈ t
      · obtain ⟨t, ht, hat, hct⟩ := h
        have s := h1 t ht
        have n := h2 t (mem_sites.2 (Or.inl ht))
        obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := three_of hT ht
        rw [sum_three pq.ne pr.ne qr.ne] at s
        have h0 : b a = 0 := ha
        have h0' : b c = 0 := hc
        have ne := ac.ne
        simp only [Hole, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at n hat hct
        revert s n h0 h0'
        rcases hat with rfl | rfl | rfl <;> rcases hct with rfl | rfl | rfl <;> first
          | exact absurd rfl ne
          | (generalize b _ = u; generalize b _ = v; generalize b _ = w; revert u v w; decide)
      · push Not at h
        refine h2 {a, c} (mem_sites.2 (Or.inr (mem_extra.2 ⟨a, c, ac, rfl, fun t ht h' => h t ht h'.1 h'.2⟩))) fun v hv => ?_
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact ha
        · rw [Finset.mem_singleton.1 hv]; exact hc
    · by_contra h
      push Not at h
      have s := h1 t ht
      obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := three_of hT ht
      rw [sum_three pq.ne pr.ne qr.ne] at s
      have hp := (f2_ne _).1 (h p (by simp))
      have hq := (f2_ne _).1 (h q (by simp))
      have hr := (f2_ne _).1 (h r (by simp))
      rw [hp, hq, hr] at s
      exact absurd s (by decide)
  · rintro ⟨h1, h2⟩
    have two : ∀ {a c}, G.Adj a c → ¬(b a = 0 ∧ b c = 0) := fun ac h => h1 _ h.1 _ h.2 ac
    have key : ∀ t ∈ T, ∑ v ∈ t, b v = 0 ∧ ¬Hole b t := by
      intro t ht
      obtain ⟨a, hat, ha⟩ := h2 t ht
      have ha : b a = 0 := ha
      obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := three_of hT ht
      rw [sum_three pq.ne pr.ne qr.ne]
      have h3 := two pq
      have h4 := two pr
      have h5 := two qr
      have e : b p = 0 ∨ b q = 0 ∨ b r = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hat
        rcases hat with rfl | rfl | rfl
        exacts [Or.inl ha, Or.inr (Or.inl ha), Or.inr (Or.inr ha)]
      simp only [Hole, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact f2_three _ _ _ h3 h4 h5 e
    refine ⟨fun t ht => (key t ht).1, fun F hF h => ?_⟩
    rcases mem_sites.1 hF with hF | hF
    · exact (key F hF).2 h
    · obtain ⟨a, c, ac, rfl, -⟩ := mem_extra.1 hF
      exact two ac ⟨h a (by simp), h c (by simp)⟩

omit [Fintype V] in
lemma uncol_iff_col : GraphUncolourable G T ↔ ∀ c, ¬IsCol G T c := by
  constructor
  · rintro h c ⟨h1, h2⟩
    obtain ⟨t, ht, n⟩ := h c h1
    obtain ⟨a, ha, hc⟩ := h2 t ht
    exact n a ha hc
  · intro h c h1
    by_contra n
    push Not at n
    exact h c ⟨h1, n⟩

/-- **No colouring: every word of the code has a hole.** -/
theorem uncolourable_iff (hT : Tri G T) : GraphUncolourable G T ↔ Sufficient T (sites G T) := by
  rw [uncol_iff_col]
  constructor
  · intro h b hb
    by_contra n
    push Not at n
    exact h _ ((word_iff hT b).1 ⟨hb, n⟩)
  · intro h c hc
    have e : {v | (fun v => if v ∈ c then (0 : F2) else 1) v = 0} = c := by ext v; by_cases hv : v ∈ c <;> simp [hv]
    obtain ⟨hb, n⟩ := (word_iff hT fun v => if v ∈ c then (0 : F2) else 1).2 (by rw [e]; exact hc)
    obtain ⟨F, hF, h'⟩ := h _ hb
    exact n F hF h'

/-! ### Labels -/

/-- A word that vanishes on `U` is killed by the labels of `U`. -/
lemma mem_coann {U : Finset V} {b : code T} : b ∈ (labels T U).dualCoannihilator ↔ Hole b.1 U := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h v hv
    exact h _ (Submodule.subset_span ⟨v, hv, rfl⟩)
  · intro h f hf
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨v, hv, rfl⟩ := hf; exact h v hv
    | zero => rfl
    | add f g _ _ hf hg => simp [hf, hg]
    | smul r f _ hf => simp [hf]

/-- The holes at the site `F` form the annihilator of `V_F`. -/
theorem uncolourable_cover (hT : Tri G T) : GraphUncolourable G T ↔ (⋃ F ∈ sites G T, ((labels T F).dualCoannihilator : Set (code T))) = Set.univ := by
  rw [uncolourable_iff hT, Set.eq_univ_iff_forall]
  simp only [Set.mem_iUnion, SetLike.mem_coe, mem_coann]
  exact ⟨fun h b => by simpa using h b.1 b.2, fun h b hb => by simpa using h ⟨b, hb⟩⟩

lemma mem_labels {U : Finset V} {f : Dual F2 (code T)} : f ∈ labels T U ↔ ∀ b : code T, Hole b.1 U → f b = 0 := by
  conv_lhs => rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := labels T U)]
  rw [Submodule.mem_dualAnnihilator]
  simp only [mem_coann]

lemma labels_mono {U W : Finset V} (h : U ⊆ W) : labels T U ≤ labels T W := Submodule.span_mono (Set.image_mono h)

lemma labels_union (U W : Finset V) : labels T (U ∪ W) = labels T U ⊔ labels T W := by
  unfold labels; rw [Finset.coe_union, Set.image_union, Submodule.span_union]

lemma rk_le_card (U : Finset V) : rk T U ≤ U.card := by
  unfold rk labels
  have := finrank_span_finset_le_card (R := F2) (U.image (lam T))
  rw [Finset.coe_image] at this
  exact this.trans Finset.card_image_le

/-- The words that vanish on `U`. -/
def van (T : Finset (Finset V)) (U : Finset V) : Submodule F2 (code T) := (labels T U).dualCoannihilator

lemma mem_van {U : Finset V} {b : code T} : b ∈ van T U ↔ Hole b.1 U := mem_coann

lemma rk_add_van (U : Finset V) : rk T U + finrank F2 (van T U) = finrank F2 (code T) := Subspace.finrank_add_finrank_dualCoannihilator_eq _

/-- `λ_a + λ_b + λ_c = 0` at a base, so `V_F` has dimension at most two. -/
theorem rk_site_le (hT : Tri G T) {F : Finset V} (hF : F ∈ sites G T) : rk T F ≤ 2 := by
  rcases mem_sites.1 hF with hF | hF
  · obtain ⟨p, q, r, pq, pr, qr, e⟩ := three_of hT hF
    have : labels T F ≤ labels T {p, q} := by
      intro f hf
      rw [mem_labels] at hf ⊢
      intro b hb
      refine hf b fun v hv => ?_
      have s := b.2 F hF
      have hp := hb p (by simp)
      have hq := hb q (by simp)
      rw [e, sum_three pq.ne pr.ne qr.ne, hp, hq, zero_add, zero_add] at s
      rw [e] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    exact (Submodule.finrank_mono this).trans ((rk_le_card _).trans Finset.card_le_two)
  · obtain ⟨a, b, -, rfl, -⟩ := mem_extra.1 hF
    exact (rk_le_card _).trans Finset.card_le_two

/-! ### Relations: symmetric differences of bases -/

omit [Fintype V] in
/-- The coefficients in `F2` as a set of bases. -/
lemma sum_odd (S : Finset (Finset V)) (v : V) : ∑ t ∈ S, row t v = if Odds S v then 1 else 0 := by
  unfold row Odds
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases h : Odd {t ∈ S | v ∈ t}.card
  · rw [if_pos h]; exact (ZMod.natCast_eq_one_iff_odd).2 h
  · rw [if_neg h]; exact (ZMod.natCast_eq_zero_iff_even).2 (Nat.not_odd_iff_even.1 h)

/-- **The row space is the annihilator of the code.** -/
theorem kills_iff (g : V → F2) : (∀ b ∈ code T, ∑ v, g v * b v = 0) ↔ ∃ S ⊆ T, g = fun v => ∑ t ∈ S, row t v := by
  constructor
  · intro h
    let ev : (V → F2) → (V → F2) →ₗ[F2] F2 := fun g => ∑ v, g v • LinearMap.proj v
    have evA : ∀ g b, ev g b = ∑ v, g v * b v := fun g b => by simp [ev]
    have rowA : ∀ (t : Finset V) b, ev (row t) b = ∑ v ∈ t, b v := fun t b => by
      rw [evA]; simp [row, Finset.sum_ite_mem]
    have m : ev g ∈ Submodule.span F2 (Set.range fun t : {t // t ∈ T} => ev (row t.1)) := by
      refine mem_span_of_iInf_ker_le_ker fun b hb => ?_
      rw [LinearMap.mem_ker, evA]
      refine h b fun t ht => ?_
      have := (Submodule.mem_iInf _).1 hb ⟨t, ht⟩
      rwa [LinearMap.mem_ker, rowA] at this
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 m
    refine ⟨{t ∈ T | ∃ h : t ∈ T, c ⟨t, h⟩ = 1}, Finset.filter_subset _ _, funext fun v => ?_⟩
    have e := congrArg (fun f => f (Pi.single v 1)) hc
    have single : ∀ g : V → F2, ev g (Pi.single v 1) = g v := fun g => by rw [evA]; simp [Pi.single_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, single, smul_eq_mul] at e
    rw [← e, Finset.sum_filter, ← Finset.sum_attach T]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases f2_cases (c t) with h0 | h1
    · rw [h0, zero_mul, if_neg]; rintro ⟨h', e⟩; rw [h0] at e; exact absurd e (by decide)
    · rw [h1, one_mul, if_pos ⟨t.2, h1⟩]
  · rintro ⟨S, hS, rfl⟩ b hb
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t ht => ?_
    have := hb t (hS ht)
    simpa [row, Finset.sum_ite_mem] using this

/-- **The labels of `U` have sum zero exactly if `U` is a symmetric difference of bases.** -/
theorem relation_iff (U : Finset V) : ∑ v ∈ U, lam T v = 0 ↔ ∃ S ⊆ T, ∀ v, v ∈ U ↔ Odds S v := by
  have h1 : ∑ v ∈ U, lam T v = 0 ↔ ∀ b ∈ code T, ∑ v, row U v * b v = 0 := by
    have e : ∀ b : code T, (∑ v ∈ U, lam T v) b = ∑ v, row U v * b.1 v := fun b => by simp [row, Finset.sum_ite_mem, LinearMap.sum_apply]
    constructor
    · intro h b hb; rw [← e ⟨b, hb⟩, h]; rfl
    · intro h; ext b; rw [e]; exact h b.1 b.2
  rw [h1, kills_iff]
  refine exists_congr fun S => and_congr_right fun _ => ?_
  simp only [sum_odd]
  constructor
  · intro h v
    have := congrFun h v
    unfold row at this
    by_cases a : v ∈ U <;> by_cases b : Odds S v <;> simp [a, b] at this ⊢
  · intro h
    funext v
    unfold row
    simp only [h v]

/-! ### Dimensions -/

/-- The combination of bases with coefficients `f`. -/
noncomputable def comb (T : Finset (Finset V)) : ({t // t ∈ T} → F2) →ₗ[F2] V → F2 where
  toFun f v := ∑ t, f t * row t.1 v
  map_add' f g := by funext v; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r f := by funext v; simp [mul_assoc, Finset.mul_sum]

omit [Fintype V] in
lemma independent_iff : Independent T ↔ Function.Injective (comb T) := by
  unfold Independent
  rw [Fintype.linearIndependent_iff, injective_iff_map_eq_zero]
  have : ∀ f, comb T f = ∑ i, f i • row i.1 := fun f => by funext v; simp [comb]
  exact forall_congr' fun f => by rw [this, funext_iff, funext_iff (f := f)]; rfl

lemma mem_range_comb {g : V → F2} : g ∈ LinearMap.range (comb T) ↔ ∀ b ∈ code T, ∑ v, g v * b v = 0 := by
  rw [kills_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨{t ∈ T | ∃ h : t ∈ T, f ⟨t, h⟩ = 1}, Finset.filter_subset _ _, funext fun v => ?_⟩
    rw [Finset.sum_filter, ← Finset.sum_attach T]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases f2_cases (f t) with h0 | h1
    · rw [h0, zero_mul, if_neg]; rintro ⟨h', e⟩; rw [h0] at e; exact absurd e (by decide)
    · rw [h1, one_mul, if_pos ⟨t.2, h1⟩]
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun t => if t.1 ∈ S then 1 else 0, funext fun v => ?_⟩
    change ∑ t : {t // t ∈ T}, (if t.1 ∈ S then (1 : F2) else 0) * row t.1 v = _
    rw [Finset.univ_eq_attach, Finset.sum_attach T (fun t => (if t ∈ S then (1 : F2) else 0) * row t v)]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS]

/-- The combinations of bases that vanish outside `U`. -/
def rel (T : Finset (Finset V)) (U : Finset V) : Submodule F2 (V → F2) where
  carrier := {g | g ∈ LinearMap.range (comb T) ∧ ∀ v ∉ U, g v = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => rfl⟩
  add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, fun v hv => by simp [ha.2 v hv, hb.2 v hv]⟩
  smul_mem' := fun r _ ha => ⟨Submodule.smul_mem _ r ha.1, fun v hv => by simp [ha.2 v hv]⟩

lemma mem_rel {U : Finset V} {g : V → F2} : g ∈ rel T U ↔ g ∈ LinearMap.range (comb T) ∧ ∀ v ∉ U, g v = 0 := Iff.rfl

/-- **Rank and relations**: the labels in `U` span `|U|` minus the dimension of the relations supported in `U`. -/
theorem rk_add_rel (U : Finset V) : rk T U + finrank F2 (rel T U) = U.card := by
  let Φ : ({v // v ∈ U} → F2) →ₗ[F2] Dual F2 (code T) := Fintype.linearCombination F2 fun v => lam T v.1
  have hr : LinearMap.range Φ = labels T U := by
    unfold labels
    rw [Fintype.range_linearCombination]
    congr 1; ext f; simp
  have hk : finrank F2 (LinearMap.ker Φ) = finrank F2 (rel T U) := by
    refine LinearEquiv.finrank_eq ?_
    have ap : ∀ (f : {v // v ∈ U} → F2) (b : code T), Φ f b = ∑ v, (if h : v ∈ U then f ⟨v, h⟩ else 0) * b.1 v := by
      intro f b
      have : Φ f b = ∑ v : {v // v ∈ U}, f v * b.1 v.1 := by
        change (Fintype.linearCombination F2 (fun v : {v // v ∈ U} => lam T v.1) f) b = _
        rw [Fintype.linearCombination_apply]; simp [LinearMap.sum_apply]
      rw [this, ← Finset.sum_subset (Finset.subset_univ U) (fun v _ h => by simp [h]), ← Finset.sum_attach U, Finset.univ_eq_attach]
      exact Finset.sum_congr rfl fun v _ => by simp
    exact
    { toFun := fun f => ⟨fun v => if h : v ∈ U then f.1 ⟨v, h⟩ else 0, mem_range_comb.2 fun b hb => by
          rw [← ap f.1 ⟨b, hb⟩, LinearMap.mem_ker.1 f.2]; rfl, fun v hv => dif_neg hv⟩
      invFun := fun g => ⟨fun v => g.1 v.1, LinearMap.mem_ker.2 (LinearMap.ext fun b => by
          refine (ap _ b).trans (Eq.trans ?_ (mem_range_comb.1 g.2.1 b.1 b.2))
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases h : v ∈ U
          · rw [dif_pos h]
          · rw [dif_neg h, g.2.2 v h])⟩
      map_add' := fun f g => by ext v; by_cases h : v ∈ U <;> simp [h]
      map_smul' := fun r f => by ext v; by_cases h : v ∈ U <;> simp [h]
      left_inv := fun f => by ext v; simp
      right_inv := fun g => by
        ext v
        by_cases h : v ∈ U
        · simp [h]
        · simp [h, g.2.2 v h] }
  have := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hr, hk] at this
  rw [rk, this]; simp

lemma rk_univ : rk T Finset.univ = finrank F2 (code T) := by
  have h := rk_add_van (T := T) Finset.univ
  have : van T Finset.univ = ⊥ := by
    rw [eq_bot_iff]
    intro b hb
    rw [Submodule.mem_bot]
    ext v; exact mem_van.1 hb v (Finset.mem_univ v)
  rw [this, finrank_bot] at h
  omega

lemma rel_univ : rel T Finset.univ = LinearMap.range (comb T) := by
  ext g; rw [mem_rel]; simp

/-- **The dimension of the code**: `n` minus the rank of the incidence matrix. -/
theorem dim_code : finrank F2 (code T) + finrank F2 (LinearMap.range (comb T)) = Fintype.card V := by
  rw [← rk_univ, ← rel_univ, rk_add_rel, Finset.card_univ]

/-- **Independent bases: dimension `n - T`.** -/
theorem dim_code_independent (h : Independent T) : finrank F2 (code T) + T.card = Fintype.card V := by
  rw [← dim_code (T := T), LinearMap.finrank_range_of_inj (independent_iff.1 h)]
  simp

/-- The words are determined by their symbols, when every ray is at a site. -/
theorem read_injective {A : Finset (Finset V)} (h : ∀ v, v ∈ rays A) {b b' : V → F2} (e : read A b = read A b') : b = b' := by
  funext v
  obtain ⟨F, hF, hv⟩ := mem_rays.1 (h v)
  exact congrFun (congrFun e ⟨F, hF⟩) ⟨v, hv⟩

end SelectionCode
