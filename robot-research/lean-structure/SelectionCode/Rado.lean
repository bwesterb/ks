import SelectionCode.Cut

/-!
# Independent representatives (Rado) and irredundant lists (082c, section 2)
-/

namespace SelectionCode

open Classical Module TriangleRules

section Rado
variable {K M ι : Type} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- The span of the sets `A i`, `i ∈ s`. -/
def un (K : Type) {M ι : Type} [Field K] [AddCommGroup M] [Module K M] (A : ι → Set M) (s : Finset ι) : Submodule K M := Submodule.span K (⋃ i ∈ s, A i)

omit [FiniteDimensional K M] in
lemma un_union (A : ι → Set M) (s t : Finset ι) : un K A (s ∪ t) = un K A s ⊔ un K A t := by
  unfold un; rw [← Submodule.span_union]; congr 1
  ext m; simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_union, exists_prop]
  constructor
  · rintro ⟨i, h | h, hm⟩
    exacts [Or.inl ⟨i, h, hm⟩, Or.inr ⟨i, h, hm⟩]
  · rintro (⟨i, h, hm⟩ | ⟨i, h, hm⟩)
    exacts [⟨i, Or.inl h, hm⟩, ⟨i, Or.inr h, hm⟩]

omit [FiniteDimensional K M] in
lemma un_mono {A B : ι → Set M} {s : Finset ι} (h : ∀ i ∈ s, A i ⊆ B i) : un K A s ≤ un K B s :=
  Submodule.span_mono (Set.iUnion₂_mono h)

omit [FiniteDimensional K M] in
lemma un_empty (A : ι → Set M) : un K A ∅ = ⊥ := by
  unfold un; rw [Submodule.span_eq_bot]; intro x hx; simp at hx

/-- **Rado's theorem, relative to a subspace `W`**: if for every sublist `k` of `s` the sets `A i`, `i ∈ k`, raise the dimension of `W` by at least `|k|`, one can choose a member of each such that
the chosen vectors raise it by `|s|`. -/
theorem rado (A : ι → Set M) (n : ℕ) : ∀ (s : Finset ι), s.card = n → ∀ W : Submodule K M, (∀ k ⊆ s, finrank K W + k.card ≤ finrank K ↥(W ⊔ un K A k)) →
    ∃ f : ι → M, (∀ i ∈ s, f i ∈ A i) ∧ finrank K ↥(W ⊔ un K (fun i => {f i}) s) = finrank K W + s.card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs W h
    -- the dimension cannot rise by more
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨fun _ => 0, by simp, by rw [un_empty, sup_bot_eq, Finset.card_empty, add_zero]⟩
    by_cases tight : ∃ k ⊆ s, k.Nonempty ∧ k ≠ s ∧ finrank K ↥(W ⊔ un K A k) = finrank K W + k.card
    · obtain ⟨k, ks, kn, kne, hk⟩ := tight
      have lt : k.card < s.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨ks, kne⟩)
      have sd := Finset.card_sdiff_add_card_eq_card ks
      have kp := kn.card_pos
      obtain ⟨f, fA, hf⟩ := ih k.card (hs ▸ lt) k rfl W fun l hl => h l (hl.trans ks)
      have e : W ⊔ un K (fun i => {f i}) k = W ⊔ un K A k := by
        refine Submodule.eq_of_le_of_finrank_eq (sup_le_sup_left (un_mono fun i hi => Set.singleton_subset_iff.2 (fA i hi)) W) (by rw [hf, hk])
      obtain ⟨g, gA, hg⟩ := ih (s \ k).card (by omega) (s \ k) rfl (W ⊔ un K A k) fun l hl => by
        rw [hk, sup_assoc, ← un_union]
        have d : Disjoint k l := Finset.disjoint_of_subset_right hl Finset.disjoint_sdiff
        have := h (k ∪ l) (Finset.union_subset ks (hl.trans Finset.sdiff_subset))
        rw [Finset.card_union_of_disjoint d] at this
        omega
      refine ⟨fun i => if i ∈ k then f i else g i, fun i hi => ?_, ?_⟩
      · by_cases c : i ∈ k
        · simp only [c, if_true]; exact fA i c
        · simp only [c, if_false]; exact gA i (Finset.mem_sdiff.2 ⟨hi, c⟩)
      · have e1 : un K (fun i => {if i ∈ k then f i else g i}) k = un K (fun i => {f i}) k :=
          le_antisymm (un_mono fun i hi => by simp [hi]) (un_mono fun i hi => by simp [hi])
        have e2 : un K (fun i => {if i ∈ k then f i else g i}) (s \ k) = un K (fun i => {g i}) (s \ k) :=
          le_antisymm (un_mono fun i hi => by simp [(Finset.mem_sdiff.1 hi).2]) (un_mono fun i hi => by simp [(Finset.mem_sdiff.1 hi).2])
        rw [← Finset.union_sdiff_of_subset ks, un_union, e1, e2, ← sup_assoc, e, hg, hk, Finset.union_sdiff_of_subset ks]
        omega
    · push Not at tight
      obtain ⟨v, vA, vW⟩ : ∃ v ∈ A i, v ∉ W := by
        by_contra n
        push Not at n
        have := h {i} (Finset.singleton_subset_iff.2 hi)
        have le : un K A {i} ≤ W := Submodule.span_le.2 fun m hm => by
          obtain ⟨j, hj, hm⟩ := Set.mem_iUnion₂.1 hm
          rw [Finset.mem_singleton.1 hj] at hm; exact n m hm
        rw [sup_eq_left.2 le, Finset.card_singleton] at this
        omega
      have dv : finrank K ↥(W ⊔ Submodule.span K {v}) = finrank K W + 1 := by
        have h1 := Submodule.finrank_add_le_finrank_add_finrank W (Submodule.span K {v})
        have h2 : finrank K (Submodule.span K {v}) ≤ 1 := by simpa using finrank_span_le_card (R := K) ({v} : Set M)
        have h3 : finrank K W < finrank K ↥(W ⊔ Submodule.span K {v}) :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun e => vW (e ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
        omega
      have ce := Finset.card_erase_add_one hi
      obtain ⟨g, gA, hg⟩ := ih (s.erase i).card (by omega) (s.erase i) rfl (W ⊔ Submodule.span K {v}) fun l hl => by
        rw [dv]
        rcases l.eq_empty_or_nonempty with rfl | ln
        · rw [un_empty, sup_bot_eq, dv, Finset.card_empty, add_zero]
        · have ls := hl.trans (Finset.erase_subset i s)
          have n1 := tight l ls ln fun e => Finset.notMem_erase i s (hl (e ▸ hi))
          have n2 := h l ls
          have n3 : finrank K ↥(W ⊔ un K A l) ≤ finrank K ↥(W ⊔ Submodule.span K {v} ⊔ un K A l) := Submodule.finrank_mono (sup_le_sup_right le_sup_left _)
          omega
      refine ⟨fun j => if j = i then v else g j, fun j hj => ?_, ?_⟩
      · by_cases c : j = i
        · subst c; simpa using vA
        · simp only [c, if_false]; exact gA j (Finset.mem_erase.2 ⟨c, hj⟩)
      · have e1 : un K (fun j => {if j = i then v else g j}) {i} = Submodule.span K {v} := by simp [un]
        have e2 : un K (fun j => {if j = i then v else g j}) (s.erase i) = un K (fun j => {g j}) (s.erase i) :=
          le_antisymm (un_mono fun j hj => by simp [(Finset.mem_erase.1 hj).1]) (un_mono fun j hj => by simp [(Finset.mem_erase.1 hj).1])
        conv_lhs => rw [← Finset.insert_erase hi, Finset.insert_eq, un_union, e1, e2, ← sup_assoc, hg, dv]
        omega
end Rado

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)}

/-- Labels that are independent modulo `W` can be given any values without changing those of `W`. -/
lemma prescribe {ι : Type} (W : Submodule F2 (Dual F2 (code T))) (s : Finset ι) (f : ι → Dual F2 (code T))
    (h : finrank F2 ↥(W ⊔ un F2 (fun i => {f i}) s) = finrank F2 W + s.card) (c : ι → F2) : ∃ k : code T, (∀ g ∈ W, g k = 0) ∧ ∀ i ∈ s, f i k = c i := by
  let Φ : W.dualCoannihilator →ₗ[F2] {i // i ∈ s} → F2 := LinearMap.pi fun i => (f i.1).comp W.dualCoannihilator.subtype
  have hk : finrank F2 (LinearMap.ker Φ) = finrank F2 (W ⊔ un F2 (fun i => {f i}) s).dualCoannihilator := by
    have e : (LinearMap.ker Φ).map W.dualCoannihilator.subtype = (W ⊔ un F2 (fun i => {f i}) s).dualCoannihilator := by
      ext b
      rw [Submodule.mem_map, Submodule.mem_dualCoannihilator]
      constructor
      · rintro ⟨k, hk, rfl⟩ g hg
        have : W ⊔ un F2 (fun i => {f i}) s ≤ (Submodule.span F2 {(k : code T)}).dualAnnihilator := by
          refine sup_le (fun g hg => ?_) (Submodule.span_le.2 ?_)
          · rw [Submodule.mem_dualAnnihilator]; intro w hw
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
            rw [map_smul, (Submodule.mem_dualCoannihilator _).1 k.2 g hg, smul_zero]
          · intro g hg
            simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hg
            obtain ⟨i, hi, rfl⟩ := hg
            rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator]; intro w hw
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
            rw [map_smul, show f i k = 0 from congrFun (LinearMap.mem_ker.1 hk) ⟨i, hi⟩, smul_zero]
        exact (Submodule.mem_dualAnnihilator _).1 (this hg) _ (Submodule.mem_span_singleton_self _)
      · intro hb
        refine ⟨⟨b, (Submodule.mem_dualCoannihilator _).2 fun g hg => hb g (Submodule.mem_sup_left hg)⟩, LinearMap.mem_ker.2 (funext fun i => ?_), rfl⟩
        exact hb _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_iUnion₂.2 ⟨i.1, i.2, rfl⟩)))
    rw [← e, Submodule.finrank_map_subtype_eq]
  have h1 := LinearMap.finrank_range_add_finrank_ker (K := F2) (V := ↥W.dualCoannihilator) (V₂ := {i // i ∈ s} → F2) Φ
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  have h3 := Subspace.finrank_add_finrank_dualCoannihilator_eq (W ⊔ un F2 (fun i => {f i}) s)
  have top : LinearMap.range Φ = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; omega)
  obtain ⟨k, hk⟩ := LinearMap.range_eq_top.1 top fun i => c i.1
  exact ⟨k.1, fun g hg => (Submodule.mem_dualCoannihilator _).1 k.2 g hg, fun i hi => congrFun hk ⟨i, hi⟩⟩

lemma labels_rays (A : Finset (Finset V)) : labels T (rays A) = un F2 (fun F : Finset V => lam T '' (F : Set V)) A := by
  unfold labels un
  congr 1; ext f; simp only [Set.mem_image, Finset.mem_coe, mem_rays, Set.mem_iUnion]
  constructor
  · rintro ⟨v, ⟨F, hF, hv⟩, rfl⟩; exact ⟨F, hF, v, hv, rfl⟩
  · rintro ⟨F, hF, v, hv, rfl⟩; exact ⟨v, ⟨F, hF, hv⟩, rfl⟩

omit [Fintype V] in
lemma Sufficient.mono {I J : Finset (Finset V)} (h : Sufficient T I) (hs : I ⊆ J) : Sufficient T J := fun b hb => by
  obtain ⟨F, hF, n⟩ := h b hb; exact ⟨F, hs hF, n⟩

omit [Fintype V] in
/-- Every sufficient list contains an irredundant one. -/
theorem exists_irredundant {I : Finset (Finset V)} (h : Sufficient T I) : ∃ J ⊆ I, Irredundant T J := by
  obtain ⟨J, hJ, m⟩ := Finset.exists_min_image (I.powerset.filter fun J => Sufficient T J) Finset.card ⟨I, by simp [h]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hJ m
  refine ⟨J, hJ.1, hJ.2, fun F hF s => ?_⟩
  have := m _ ⟨(Finset.erase_subset F J).trans hJ.1, s⟩
  have := Finset.card_erase_lt_of_mem hF
  omega

/-- **The rank test (1)**: `Δ(J) ≤ |J| - 1` for every nonempty part `J` of an irredundant list. -/
theorem delta_lt {I : Finset (Finset V)} (hI : Irredundant T I) : ∀ J ⊆ I, J.Nonempty → Delta T I J < J.card := by
  by_contra bad
  push Not at bad
  -- a smallest violation
  obtain ⟨J, hJ, m⟩ := Finset.exists_min_image (I.powerset.filter fun J => J.Nonempty ∧ J.card ≤ Delta T I J) Finset.card
    (by obtain ⟨J, h1, h2, h3⟩ := bad; exact ⟨J, by simp [h1, h2, h3]⟩)
  simp only [Finset.mem_filter, Finset.mem_powerset] at hJ m
  obtain ⟨JI, Jn, JD⟩ := hJ
  have mono : ∀ {A B : Finset (Finset V)}, A ⊆ B → rk T (rays A) ≤ rk T (rays B) := fun h => Submodule.finrank_mono (labels_mono (rays_mono h))
  obtain ⟨f, fA, hf⟩ := rado (fun F : Finset V => lam T '' (F : Set V)) J.card J rfl (labels T (rays (I \ J))) fun k hk => by
    rw [← labels_rays, ← labels_union, ← rays_union]
    change rk T (rays (I \ J)) + k.card ≤ rk T (rays (I \ J ∪ k))
    have e : I \ J ∪ k = I \ (J \ k) := by
      ext F; have := @hk F; have := @JI F; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    have h1 : J.card ≤ rk T (rays I) - rk T (rays (I \ J)) := JD
    have h2 := mono (Finset.sdiff_subset : I \ J ⊆ I)
    have h4 := Finset.card_sdiff_add_card_eq_card hk
    rw [e]
    rcases (J \ k).eq_empty_or_nonempty with h0 | hn
    · rw [h0, Finset.sdiff_empty]; rw [h0, Finset.card_empty] at h4; omega
    · rcases k.eq_empty_or_nonempty with rfl | kn
      · simp
      have h3 : rk T (rays I) - rk T (rays (I \ (J \ k))) < (J \ k).card := by
        by_contra n
        push Not at n
        have := m (J \ k) ⟨Finset.sdiff_subset.trans JI, hn, n⟩
        have := kn.card_pos
        omega
      omega
  -- a word that passes the tests outside `J`
  obtain ⟨F₀, h₀⟩ := Jn
  have ns := hI.needs F₀ (JI h₀)
  unfold Sufficient at ns
  push Not at ns
  obtain ⟨b, hb, pass⟩ := ns
  obtain ⟨k, k0, k1⟩ := prescribe _ J f hf fun F => 1 - f F ⟨b, hb⟩
  obtain ⟨F, hF, hole⟩ := hI.suff (b + k.1) ((code T).add_mem hb k.2)
  by_cases c : F ∈ J
  · obtain ⟨v, hv, e⟩ := fA F c
    have h1 := k1 F c
    rw [← e] at h1
    have h2 : b v + k.1 v = 0 := hole v hv
    have h3 : k.1 v = 1 - b v := h1
    rw [h3, add_sub_cancel] at h2
    exact absurd h2 (by decide)
  · refine pass F (Finset.mem_erase.2 ⟨fun e => c (e ▸ h₀), hF⟩) fun v hv => ?_
    have h1 : k.1 v = 0 := k0 _ (Submodule.subset_span ⟨v, mem_rays.2 ⟨F, Finset.mem_sdiff.2 ⟨hF, c⟩, hv⟩, rfl⟩)
    have h2 : b v + k.1 v = 0 := hole v hv
    rwa [h1, add_zero] at h2

/-- **A single site**: both its bits can be read from the other sites. -/
theorem site_redundant {I : Finset (Finset V)} (hI : Irredundant T I) {F : Finset V} (hF : F ∈ I) : labels T F ≤ labels T (rays (I.erase F)) := by
  have h := delta_lt hI {F} (Finset.singleton_subset_iff.2 hF) (Finset.singleton_nonempty F)
  rw [Finset.card_singleton, Nat.lt_one_iff, Delta, Finset.sdiff_singleton_eq_erase, Nat.sub_eq_zero_iff_le] at h
  have e := Submodule.eq_of_le_of_finrank_le (labels_mono (rays_mono (Finset.erase_subset F I))) h
  rw [e]
  exact labels_mono fun v hv => mem_rays.2 ⟨F, hF, hv⟩

/-- `Δ(J)` is the number of independent strings on the rays of `I` that vanish outside `J`. -/
theorem delta_eq {I J : Finset (Finset V)} (hJ : J ⊆ I) :
    Delta T I J = finrank F2 ((strings T (rays I)) ⊓ (Submodule.pi Set.univ fun v : {v // v ∈ rays I} => if v.1 ∈ rays (I \ J) then ⊥ else ⊤) : Submodule F2 _) := by
  -- the words that vanish on `I - J`, restricted to `I`
  let R := (LinearMap.funLeft F2 F2 (Subtype.val : {v // v ∈ rays I} → V)).comp (code T).subtype
  have hs : rays (I \ J) ⊆ rays I := rays_mono Finset.sdiff_subset
  have e : (van T (rays (I \ J))).map R = (strings T (rays I)) ⊓ (Submodule.pi Set.univ fun v : {v // v ∈ rays I} => if v.1 ∈ rays (I \ J) then ⊥ else ⊤) := by
    ext s
    rw [Submodule.mem_map, Submodule.mem_inf, mem_strings, Submodule.mem_pi]
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨⟨b.1, b.2, fun _ => rfl⟩, fun v _ => ?_⟩
      by_cases c : v.1 ∈ rays (I \ J)
      · rw [if_pos c, Submodule.mem_bot]; exact mem_van.1 hb v.1 c
      · rw [if_neg c]; trivial
    · rintro ⟨⟨b, hb, h⟩, h0⟩
      refine ⟨⟨b, hb⟩, mem_van.2 fun v hv => ?_, funext fun v => (h v).symm⟩
      have := h0 ⟨v, hs hv⟩ trivial
      rw [if_pos hv, Submodule.mem_bot, h] at this
      exact this
  have k : LinearMap.ker (R.domRestrict (van T (rays (I \ J)))) = (van T (rays I)).comap (van T (rays (I \ J))).subtype := by
    ext b
    rw [LinearMap.mem_ker, Submodule.mem_comap, mem_van]
    exact ⟨fun h v hv => congrFun h ⟨v, hv⟩, fun h => funext fun v => h v.1 v.2⟩
  have le : van T (rays I) ≤ van T (rays (I \ J)) := fun b hb => mem_van.2 fun v hv => mem_van.1 hb v (hs hv)
  have r := LinearMap.finrank_range_add_finrank_ker (K := F2) (V := ↥(van T (rays (I \ J)))) (V₂ := {v // v ∈ rays I} → F2) (R.domRestrict (van T (rays (I \ J))))
  rw [LinearMap.range_domRestrict, e, k, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe le)] at r
  have h1 := rk_add_van (T := T) (rays I)
  have h2 := rk_add_van (T := T) (rays (I \ J))
  unfold Delta
  omega

/-- **Subcodes**: every subspace of dimension `r ≥ 1` of the code read at an irredundant list has support at least `r + 1` sites. -/
theorem support_gt {I : Finset (Finset V)} (hI : Irredundant T I) (D : Submodule F2 ({v // v ∈ rays I} → F2)) (hD : D ≤ strings T (rays I)) (h1 : 1 ≤ finrank F2 D) :
    finrank F2 D + 1 ≤ {F ∈ I | ∃ s ∈ D, ∃ v, v.1 ∈ F ∧ s v ≠ 0}.card := by
  set J := {F ∈ I | ∃ s ∈ D, ∃ v, v.1 ∈ F ∧ s v ≠ 0} with hJ
  have JI : J ⊆ I := Finset.filter_subset _ _
  have le : D ≤ (strings T (rays I)) ⊓ (Submodule.pi Set.univ fun v : {v // v ∈ rays I} => if v.1 ∈ rays (I \ J) then ⊥ else ⊤) := by
    refine le_inf hD fun s hs => Submodule.mem_pi.2 fun v _ => ?_
    by_cases c : v.1 ∈ rays (I \ J)
    · rw [if_pos c, Submodule.mem_bot]
      obtain ⟨F, hF, hv⟩ := mem_rays.1 c
      by_contra n
      exact (Finset.mem_sdiff.1 hF).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hF).1, s, hs, v, hv, n⟩)
    · rw [if_neg c]; trivial
  have h2 := Submodule.finrank_mono le
  rw [← delta_eq JI] at h2
  have ne : J.Nonempty := by
    by_contra n
    rw [Finset.not_nonempty_iff_eq_empty] at n
    rw [n] at h2
    simp only [Delta, Finset.sdiff_empty, Nat.sub_self] at h2
    omega
  have := delta_lt hI J JI ne
  omega

/-- **At least `l + 1` sites.** -/
theorem card_gt {I : Finset (Finset V)} (hI : Irredundant T I) : rk T (rays I) + 1 ≤ I.card := by
  have ne : I.Nonempty := by
    obtain ⟨F, hF, -⟩ := hI.suff 0 (code T).zero_mem
    exact ⟨F, hF⟩
  have h := delta_lt hI I (Finset.Subset.refl I) ne
  have e : rk T (rays (I \ I)) = 0 := by rw [Finset.sdiff_self]; exact Nat.le_zero.1 ((rk_le_card _).trans (by simp [rays]))
  rw [Delta, e] at h
  omega

end SelectionCode
