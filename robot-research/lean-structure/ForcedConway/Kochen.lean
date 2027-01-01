import ForcedConway.Search
import ForcedConway.Values

/-!
# The lists of Conway and Kochen (056bp42, section 2), by the kernel

`lists_ck`: among the bases of Conway and Kochen, nine have at most 31 pairs in contact and ten at most 38; 31 only for the four lists, 38 only for the ten; `E = 24` and `25`.  All 24310 and 19448 sublists of the
17 bases are tried by the kernel (`nine_with`, `nine_without`, `ten_with`, `ten_without`: a search `go` that adds one base at a time, proved correct in `go_sound`).  `lists_of_isCK`: the same for any rays that are those of Conway and Kochen up to an orthogonal transformation.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace ForcedConway

open Exchange.Examples

/-! ### The kernel computations -/

/-- Every orthogonal triple of rays of Conway and Kochen is one of the 17 bases. -/
theorem all_bases : ∀ a b c : Fin 31, dot (z a) (z b) = 0 → dot (z a) (z c) = 0 → dot (z b) (z c) = 0 → ∃ t : Fin 17, (∃ p, base17 t p = a) ∧ (∃ p, base17 t p = b) ∧ (∃ p, base17 t p = c) := by decide +kernel

theorem base17_inj : ∀ t, Function.Injective (base17 t) := by decide +kernel

/-! ### From a list of bases to a set of numbers -/

section
variable {V : Type} {n m : ℕ} {x : V → E} {e : Fin n → Fin 3 → V} {e' : Fin m → Fin 3 → V}

theorem marked_of_sets {i j : Fin n} {i' j' : Fin m} (hi : StrongLinks.setOf e i = StrongLinks.setOf e' i') (hj : StrongLinks.setOf e j = StrongLinks.setOf e' j') (h : Marked x e i j) : Marked x e' i' j' := by
  rcases h with ⟨a, b, k⟩ | no
  · obtain ⟨a', ha⟩ := StrongLinks.mem_setOf.1 (hi ▸ StrongLinks.mem_setOf.2 ⟨a, rfl⟩ : e i a ∈ StrongLinks.setOf e' i')
    obtain ⟨b', hb⟩ := StrongLinks.mem_setOf.1 (hj ▸ StrongLinks.mem_setOf.2 ⟨b, rfl⟩ : e j b ∈ StrongLinks.setOf e' j')
    exact Or.inl ⟨a', b', by rw [ha, hb, k]⟩
  · refine Or.inr fun a' b' => ?_
    obtain ⟨a, ha⟩ := StrongLinks.mem_setOf.1 (hi ▸ StrongLinks.mem_setOf.2 ⟨a', rfl⟩ : e' i' a' ∈ StrongLinks.setOf e i)
    obtain ⟨b, hb⟩ := StrongLinks.mem_setOf.1 (hj ▸ StrongLinks.mem_setOf.2 ⟨b', rfl⟩ : e' j' b' ∈ StrongLinks.setOf e j)
    rw [← ha, ← hb]; exact no a b

theorem marked_iff_sets {i j : Fin n} {i' j' : Fin m} (hi : StrongLinks.setOf e i = StrongLinks.setOf e' i') (hj : StrongLinks.setOf e j = StrongLinks.setOf e' j') : Marked x e i j ↔ Marked x e' i' j' :=
  ⟨marked_of_sets hi hj, marked_of_sets hi.symm hj.symm⟩

theorem witness_of_sets (hb : baseSet e ⊆ baseSet e') {s : Sym2 V} {p : Fin n × Fin n} (w : Witness x e s p) : ∃ p', Witness x e' s p' := by
  obtain ⟨-, ns, a, b, rfl, zz⟩ := w
  obtain ⟨i', -, hi⟩ := mem_image.1 (hb (mem_image.2 ⟨p.1, mem_univ _, rfl⟩))
  obtain ⟨j', -, hj⟩ := mem_image.1 (hb (mem_image.2 ⟨p.2, mem_univ _, rfl⟩))
  obtain ⟨a', ha⟩ := StrongLinks.mem_setOf.1 (hi ▸ StrongLinks.mem_setOf.2 ⟨a, rfl⟩ : e p.1 a ∈ StrongLinks.setOf e' i')
  obtain ⟨b', hb'⟩ := StrongLinks.mem_setOf.1 (hj ▸ StrongLinks.mem_setOf.2 ⟨b, rfl⟩ : e p.2 b ∈ StrongLinks.setOf e' j')
  have ns' : ¬Share e' i' j' := fun ⟨c, d, k⟩ => by
    obtain ⟨c0, hc⟩ := StrongLinks.mem_setOf.1 (hi ▸ StrongLinks.mem_setOf.2 ⟨c, rfl⟩ : e' i' c ∈ StrongLinks.setOf e p.1)
    obtain ⟨d0, hd⟩ := StrongLinks.mem_setOf.1 (hj ▸ StrongLinks.mem_setOf.2 ⟨d, rfl⟩ : e' j' d ∈ StrongLinks.setOf e p.2)
    exact ns ⟨c0, d0, by rw [hc, hd, k]⟩
  have ne : i' ≠ j' := fun k => ns' (by rw [k]; exact ⟨0, 0, rfl⟩)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨(i', j'), lt, ns', a', b', by rw [ha, hb'], by rw [ha, hb']; exact zz⟩
  · exact ⟨(j', i'), gt, fun ⟨c, d, k⟩ => ns' ⟨d, c, k.symm⟩, b', a', by rw [ha, hb']; exact Sym2.eq_swap, by rw [ha, hb', real_inner_comm]; exact zz⟩

/-- **`E` depends only on the set of bases.** -/
theorem contacts_of_sets (hb : baseSet e = baseSet e') : contacts x e = contacts x e' := by
  ext s
  rw [mem_contacts, mem_contacts]
  exact ⟨fun ⟨p, w⟩ => witness_of_sets hb.subset w, fun ⟨p, w⟩ => witness_of_sets hb.symm.subset w⟩

end

/-! ### Lists of bases of Conway and Kochen -/

theorem ck_rays : RealRays ck := ⟨ck_isKS.ne_zero, ck_isKS.not_parallel⟩

theorem ck_marked (a b : Fin 17) : ¬Marked ck base17 a b ↔ lk a b = true := by
  unfold Marked Share lk
  simp only [ne_eq, ck_orth, decide_eq_true_eq]
  push Not
  exact Iff.rfl

variable {n : ℕ} {e : Fin n → Fin 3 → Fin 31}

/-- Each base of a list is one of the 17. -/
theorem base_index (h : Bases ck e) (i : Fin n) : ∃ t, StrongLinks.setOf e i = StrongLinks.setOf base17 t := by
  have d : ∀ a b, a ≠ b → dot (z (e i a)) (z (e i b)) = 0 := fun a b ab => ck_orth.1 (h.base i a b ab)
  obtain ⟨t, h0, h1, h2⟩ := all_bases (e i 0) (e i 1) (e i 2) (d 0 1 (by decide)) (d 0 2 (by decide)) (d 1 2 (by decide))
  refine ⟨t, eq_of_subset_of_card_le (fun v hv => ?_) ?_⟩
  · obtain ⟨a, rfl⟩ := StrongLinks.mem_setOf.1 hv
    refine StrongLinks.mem_setOf.2 ?_
    have three : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases three a with rfl | rfl | rfl
    exacts [h0, h1, h2]
  · unfold StrongLinks.setOf
    convert ((card_image_of_injective univ (base17_inj t)).trans (card_image_of_injective univ (h.inj i)).symm).le

/-- A set of numbers below 17 is a sublist of `0, ..., 16`. -/
theorem to_list (T : Finset ℕ) (hT : T ⊆ range 17) : ∃ l ∈ List.sublistsLen T.card (List.range 17), T.val = (l : Multiset ℕ) := by
  have le : T.val ≤ (range 17).val := val_le_iff.2 hT
  have u : (range 17).val = ((List.range 17 : List ℕ) : Multiset ℕ) := rfl
  have : T.val ∈ Multiset.powersetCard T.card (range 17).val := Multiset.mem_powersetCard.2 ⟨le, rfl⟩
  rw [u, Multiset.powersetCard_coe, Multiset.mem_coe, List.mem_map] at this
  obtain ⟨l, hl, k⟩ := this
  exact ⟨l, hl, k.symm⟩

theorem sum_list {T : Finset ℕ} {l : List ℕ} (hl : T.val = (l : Multiset ℕ)) (g : ℕ → ℕ) : ∑ a ∈ T, g a = (l.map g).sum := by
  rw [sum_eq_multiset_sum, hl, Multiset.map_coe, Multiset.sum_coe]

/-- The bases of the list `m`. -/
def setOfList (m : List ℕ) : Finset (Fin 17) := univ.filter fun a => a.val ∈ m

/-- **`J` of a list of `k + 1` bases of Conway and Kochen**, from the search `go`. -/
theorem J_of_go {B : ℕ} {L : List (List ℕ)} {k : ℕ} {e : Fin (k + 1) → Fin 3 → Fin 31} (h : Bases ck e) (h1 : go B L items k [0] 0 = true) (h2 : go B L items (k + 1) [] 0 = true) :
    ∃ S : Finset (Fin 17), baseSet e = S.image (StrongLinks.setOf base17) ∧ (touching ck e).card ≤ B ∧ ((touching ck e).card = B → ∃ m ∈ L, S = setOfList m) := by
  choose f hf using base_index h
  have finj : Function.Injective f := fun i j k => h.different (by rw [hf i, hf j, k])
  let S := univ.image f
  let T : Finset ℕ := S.image Fin.val
  have cT : T.card = k + 1 := by rw [card_image_of_injective _ Fin.val_injective, card_image_of_injective _ finj, card_univ, Fintype.card_fin]
  obtain ⟨l, hl, lT⟩ := to_list T fun a ha => by obtain ⟨b, -, rfl⟩ := mem_image.1 ha; exact mem_range.2 b.2
  rw [cT, ← items_fst] at hl
  have lT' : T.val = ((l.reverse : List ℕ) : Multiset ℕ) := by rw [lT, Multiset.coe_reverse]
  have mem : ∀ a, a ∈ l.reverse ↔ a ∈ T := fun a => by rw [← mem_val, lT', Multiset.mem_coe]
  have lt : ∀ a ∈ l.reverse, a < 17 := fun a ha => by obtain ⟨b, -, rfl⟩ := mem_image.1 ((mem a).1 ha); exact b.2
  have J : 2 * (touching ck e).card = 2 * pc l.reverse := by
    have c : (univ.filter fun p : Fin (k + 1) × Fin (k + 1) => ¬Marked ck e p.1 p.2).card = ((S ×ˢ S).filter fun p => (rows.getD p.1 0).testBit p.2 = true).card := by
      have key : ∀ i j, ¬Marked ck e i j ↔ (rows.getD (f i) 0).testBit (f j) = true := fun i j => by
        rw [marked_iff_sets (x := ck) (hf i) (hf j), ck_marked, lk_rows]
      refine card_bij (fun p _ => (f p.1, f p.2)) (fun p hp => ?_) (fun p _ p' _ k => ?_) (fun p hp => ?_)
      · exact mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩, (key _ _).1 (mem_filter.1 hp).2⟩
      · simp only [Prod.mk.injEq] at k
        exact Prod.ext (finj k.1) (finj k.2)
      · obtain ⟨hp, t⟩ := mem_filter.1 hp
        obtain ⟨h1, h2⟩ := mem_product.1 hp
        obtain ⟨i, -, hi⟩ := mem_image.1 h1; obtain ⟨j, -, hj⟩ := mem_image.1 h2
        exact ⟨(i, j), mem_filter.2 ⟨mem_univ _, (key i j).2 (by rw [hi, hj]; exact t)⟩, by rw [hi, hj]⟩
    rw [← card_ordered, c, card_filter, sum_product, ← dbl_eq _ lt]
    have e1 : ∀ g : ℕ → ℕ, ∑ a ∈ S, g a.val = ∑ a ∈ T, g a := fun g => (sum_image fun a _ b _ k => Fin.val_injective k).symm
    rw [e1 fun a => ∑ b ∈ S, if (rows.getD a 0).testBit b.val = true then 1 else 0, sum_list lT']
    congr 1
    refine List.map_congr_left fun a _ => ?_
    rw [e1 fun b => if (rows.getD a 0).testBit b = true then 1 else 0, sum_list lT']
  have g := go_sound (B := B) (L := L) _ (k + 1) [] items_rows (go_all h1 h2) l hl
  rw [List.append_nil] at g
  refine ⟨S, ?_, by omega, fun JB => ?_⟩
  · unfold baseSet
    ext t; simp only [mem_image, mem_univ, true_and, S, hf, exists_exists_eq_and]
  · refine ⟨l.reverse, g.2 (by omega), ?_⟩
    ext a
    rw [setOfList, mem_filter, mem]
    exact ⟨fun ha => ⟨mem_univ _, mem_image_of_mem _ ha⟩, fun ha => by obtain ⟨b, hb, k⟩ := mem_image.1 ha.2; rwa [← Fin.val_injective k]⟩

/-! ### The five lists -/

theorem ck_bases {e : Fin n → Fin 3 → Fin 31} (h1 : ∀ i a b, a ≠ b → e i a ≠ e i b ∧ dot (z (e i a)) (z (e i b)) = 0) (h2 : ∀ i j, i ≠ j → ∃ a, ∀ b, e i a ≠ e j b) : Bases ck e where
  rays := ck_rays
  inj i a b k := by by_contra ab; exact (h1 i a b ab).1 k
  base i a b ab := ck_orth.2 (h1 i a b ab).2
  different i j k := by
    by_contra ij
    obtain ⟨a, ha⟩ := h2 i j ij
    have : e i a ∈ StrongLinks.setOf e j := by rw [← k]; exact StrongLinks.mem_setOf.2 ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := StrongLinks.mem_setOf.1 this
    exact ha b hb.symm

theorem b10_bases : Bases ck b10 := ck_bases bases10.1 bases10.2
theorem b9_bases (k : Fin 10) : Bases ck (b9 k) := b10_bases.sub Fin.succAbove_right_injective

theorem contacts_eq (e : Fin n → Fin 3 → Fin 31) : contacts ck e = wit e := by
  ext s
  rw [mem_contacts]
  unfold wit Witness Share
  simp only [mem_image, mem_filter, mem_univ, true_and, ck_orth, Prod.exists, not_exists]
  constructor
  · rintro ⟨i, j, lt, ns, a, b, rfl, zz⟩
    exact ⟨i, a, j, b, ⟨lt, fun a b => ns a b, zz⟩, rfl⟩
  · rintro ⟨i, a, j, b, ⟨lt, ns, zz⟩, rfl⟩
    exact ⟨i, j, lt, fun a b => ns a b, a, b, rfl, zz⟩

theorem ck_touching (e : Fin n → Fin 3 → Fin 31) :
    touching ck e = tch e := by
  ext p
  rw [mem_touching, tch, mem_filter]
  unfold Marked Share
  simp only [ne_eq, ck_orth, mem_univ, true_and]
  push Not
  exact Iff.rfl

theorem same_sets {e : Fin n → Fin 3 → Fin 31} {S : Finset (Fin 17)} (h : same e S) : baseSet e = S.image (StrongLinks.setOf base17) := by
  have eq : ∀ i t, ((∀ a, ∃ b, base17 t b = e i a) ∧ ∀ b, ∃ a, e i a = base17 t b) → StrongLinks.setOf base17 t = StrongLinks.setOf e i := fun i t k => by
    ext v; rw [StrongLinks.mem_setOf, StrongLinks.mem_setOf]
    exact ⟨fun ⟨b, hb⟩ => hb ▸ k.2 b, fun ⟨a, ha⟩ => ha ▸ k.1 a⟩
  ext t; unfold baseSet; simp only [mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    obtain ⟨t, ht, k⟩ := h.1 i; exact ⟨t, ht, eq i t k⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨i, k⟩ := h.2 t ht; exact ⟨i, mem_univ _, (eq i t k).symm⟩

theorem b9_values : ∀ S ∈ nines, baseSet (b9 (del S)) = S.image (StrongLinks.setOf base17) ∧ (touching ck (b9 (del S))).card = 31 ∧ (contacts ck (b9 (del S))).card = 24 := fun S hS =>
  ⟨same_sets (same9 S hS), by rw [ck_touching]; exact tch9 S hS, by rw [contacts_eq]; exact wit9 _ (del_mem S hS)⟩

theorem b10_values : baseSet b10 = ten.image (StrongLinks.setOf base17) ∧ (touching ck b10).card = 38 ∧ (contacts ck b10).card = 25 :=
  ⟨same_sets same10, by rw [ck_touching]; exact tch10, by rw [contacts_eq]; exact wit10⟩

/-- **Nine bases of Conway and Kochen.** -/
theorem nine_ck {e : Fin 9 → Fin 3 → Fin 31} (h : Bases ck e) :
    (touching ck e).card ≤ 31 ∧ ((touching ck e).card = 31 → (∃ S ∈ nines, baseSet e = S.image (StrongLinks.setOf base17)) ∧ (contacts ck e).card = 24) := by
  obtain ⟨S, bS, le, eq⟩ := J_of_go h nine_with nine_without
  refine ⟨le, fun J31 => ?_⟩
  obtain ⟨m, hm, rfl⟩ := eq J31
  have Sn : setOfList m ∈ nines := by convert L9_mem m hm; ext a; simp [setOfList]
  refine ⟨⟨_, Sn, bS⟩, ?_⟩
  rw [contacts_of_sets (e' := b9 (del (setOfList m))) (bS.trans (b9_values _ Sn).1.symm)]
  exact (b9_values _ Sn).2.2

/-- **Ten bases of Conway and Kochen.** -/
theorem ten_ck {e : Fin 10 → Fin 3 → Fin 31} (h : Bases ck e) :
    (touching ck e).card ≤ 38 ∧ ((touching ck e).card = 38 → baseSet e = ten.image (StrongLinks.setOf base17) ∧ (contacts ck e).card = 25) := by
  obtain ⟨S, bS, le, eq⟩ := J_of_go h ten_with ten_without
  refine ⟨le, fun J38 => ?_⟩
  obtain ⟨m, hm, rfl⟩ := eq J38
  rw [show setOfList m = ten by convert L10_mem m hm; ext a; simp [setOfList]] at bS
  refine ⟨bS, ?_⟩
  rw [contacts_of_sets (e' := b10) (bS.trans b10_values.1.symm)]
  exact b10_values.2.2

/-! ### Any rays that are those of Conway and Kochen -/

section
variable {V : Type} {x : V → E} {σ : V ≃ Fin 31} {e : Fin n → Fin 3 → V}

theorem angle_ck (h : IsCKBy x σ) (u v : V) : ⟪ck (σ u), ck (σ v)⟫_ℝ = 0 ↔ ⟪x u, x v⟫_ℝ = 0 := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨c, c0, hc⟩ := hU u; obtain ⟨d, d0, hd⟩ := hU v
  rw [hc, hd, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map]
  simp [c0, d0]

theorem setOf_ck (i : Fin n) : StrongLinks.setOf (fun i a => σ (e i a)) i = (StrongLinks.setOf e i).image σ := by
  ext v; rw [mem_image, StrongLinks.mem_setOf]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨_, StrongLinks.mem_setOf.2 ⟨a, rfl⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩; obtain ⟨a, rfl⟩ := StrongLinks.mem_setOf.1 hw; exact ⟨a, rfl⟩

theorem back_forth (t : Finset V) : (t.image σ).image σ.symm = t := by ext v; simp

theorem mem_baseSet {W : Type} {f : Fin n → Fin 3 → W} {t : Finset W} : t ∈ baseSet f ↔ ∃ i, StrongLinks.setOf f i = t := by unfold baseSet; simp

/-- The same set of bases, written for `x` and for `ck`. -/
theorem baseSet_back {S : Finset (Fin 17)} (h : baseSet (fun i a => σ (e i a)) = S.image (StrongLinks.setOf base17)) : baseSet e = ckBases σ S := by
  have mem : ∀ u, u ∈ baseSet (fun i a => σ (e i a)) ↔ ∃ t ∈ S, StrongLinks.setOf base17 t = u := fun u => by rw [h, mem_image]
  ext t; unfold ckBases; rw [mem_baseSet, mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨t, ht, k⟩ := (mem _).1 (mem_baseSet.2 ⟨i, rfl⟩)
    exact ⟨t, ht, by rw [k, setOf_ck, back_forth]⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨i, k⟩ := mem_baseSet.1 ((mem _).2 ⟨t, ht, rfl⟩)
    exact ⟨i, by rw [← k, setOf_ck, back_forth]⟩

theorem bases_ck (h : IsCKBy x σ) (b : Bases x e) : Bases ck (fun i a => σ (e i a)) where
  rays := ck_rays
  inj i := σ.injective.comp (b.inj i)
  base i a c ac := (angle_ck h _ _).2 (b.base i a c ac)
  different i j k := b.different (by rw [setOf_ck, setOf_ck] at k; exact image_injective σ.injective k)

theorem touching_ck (h : IsCKBy x σ) : touching ck (fun i a => σ (e i a)) = touching x e := by
  ext p; rw [mem_touching, mem_touching]
  unfold Marked Share
  simp only [ne_eq, angle_ck h, σ.injective.eq_iff]

theorem contacts_ck (h : IsCKBy x σ) : (contacts ck (fun i a => σ (e i a))).card = (contacts x e).card := by
  have : contacts ck (fun i a => σ (e i a)) = (contacts x e).image (Sym2.map σ) := by
    ext s
    rw [mem_image, mem_contacts]
    constructor
    · rintro ⟨p, lt, ns, a, b, rfl, zz⟩
      exact ⟨s(e p.1 a, e p.2 b), mem_contacts.2 ⟨p, lt, fun ⟨c, d, k⟩ => ns ⟨c, d, congrArg σ k⟩, a, b, rfl, (angle_ck h _ _).1 zz⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨p, lt, ns, a, b, rfl, zz⟩ := mem_contacts.1 hs
      exact ⟨p, lt, fun ⟨c, d, k⟩ => ns ⟨c, d, σ.injective k⟩, a, b, rfl, (angle_ck h _ _).2 zz⟩
  rw [this, card_image_of_injective _ (Sym2.map.injective σ.injective)]

/-- A list of bases of Conway and Kochen, read in `x`. -/
theorem read_back (h : IsCKBy x σ) (r : RealRays x) {d : Fin n → Fin 3 → Fin 31} (b : Bases ck d) {S : Finset (Fin 17)} (hS : baseSet d = S.image (StrongLinks.setOf base17)) :
    ∃ e : Fin n → Fin 3 → V, Bases x e ∧ baseSet e = ckBases σ S ∧ (touching x e).card = (touching ck d).card := by
  have e1 : (fun i a => σ (σ.symm (d i a))) = d := by ext i a; simp
  refine ⟨fun i a => σ.symm (d i a), ⟨r, fun i => σ.symm.injective.comp (b.inj i), fun i a c ac => ?_, fun i j k => b.different ?_⟩, baseSet_back (by rw [e1]; exact hS), ?_⟩
  · rw [← angle_ck h]; simpa using b.base i a c ac
  · have := congrArg (fun t : Finset V => t.image σ) k
    simp only [← setOf_ck] at this; rwa [e1] at this
  · rw [← touching_ck h, e1]

/-- **The lists of Conway and Kochen.** -/
theorem lists_of_isCK (r : RealRays x) (h : IsCKBy x σ) : KochenLists x σ := by
  refine ⟨fun e b => ?_, fun e b => ?_, fun S hS => ?_, ?_⟩
  · have k := nine_ck (bases_ck h b)
    rw [touching_ck h, contacts_ck h] at k
    exact ⟨k.1, fun J => ⟨by obtain ⟨S, h1, h2⟩ := (k.2 J).1; exact ⟨S, h1, baseSet_back h2⟩, (k.2 J).2⟩⟩
  · have k := ten_ck (bases_ck h b)
    rw [touching_ck h, contacts_ck h] at k
    exact ⟨k.1, fun J => ⟨baseSet_back (k.2 J).1, (k.2 J).2⟩⟩
  · obtain ⟨e, h1, h2, h3⟩ := read_back h r (b9_bases (del S)) (b9_values S hS).1
    exact ⟨e, h1, h2, h3.trans (b9_values S hS).2.1⟩
  · obtain ⟨e, h1, h2, h3⟩ := read_back h r b10_bases b10_values.1
    exact ⟨e, h1, h2, h3.trans b10_values.2.1⟩
end

end ForcedConway
