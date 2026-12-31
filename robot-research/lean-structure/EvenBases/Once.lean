import EvenBases.High
import EvenBases.Rigid

/-!
# At most one even family, and independent bases (057zzam, corollary; 057zzap, section 4)

READ THIS.  With the searches as hypotheses: `corollary29` (through 29 rays the rank deficiency over two elements is at most one, and rays without a colouring have independent bases; only `OnePattern`);
`through31` (through 31 rays an even family is 18 bases on 27 rays or 20 bases on 30 rays, each ray twice, and there is at most one; also `NoFourfold`).

`outside`: a base outside the pattern contains two rays outside, so there are at most `C(m, 2)` of them for `m` rays outside.  `two_twenties`: two families of 20 bases with a sum of 20 bases are excluded
by the sum over their 30 bases.
-/

open scoped InnerProductSpace symmDiff
open TriangleRules Finset
open SevenAndThree (RealRays same noSquare)

-- this linter evaluates the 18 triples, which takes minutes
set_option linter.constructorNameAsVariable false

namespace EvenBases

variable {V : Type} [DecidableEq V] {x : V → E} {T S : Finset (Finset V)}

/-! ### Sums of even families -/

theorem mult_union (S T : Finset (Finset V)) (v : V) : mult (S ∪ T) v + mult (S ∩ T) v = mult S v + mult T v := by
  simp only [mult, filter_union, filter_inter_distrib]; exact card_union_add_card_inter _ _

theorem symm_card (S T : Finset (Finset V)) : (S ∆ T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have h := card_union_add_card_inter S T
  have : (S ∆ T).card + (S ∩ T).card = (S ∪ T).card := by
    rw [symmDiff_eq_sup_sdiff_inf]; exact card_sdiff_add_card_eq_card (inter_subset_union)
  omega

theorem mult_symm (S T : Finset (Finset V)) (v : V) : mult (S ∆ T) v + 2 * mult (S ∩ T) v = mult S v + mult T v := by
  have := symm_card (S.filter fun t => v ∈ t) (T.filter fun t => v ∈ t)
  rw [← filter_inter_distrib] at this
  have e : (S ∆ T).filter (fun t => v ∈ t) = (S.filter fun t => v ∈ t) ∆ (T.filter fun t => v ∈ t) := by
    ext t; simp only [mem_filter, mem_symmDiff]; tauto
  rw [mult, e]; exact this

/-- **The sum of two different even families is an even family.** -/
theorem EvenFamily.add (hS : EvenFamily x S) (hT : EvenFamily x T) (ne : S ≠ T) : EvenFamily x (S ∆ T) := by
  refine ⟨nonempty_iff_ne_empty.2 fun e => ne (symmDiff_eq_bot.1 e), fun t ht => ?_, fun v => ?_⟩
  · rcases mem_symmDiff.1 ht with h | h
    · exact hS.base t h.1
    · exact hT.base t h.1
  · have := mult_symm S T v
    obtain ⟨a, ha⟩ := hS.even v; obtain ⟨b, hb⟩ := hT.even v
    exact ⟨a + b - mult (S ∩ T) v, by omega⟩

/-! ### Bases outside the pattern -/

theorem U_mem (i : Fin 9) : U i ∈ eighteen := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
theorem W_mem (i : Fin 9) : W i ∈ eighteen := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
theorem joined_mem (p q : Label) (h : Joined p q) : ∃ s ∈ eighteen, p ∈ s ∧ q ∈ s := by
  obtain ⟨-, i, h | h⟩ := h
  · exact ⟨_, U_mem i, h⟩
  · exact ⟨_, W_mem i, h⟩
theorem label_mem (p : Label) : ∃ s ∈ eighteen, p ∈ s := by
  refine ⟨U p.1, U_mem _, ?_⟩
  obtain ⟨i, a⟩ := p; fin_cases a <;> simp [U]
theorem card_eighteen : eighteen.card = 18 := by decide +kernel

section
variable {f : Label → V} (inj : Function.Injective f)
include inj

theorem card_pattern : (eighteen.image (Finset.image f)).card = 18 := by rw [card_image_of_injective _ (image_injective inj), card_eighteen]

omit inj in
theorem used_pattern : used (eighteen.image (Finset.image f)) = univ.image f := by
  ext v; simp only [mem_used, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨s, -, rfl⟩, hv⟩; obtain ⟨p, -, e⟩ := mem_image.1 hv; exact ⟨p, e⟩
  · rintro ⟨p, rfl⟩; obtain ⟨s, hs, hp⟩ := label_mem p; exact ⟨_, ⟨s, hs, rfl⟩, mem_image_of_mem f hp⟩

theorem card_used_pattern : (used (eighteen.image (Finset.image f))).card = 27 := by rw [used_pattern, card_image_of_injective _ inj, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- In a placement the right angles between the rays of the pattern are those of the pattern. -/
theorem pattern_adj (hx : RealRays x) (h : ∀ t ∈ eighteen.image (Finset.image f), (orthGraph x).IsNClique 3 t) (p q : Label) : (orthGraph x).Adj (f p) (f q) ↔ Joined p q :=
  noFurther V x f hx inj (fun p q pq => by
    obtain ⟨s, hs, hp, hq⟩ := joined_mem p q pq
    exact ((h _ (mem_image_of_mem _ hs)).isClique (mem_image_of_mem f hp) (mem_image_of_mem f hq) fun e => pq.1 (inj e)).2) p q

/-- Another base contains at most one ray of the pattern. -/
theorem one_inside (hx : RealRays x) (h : ∀ t ∈ eighteen.image (Finset.image f), (orthGraph x).IsNClique 3 t) {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) (n : t ∉ eighteen.image (Finset.image f)) :
    2 ≤ (t \ used (eighteen.image (Finset.image f))).card := by
  have one : (t ∩ used (eighteen.image (Finset.image f))).card ≤ 1 := card_le_one.2 fun a ha b hb => by
    rw [used_pattern, mem_inter, mem_image] at ha hb
    obtain ⟨ha, p, -, rfl⟩ := ha; obtain ⟨hb, q, -, rfl⟩ := hb
    by_contra ne
    obtain ⟨s, hs, hp, hq⟩ := joined_mem p q ((pattern_adj inj hx h p q).1 (ht.isClique ha hb ne))
    have m := mem_image_of_mem (Finset.image f) hs
    exact n (same (noSquare hx.1 hx.2) ht (h _ m) ne ha hb (mem_image_of_mem f hp) (mem_image_of_mem f hq) ▸ m)
  have := card_sdiff_add_card_inter t (used (eighteen.image (Finset.image f)))
  rw [ht.card_eq] at this; omega

/-- **Bases outside the pattern**: at most one for each pair of rays outside. -/
theorem outside [Fintype V] (hx : RealRays x) (h : ∀ t ∈ eighteen.image (Finset.image f), (orthGraph x).IsNClique 3 t) (B : Finset (Finset V)) (hB : ∀ t ∈ B, (orthGraph x).IsNClique 3 t)
    (n : ∀ t ∈ B, t ∉ eighteen.image (Finset.image f)) : B.card ≤ (Fintype.card V - 27).choose 2 := by
  set P := used (eighteen.image (Finset.image f)) with hP
  have o : (univ \ P).card = Fintype.card V - 27 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, card_used_pattern inj]
  rw [← o, ← card_powersetCard]
  have d : (B : Set (Finset V)).PairwiseDisjoint fun t => powersetCard 2 (t \ P) := fun t ht t' ht' ne => disjoint_left.2 fun s hs hs' => ne (by
    rw [mem_powersetCard] at hs hs'
    obtain ⟨a, b, ab, rfl⟩ := card_eq_two.1 hs.2
    have m := fun {w} (hw : w ∈ ({a, b} : Finset V)) => (mem_sdiff.1 (hs.1 hw)).1
    have m' := fun {w} (hw : w ∈ ({a, b} : Finset V)) => (mem_sdiff.1 (hs'.1 hw)).1
    exact same (noSquare hx.1 hx.2) (hB t ht) (hB t' ht') ab (m (by simp)) (m (by simp)) (m' (by simp)) (m' (by simp)))
  calc B.card = ∑ t ∈ B, 1 := card_eq_sum_ones _
    _ ≤ ∑ t ∈ B, (powersetCard 2 (t \ P)).card := sum_le_sum fun t ht => by
      rw [card_powersetCard]; exact Nat.choose_pos (one_inside inj hx h (hB t ht) (n t ht))
    _ = (B.biUnion fun t => powersetCard 2 (t \ P)).card := (card_biUnion d).symm
    _ ≤ _ := card_le_card (biUnion_subset.2 fun t _ => powersetCard_mono (sdiff_subset_sdiff (subset_univ _) subset_rfl))

end

/-! ### Relations and even families -/

/-- The members with coefficient one. -/
def support (c : T → ZMod 2) : Finset (Finset V) := (T.attach.filter fun t => c t = 1).image Subtype.val

theorem zmod_two : ∀ a : ZMod 2, a = (if a = 1 then 1 else 0) := by decide

theorem mem_support (c : T → ZMod 2) (t : T) : t.1 ∈ support c ↔ c t = 1 := by
  simp only [support, mem_image, mem_filter, mem_attach, true_and]
  exact ⟨fun ⟨s, h, e⟩ => Subtype.ext e ▸ h, fun h => ⟨t, h, rfl⟩⟩

theorem mult_support (c : T → ZMod 2) (v : V) : ((mult (support c) v : ℕ) : ZMod 2) = (Fintype.linearCombination (ZMod 2) fun t : T => row t.1) c v := by
  rw [Fintype.linearCombination_apply, Finset.sum_apply, mult, support, filter_image, card_image_of_injective _ Subtype.val_injective, filter_filter, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, row]
  conv_rhs => rw [zmod_two (c t)]
  by_cases h1 : c t = 1 <;> by_cases h2 : v ∈ t.1 <;> simp [h1, h2]

/-- A relation that is not zero gives an even family. -/
theorem even_support (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) {c : T → ZMod 2} (hc : c ∈ relations T) (c0 : c ≠ 0) : EvenFamily x (support c) := by
  refine ⟨?_, fun t ht => ?_, fun v => ?_⟩
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 c0
    refine ⟨t.1, (mem_support c t).2 ?_⟩
    have := zmod_two (c t); by_contra k; rw [ite_eq_right k] at this; exact ht this
  · obtain ⟨s, -, rfl⟩ := mem_image.1 ht; exact hT _ s.2
  · have := mult_support c v
    rw [LinearMap.mem_ker.1 hc] at this
    exact (ZMod.natCast_eq_zero_iff_even).1 this

/-- If there is at most one even family, the rank deficiency is at most one. -/
theorem deficiency (one : ∀ S S', EvenFamily x S → EvenFamily x S' → S = S') (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) : Module.finrank (ZMod 2) (relations T) ≤ 1 := by
  by_cases h : ∃ c : relations T, c ≠ 0
  · obtain ⟨c, c0⟩ := h
    refine finrank_le_one c fun d => ?_
    by_cases d0 : d = 0
    · exact ⟨0, by rw [zero_smul, d0]⟩
    · refine ⟨1, ?_⟩
      rw [one_smul]
      have := one _ _ (even_support hT c.2 fun k => c0 (Subtype.ext k)) (even_support hT d.2 fun k => d0 (Subtype.ext k))
      refine Subtype.ext (funext fun t => ?_)
      have e : c.1 t = 1 ↔ d.1 t = 1 := by rw [← mem_support, ← mem_support, this]
      rw [zmod_two (c.1 t), zmod_two (d.1 t)]; simp only [e]
  · push Not at h
    have : Subsingleton (relations T) := ⟨fun a b => (h a).trans (h b).symm⟩
    rw [Module.finrank_zero_of_subsingleton]; exact zero_le_one

/-! ### Through 29 rays -/

section
variable [Fintype V]

theorem used_le (T : Finset (Finset V)) : (used T).card ≤ Fintype.card V := card_le_univ _

theorem pattern29 (one : OnePattern) (hx : RealRays x) (n : (used T).card ≤ 29) (h : EvenFamily x T) : IsPattern T := one V x T hx h n (twiceThrough29 V x T hx h n)

theorem unique29 (one : OnePattern) (hx : RealRays x) (n : Fintype.card V ≤ 29) (S S' : Finset (Finset V)) (h : EvenFamily x S) (h' : EvenFamily x S') : S = S' := by
  by_contra ne
  have D := h.add h' ne
  obtain ⟨f, fi, eD⟩ := pattern29 one hx ((used_le _).trans n) D
  obtain ⟨g, gi, eS⟩ := pattern29 one hx ((used_le _).trans n) h
  obtain ⟨g', gi', eS'⟩ := pattern29 one hx ((used_le _).trans n) h'
  have cD : (S ∆ S').card = 18 := by rw [eD]; exact card_pattern fi
  have a : (S' \ S).card ≤ (Fintype.card V - 27).choose 2 := by
    refine outside gi hx (eS ▸ h.base) (S' \ S) (fun t ht => h'.base t (mem_sdiff.1 ht).1) fun t ht => ?_
    rw [← eS]; exact (mem_sdiff.1 ht).2
  have b : (S \ S').card ≤ (Fintype.card V - 27).choose 2 := by
    refine outside gi' hx (eS' ▸ h'.base) (S \ S') (fun t ht => h.base t (mem_sdiff.1 ht).1) fun t ht => ?_
    rw [← eS']; exact (mem_sdiff.1 ht).2
  have c : (Fintype.card V - 27).choose 2 ≤ 1 := (Nat.choose_le_choose 2 (by omega : Fintype.card V - 27 ≤ 2)).trans (by decide)
  have : (S ∆ S').card ≤ (S \ S').card + (S' \ S).card := card_union_le _ _
  omega

/-- A proper three-colouring of the pattern: the kinds `A`, `B`, `C`. -/
def col (p : Label) : Fin 3 := p.2

theorem col_ne : ∀ p q : Label, Joined p q → col p ≠ col q := by decide +kernel
theorem col_all (s : Finset Label) (hs : s ∈ eighteen) (k : Fin 3) : ∃ p ∈ s, col p = k := by
  rcases mem_union.1 hs with h | h <;> obtain ⟨i, -, rfl⟩ := mem_image.1 h <;> fin_cases k
  · exact ⟨(i, 0), by simp [U], rfl⟩
  · exact ⟨(i, 1), by simp [U], rfl⟩
  · exact ⟨(i, 2), by simp [U], rfl⟩
  · exact ⟨(i, 0), by simp [W], rfl⟩
  · exact ⟨(i + 2, 1), by simp [W], rfl⟩
  · exact ⟨(i + 6, 2), by simp [W], rfl⟩

/-- **Rays without a colouring contain no pattern**, through 29 rays. -/
theorem not_ks (hx : IsKS x) (n : Fintype.card V ≤ 29) {f : Label → V} (inj : Function.Injective f) (h : ∀ t ∈ eighteen.image (Finset.image f), (orthGraph x).IsNClique 3 t) : False := by
  have rx : RealRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  -- a colour that every base outside the pattern meets
  have key : ∃ k : Fin 3, ∀ t, (orthGraph x).IsNClique 3 t → ∃ p, col p = k ∧ f p ∈ t := by
    have inside : ∀ (k : Fin 3) (t), t ∈ eighteen.image (Finset.image f) → ∃ p, col p = k ∧ f p ∈ t := fun k t ht => by
      obtain ⟨s, hs, rfl⟩ := mem_image.1 ht; obtain ⟨p, hp, e⟩ := col_all s hs k; exact ⟨p, e, mem_image_of_mem f hp⟩
    by_cases o : ∃ t, (orthGraph x).IsNClique 3 t ∧ t ∉ eighteen.image (Finset.image f)
    · obtain ⟨t, ht, no⟩ := o
      have : ∃ p, f p ∈ t := by
        by_contra k; push Not at k
        have s : t ⊆ univ \ used (eighteen.image (Finset.image f)) := fun v hv => mem_sdiff.2 ⟨mem_univ v, fun m => by
          rw [used_pattern] at m; obtain ⟨p, -, rfl⟩ := mem_image.1 m; exact k p hv⟩
        have := card_le_card s
        rw [card_sdiff_of_subset (subset_univ _), card_univ, card_used_pattern inj, ht.card_eq] at this; omega
      obtain ⟨p, hp⟩ := this
      refine ⟨col p, fun t' ht' => ?_⟩
      by_cases m : t' ∈ eighteen.image (Finset.image f)
      · exact inside _ t' m
      · have := outside inj rx h {t, t'} (fun s hs => by
            rcases mem_insert.1 hs with rfl | hs
            · exact ht
            · rw [mem_singleton.1 hs]; exact ht') (fun s hs => by
            rcases mem_insert.1 hs with rfl | hs
            · exact no
            · rw [mem_singleton.1 hs]; exact m)
        have c : (Fintype.card V - 27).choose 2 ≤ 1 := (Nat.choose_le_choose 2 (by omega : Fintype.card V - 27 ≤ 2)).trans (by decide)
        have := card_le_one.1 (this.trans c) t (by simp) t' (by simp)
        exact ⟨p, rfl, this ▸ hp⟩
    · push Not at o; exact ⟨0, fun t ht => inside 0 t (o t ht)⟩
  obtain ⟨k, hk⟩ := key
  obtain ⟨u, v, w, uv, uw, vw, a, b, c, hu, hv, hw⟩ := hx.uncolourable {v | ∃ p, col p = k ∧ f p = v} (by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ ne i
    exact col_ne p q ((pattern_adj inj rx h p q).1 ⟨ne, i⟩) (hp.trans hq.symm))
  obtain ⟨p, hp, m⟩ := hk {u, v, w} (SimpleGraph.is3Clique_iff.2 ⟨u, v, w, ⟨uv, a⟩, ⟨uw, b⟩, ⟨vw, c⟩, rfl⟩)
  rw [mem_insert, mem_insert, mem_singleton] at m
  rcases m with m | m | m
  · exact hu ⟨p, hp, m⟩
  · exact hv ⟨p, hp, m⟩
  · exact hw ⟨p, hp, m⟩

end

/-- **057zzam, corollary.** -/
theorem corollary29 (one : OnePattern) : Corollary29 := fun V _ _ x n hx T hT => by
  refine ⟨deficiency (unique29 one hx n) hT, fun ks => ?_⟩
  refine Fintype.linearIndependent_iff.2 fun c hc t => ?_
  by_contra ct
  have h := even_support hT (c := c) (LinearMap.mem_ker.2 ((Fintype.linearCombination_apply _ _ _).trans hc)) fun k => ct (congrFun k t)
  obtain ⟨f, inj, e⟩ := pattern29 one hx ((used_le _).trans n) h
  exact not_ks ks n inj (e ▸ h.base)

/-! ### Through 31 rays -/

theorem shape31 (one : OnePattern) (no4 : NoFourfold) (hx : RealRays x) (n : (used T).card ≤ 31) (h : EvenFamily x T) :
    (∀ v ∈ used T, mult T v = 2) ∧ (T.card = 18 ∧ (used T).card = 27 ∧ IsPattern T ∨ T.card = 20 ∧ (used T).card = 30) := by
  obtain ⟨a, b⟩ := rowsThrough31 V x T hx h n
  have q0 : numFour T = 0 := b.resolve_right fun k => no4 V x T hx h a k.1 k.2
  have two : ∀ v ∈ used T, mult T v = 2 := fun v hv => (a v hv).resolve_right fun k => notMem_empty v (card_eq_zero.1 q0 ▸ mem_filter.2 ⟨hv, k⟩)
  refine ⟨two, ?_⟩
  obtain ⟨y, u, -⟩ := unit_of hx h
  have e := three_mul u a
  by_cases n29 : (used T).card ≤ 29
  · obtain ⟨f, inj, rfl⟩ := one V x T hx h n29 two
    exact Or.inl ⟨card_pattern inj, card_used_pattern inj, f, inj, rfl⟩
  · right; omega

/-- **Two families of 20 bases with a sum of 20 bases** (057zzap, section 4): `U` is their union, 30 bases with every ray in two or three. -/
theorem two_twenties {U : Finset (Finset V)} (h : Unit x U) (c : U.card = 30) (n : (used U).card ≤ 31) (m : ∀ v ∈ used U, mult U v = 2 ∨ mult U v = 3) : False := by
  set L := (used U).filter fun v => mult U v = 2 with hL
  have e : 3 * U.card + L.card = 3 * (used U).card := by
    rw [← sum_mult h, hL, card_filter, card_eq_sum_ones, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    rcases m v hv with k | k <;> simp [k]
  have bad : (L ∪ L.biUnion (mates U)).card ≤ 15 := by
    refine (card_union_le _ _).trans ?_
    have : (L.biUnion (mates U)).card ≤ L.card * 4 := card_biUnion_le_card_mul _ _ _ fun v hv => by rw [h.card_mates, (mem_filter.1 hv).2]
    omega
  obtain ⟨v, hv, nb⟩ : ∃ v ∈ used U, v ∉ L ∪ L.biUnion (mates U) := by
    by_contra k; push Not at k
    have := card_le_card (fun v hv => k v hv : used U ⊆ L ∪ L.biUnion (mates U)); omega
  simp only [mem_union, mem_biUnion, not_or, not_exists, not_and] at nb
  have three : ∀ w ∈ used U, w ∉ L → mult U w = 3 := fun w hw k => (m w hw).resolve_left fun a => k (mem_filter.2 ⟨hw, a⟩)
  have v3 := three v hv nb.1
  have o : (outer U v).card = 12 := by
    rw [h.card_outer, sum_congr rfl fun y hy => (by rw [three y (used_of_mate hy) fun k => nb.2 y k (mates_symm hy)] : mult U y - 1 = 2), sum_const, h.card_mates, v3]; rfl
  have s := h.split hv
  have z := h.sum_ends v
  have p1 : ∀ w, ⟪x v, x w⟫_ℝ ^ 2 ≤ 1 := fun w => by
    have := abs_real_inner_le_norm (x v) (x w); rw [h.one, h.one, one_mul] at this
    exact (sq_le_one_iff_abs_le_one _).2 this
  have low : ∑ w ∈ ends U v, (3 * ⟪x v, x w⟫_ℝ ^ 2 - (if w ∈ L then 1 else 0)) ≤ ∑ w ∈ ends U v, (mult U w : ℝ) * ⟪x v, x w⟫_ℝ ^ 2 := by
    refine sum_le_sum fun w hw => ?_
    obtain ⟨t, ht, k⟩ := mem_biUnion.1 hw
    have wu : w ∈ used U := mem_used.2 ⟨t, (mem_filter.1 ht).1, (mem_sdiff.1 k).1⟩
    by_cases l : w ∈ L
    · rw [ite_eq_left l, (mem_filter.1 l).2]; push_cast; linarith [p1 w]
    · rw [ite_eq_right l, three w wu l]; push_cast; linarith
  rw [sum_sub_distrib, ← mul_sum, z, o, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at low
  have l3 : (((ends U v).filter fun w => w ∈ L).card : ℝ) ≤ 3 := by
    have : ((ends U v).filter fun w => w ∈ L).card ≤ L.card := card_le_card fun w hw => (mem_filter.1 hw).2
    exact_mod_cast (by omega : ((ends U v).filter fun w => w ∈ L).card ≤ 3)
  have rest : 0 ≤ ∑ w ∈ ((used U).erase v) \ ends U v, (mult U w : ℝ) * ⟪x v, x w⟫_ℝ ^ 2 := sum_nonneg fun w _ => by positivity
  rw [v3, c] at s; push_cast at s low
  linarith

theorem no_eighteen [Fintype V] (one : OnePattern) (no4 : NoFourfold) (hx : RealRays x) (n : Fintype.card V ≤ 31) {S S' : Finset (Finset V)} (h : EvenFamily x S) (h' : EvenFamily x S') (ne : S ≠ S') : S.card ≠ 18 := fun c => by
  have a1 := (shape31 one no4 hx ((used_le _).trans n) h).2
  have a2 := (shape31 one no4 hx ((used_le _).trans n) h').2.imp And.left And.left
  have a3 := (shape31 one no4 hx ((used_le _).trans n) (h.add h' ne)).2.imp And.left And.left
  obtain ⟨f, inj, e⟩ : IsPattern S := by rcases a1 with a | a; exacts [a.2.2, by omega]
  have o : (S' \ S).card ≤ (Fintype.card V - 27).choose 2 := by
    refine outside inj hx (e ▸ h.base) (S' \ S) (fun t ht => h'.base t (mem_sdiff.1 ht).1) fun t ht => ?_
    rw [← e]; exact (mem_sdiff.1 ht).2
  have c6 : (Fintype.card V - 27).choose 2 ≤ 6 := (Nat.choose_le_choose 2 (by omega : Fintype.card V - 27 ≤ 4)).trans (by decide)
  have k1 := symm_card S S'
  have k2 : (S' \ S).card + (S ∩ S').card = S'.card := by rw [inter_comm]; exact card_sdiff_add_card_inter _ _
  omega

theorem unique31 [Fintype V] (one : OnePattern) (no4 : NoFourfold) (hx : RealRays x) (n : Fintype.card V ≤ 31) (S S' : Finset (Finset V)) (h : EvenFamily x S) (h' : EvenFamily x S') : S = S' := by
  by_contra ne
  have D := h.add h' ne
  have a1 := shape31 one no4 hx ((used_le _).trans n) h
  have a2 := shape31 one no4 hx ((used_le _).trans n) h'
  have a3 := shape31 one no4 hx ((used_le _).trans n) D
  have g1 := a1.2.imp And.left And.left; have g2 := a2.2.imp And.left And.left; have g3 := a3.2.imp And.left And.left
  have b1 := no_eighteen one no4 hx n h h' ne
  have b2 := no_eighteen one no4 hx n h' h (Ne.symm ne)
  have b3 := no_eighteen one no4 hx n D h fun k => h'.nonempty.ne_empty (symmDiff_eq_left.1 k)
  have k1 := symm_card S S'
  have k2 := card_union_add_card_inter S S'
  obtain ⟨y, y1, y2, e⟩ := exists_unit hx
  have two : ∀ {R : Finset (Finset V)}, (∀ v ∈ used R, mult R v = 2) → ∀ v, mult R v = 0 ∨ mult R v = 2 := fun {R} r v => by
    by_cases k : v ∈ used R
    · exact Or.inr (r v k)
    · exact Or.inl (not_not.1 fun a => k (mult_pos.2 a))
  refine two_twenties (x := y) (U := S ∪ S') ⟨y1, y2.2, fun t ht => e ▸ (mem_union.1 ht).elim (h.base t) (h'.base t)⟩ (by omega) ((used_le _).trans n) fun v hv => ?_
  have q := mult_pos.1 hv
  have m1 := mult_union S S' v; have m2 := mult_symm S S' v
  have r1 := two a1.1 v; have r2 := two a2.1 v; have r3 := two a3.1 v
  have i1 : mult (S ∩ S') v ≤ mult S v := card_le_card (filter_subset_filter _ inter_subset_left)
  have i2 : mult (S ∩ S') v ≤ mult S' v := card_le_card (filter_subset_filter _ inter_subset_right)
  omega

/-- **057zzap, sections 1 and 4.** -/
theorem through31 (one : OnePattern) (no4 : NoFourfold) : Through31 := fun V _ _ x n hx => by
  refine ⟨fun T h => ?_, unique31 one no4 hx n, fun T hT => deficiency (unique31 one no4 hx n) hT⟩
  obtain ⟨a, b⟩ := shape31 one no4 hx ((used_le _).trans n) h
  exact ⟨a, b.imp (fun k => ⟨k.1, k.2.1⟩) id⟩

end EvenBases
