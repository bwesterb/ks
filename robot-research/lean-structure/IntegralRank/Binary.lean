import IntegralRank.Factor
import EvenBases.Once

/-!
# Binary and real rank (057zzau, section 1)

READ THIS.  From the searches of 057zzam, 057zzap (`OnePattern`, `NoFourfold`) and the list of 057zzau (`Twenties`): `binaryRank`: through 31 rays the rank over two elements is the real rank, except for the
dodecahedron; `realRelations`: a real dependence is a multiple of the difference of two partitions; `equalAbs`: so its coefficients have equal absolute values (this is a hypothesis in `ModularRank`).
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used EvenFamily Label U W eighteen IsPattern OnePattern NoFourfold relations support mem_support even_support deficiency mem_used mult_pos)
open EvenBases.Dodecahedron (twenty)
open ModularRank

-- this linter evaluates the bases, which takes minutes
set_option linter.constructorNameAsVariable false

namespace IntegralRank

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

/-! ### Even families -/

theorem mult_image {L : Type} [DecidableEq L] {f : L → V} (inj : Function.Injective f) (A : Finset (Finset L)) (p : L) : mult (A.image (Finset.image f)) (f p) = mult A p := by
  rw [mult, filter_image, card_image_of_injective _ (image_injective inj), mult]
  congr 1; ext t; simp only [mem_filter, mem_image]
  exact and_congr_right fun _ => ⟨fun ⟨q, h, e⟩ => inj e ▸ h, fun h => ⟨p, h, rfl⟩⟩

theorem mult_U : ∀ p : Label, mult (univ.image U) p = 1 := by decide +kernel
theorem mult_W : ∀ p : Label, mult (univ.image W) p = 1 := by decide +kernel
theorem disjoint_UW : ∀ i j : Fin 9, U i ≠ W j := by decide +kernel

theorem pattern_two (h : IsPattern T) : TwoPartitions T := by
  obtain ⟨f, inj, rfl⟩ := h
  refine ⟨(univ.image U).image (Finset.image f), (univ.image W).image (Finset.image f), ?_, by rw [← image_union]; rfl, fun v hv => ?_⟩
  · refine (disjoint_image (image_injective inj)).2 (disjoint_left.2 fun t h1 h2 => ?_)
    obtain ⟨i, -, rfl⟩ := mem_image.1 h1; obtain ⟨j, -, e⟩ := mem_image.1 h2; exact disjoint_UW i j e.symm
  · rw [EvenBases.used_pattern] at hv; obtain ⟨p, -, rfl⟩ := mem_image.1 hv
    exact ⟨(mult_image inj _ p).trans (mult_U p), (mult_image inj _ p).trans (mult_W p)⟩

/-- **The shape of an even family**: two partitions or the dodecahedron. -/
theorem even_shape [Fintype V] (one : OnePattern) (no4 : NoFourfold) (tw : Twenties) (hx : RealRays x) (n : Fintype.card V ≤ 31) (h : EvenFamily x T) : TwoPartitions T ∨ IsDodecahedral T := by
  obtain ⟨m, ⟨-, -, p⟩ | ⟨a, b⟩⟩ := EvenBases.shape31 one no4 hx ((card_le_univ _).trans n) h
  · exact Or.inl (pattern_two p)
  · exact tw V x T hx h a b m

/-! ### Real relations -/

/-- The relations between the rows over a field. -/
def ker (K : Type) [Field K] (T : Finset (Finset V)) : Submodule K (T → K) := LinearMap.ker (Fintype.linearCombination K fun t : T => row K t.1)

theorem rank_ker (K : Type) [Field K] (T : Finset (Finset V)) : rowRank K T + Module.finrank K (ker K T) = T.card := by
  have := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination K fun t : T => row K t.1)
  rw [Fintype.range_linearCombination, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  rw [rowRank, Set.image_eq_range]; exact this

theorem mem_ker {K : Type} [Field K] {c : Finset V → K} (h : ∀ v, rel T c v = 0) : (fun t : T => c t.1) ∈ ker K T := by
  refine LinearMap.mem_ker.2 (funext fun v => ?_)
  rw [Fintype.linearCombination_apply, Finset.sum_apply]
  have := h v
  rw [rel_eq, ← sum_coe_sort T] at this
  exact this

/-- The difference of two partitions. -/
noncomputable def diff (P Q : Finset (Finset V)) (t : Finset V) : ℝ := (if t ∈ P then 1 else 0) - if t ∈ Q then 1 else 0

theorem rel_ind {P : Finset (Finset V)} (sub : P ⊆ T) (v : V) : rel T (fun t => if t ∈ P then (1 : ℝ) else 0) v = mult P v := by
  rw [rel, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, mult]
  congr 2; ext t; simp only [mem_filter]; exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩

theorem rel_diff {P Q : Finset (Finset V)} (p : P ⊆ T) (q : Q ⊆ T) (e : ∀ v, mult P v = mult Q v) (v : V) : rel T (diff P Q) v = 0 := by
  have := rel_ind (T := T) p v; have k := rel_ind (T := T) q v
  unfold rel at *; unfold diff; rw [sum_sub_distrib, this, k, e, sub_self]

/-- Facts on two partitions inside a list. -/
theorem two_facts {S : Finset (Finset V)} (h : TwoPartitions S) (ne : S.Nonempty) (tri : ∀ t ∈ S, t.Nonempty) : ∃ P ⊆ S, ∃ Q ⊆ S, Disjoint P Q ∧ used P = used Q ∧ (∀ v ∈ used P, mult P v = 1 ∧ mult Q v = 1) ∧
    (∀ v, mult P v = mult Q v) ∧ ∃ t ∈ S, diff P Q t ≠ 0 := by
  obtain ⟨P, Q, d, rfl, m⟩ := h
  have up : ∀ v, v ∈ used P → v ∈ used (P ∪ Q) := fun v hv => by obtain ⟨t, ht, k⟩ := mem_used.1 hv; exact mem_used.2 ⟨t, mem_union_left _ ht, k⟩
  have uq : ∀ v, v ∈ used Q → v ∈ used (P ∪ Q) := fun v hv => by obtain ⟨t, ht, k⟩ := mem_used.1 hv; exact mem_used.2 ⟨t, mem_union_right _ ht, k⟩
  have a : ∀ v, v ∈ used (P ∪ Q) → v ∈ used P ∧ v ∈ used Q := fun v hv => ⟨mult_pos.2 (by rw [(m v hv).1]; norm_num), mult_pos.2 (by rw [(m v hv).2]; norm_num)⟩
  refine ⟨P, subset_union_left, Q, subset_union_right, d, ?_, fun v hv => m v (up v hv), fun v => ?_, ?_⟩
  · ext v; exact ⟨fun h => (a v (up v h)).2, fun h => (a v (uq v h)).1⟩
  · by_cases hv : v ∈ used (P ∪ Q)
    · rw [(m v hv).1, (m v hv).2]
    · have h1 : mult P v = 0 := by_contra fun k => hv (up v (mult_pos.2 k))
      have h2 : mult Q v = 0 := by_contra fun k => hv (uq v (mult_pos.2 k))
      rw [h1, h2]
  · obtain ⟨t, ht⟩ := ne
    refine ⟨t, ht, ?_⟩
    rcases mem_union.1 ht with k | k
    · rw [diff, ite_eq_left k, ite_eq_right (disjoint_left.1 d k)]; norm_num
    · rw [diff, ite_eq_left k, ite_eq_right (disjoint_right.1 d k)]; norm_num

section
variable [Fintype V] (one : OnePattern) (no4 : NoFourfold) (tw : Twenties) (n : Fintype.card V ≤ 31) (hx : RealRays x) (hT : Bases x T)
include one no4 tw n hx hT

omit tw in
theorem ker_le : Module.finrank (ZMod 2) (ker (ZMod 2) T) ≤ 1 := deficiency (EvenBases.unique31 one no4 hx n) hT

/-- The alternative: independent over two elements, or two partitions inside `T`, or `T` is the dodecahedron. -/
theorem alternative : Module.finrank (ZMod 2) (ker (ZMod 2) T) = 0 ∨ IsDodecahedral T ∨ ∃ P ⊆ T, ∃ Q ⊆ T, Disjoint P Q ∧ used P = used Q ∧ (∀ v ∈ used P, mult P v = 1 ∧ mult Q v = 1) ∧
    (∀ v, mult P v = mult Q v) ∧ ∃ t ∈ T, diff P Q t ≠ 0 := by
  by_cases h : ∃ c : ker (ZMod 2) T, c ≠ 0
  · right
    obtain ⟨c, c0⟩ := h
    have ev := even_support hT (c := c.1) c.2 fun k => c0 (Subtype.ext k)
    have sub : support c.1 ⊆ T := fun t ht => by obtain ⟨s, -, rfl⟩ := mem_image.1 ht; exact s.2
    rcases even_shape one no4 tw hx n ev with k | ⟨f, inj, e⟩
    · right
      obtain ⟨P, p, Q, q, a, b, c, d, t, ht, e⟩ := two_facts k ev.nonempty fun t ht => card_pos.1 (by rw [(ev.base t ht).card_eq]; norm_num)
      exact ⟨P, p.trans sub, Q, q.trans sub, a, b, c, d, t, sub ht, e⟩
    · left
      refine ⟨f, inj, Subset.antisymm (fun t ht => no_more inj hx n (fun s hs => ev.base s (e ▸ hs)) (hT t ht)) (e ▸ sub)⟩
  · left
    push Not at h
    have : Subsingleton (ker (ZMod 2) T) := ⟨fun a b => (h a).trans (h b).symm⟩
    exact Module.finrank_zero_of_subsingleton

theorem relations_fin (c : Finset V → ℝ) (hc : ∀ v, rel T c v = 0) (c0 : ∃ t ∈ T, c t ≠ 0) :
    ∃ P ⊆ T, ∃ Q ⊆ T, Disjoint P Q ∧ used P = used Q ∧ (∀ v ∈ used P, mult P v = 1 ∧ mult Q v = 1) ∧ ∃ l : ℝ, ∀ t ∈ T, c t = l * diff P Q t := by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht, ct⟩ := c0
  have k := mem_ker hc
  have pos : Module.finrank ℝ (ker ℝ T) ≠ 0 := fun e => by
    have := (Submodule.finrank_eq_zero.1 e) ▸ k
    exact ct (congrFun ((Submodule.mem_bot ℝ).1 this) ⟨t, ht⟩)
  have r1 := rank_ker ℝ T; have r2 := rank_ker (ZMod 2) T; have r3 := rank_le (ZMod 2) T; have r4 := ker_le one no4 n hx hT
  rcases alternative one no4 tw n hx hT with a | ⟨f, inj, rfl⟩ | ⟨P, p, Q, q, h1, h2, h3, h4, s, hs, h5⟩
  · omega
  · rw [copy_real inj, card_copy inj] at r1; omega
  · refine ⟨P, p, Q, q, h1, h2, h3, ?_⟩
    have b := mem_ker (rel_diff p q h4)
    obtain ⟨w, hw⟩ := finrank_le_one_iff.1 (by omega : Module.finrank ℝ (ker ℝ T) ≤ 1)
    obtain ⟨m, hm⟩ := hw ⟨_, b⟩; obtain ⟨l, hl⟩ := hw ⟨_, k⟩
    have hm' : ∀ t : T, m * w.1 t = diff P Q t.1 := fun t => congrFun (congrArg Subtype.val hm) t
    have hl' : ∀ t : T, l * w.1 t = c t.1 := fun t => congrFun (congrArg Subtype.val hl) t
    have m0 : m ≠ 0 := fun e => h5 (by rw [← hm' ⟨s, hs⟩, e, zero_mul])
    exact ⟨l / m, fun t ht => by rw [← hm' ⟨t, ht⟩, ← hl' ⟨t, ht⟩]; field_simp⟩
end

/-- **Binary and real rank.** -/
theorem binaryRank (one : OnePattern) (no4 : NoFourfold) (tw : Twenties) : BinaryRank := fun V _ _ x T n hx hT => by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun ⟨f, inj, e⟩ => e ▸ ⟨copy_two inj, copy_real inj⟩, fun nd => ?_⟩
  have r1 := rank_ker ℝ T; have r2 := rank_ker (ZMod 2) T; have r3 := rank_le (ZMod 2) T; have r4 := ker_le one no4 n hx hT
  rcases alternative one no4 tw n hx hT with a | a | ⟨P, p, Q, q, h1, h2, h3, h4, s, hs, h5⟩
  · omega
  · exact absurd a nd
  · have b := mem_ker (rel_diff p q h4)
    have pos : Module.finrank ℝ (ker ℝ T) ≠ 0 := fun e => by
      have := (Submodule.finrank_eq_zero.1 e) ▸ b
      exact h5 (congrFun ((Submodule.mem_bot ℝ).1 this) ⟨s, hs⟩)
    omega

/-- **Real relations through 31 rays**, also if there are further rays. -/
theorem realRelations (one : OnePattern) (no4 : NoFourfold) (tw : Twenties) : RealRelations := fun V _ x T n hx hT c hc c0 => by
  -- restriction to the rays of `T`
  let i : {v // v ∈ used T} ↪ V := Function.Embedding.subtype _
  let g : Finset V → Finset {v // v ∈ used T} := fun t => t.subtype (· ∈ used T)
  let h : Finset {v // v ∈ used T} → Finset V := fun s => s.map i
  have hg : ∀ t ∈ T, h (g t) = t := fun t ht => by
    refine (subtype_map _).trans (filter_true_of_mem fun v hv => mem_used.2 ⟨t, ht, hv⟩)
  have h_inj : Function.Injective h := map_injective i
  have gh : ∀ s, g (h s) = s := fun s => by ext v; simp [g, h, i]
  have mem_h : ∀ (s : Finset {v // v ∈ used T}) (v : {v // v ∈ used T}), v.1 ∈ h s ↔ v ∈ s := fun s v => by simp [h, i]
  have mem_g : ∀ (t : Finset V) (v : {v // v ∈ used T}), v ∈ g t ↔ v.1 ∈ t := fun t v => by simp [g]
  have g_on : ∀ s ∈ T.image g, h s ∈ T := fun s hs => by obtain ⟨t, ht, rfl⟩ := mem_image.1 hs; rw [hg t ht]; exact ht
  have r : ∀ v : {v // v ∈ used T}, rel (T.image g) (c ∘ h) v = rel T c v.1 := fun v => by
    unfold rel
    refine sum_bij' (fun s _ => h s) (fun t _ => g t) (fun s hs => ?_) (fun t ht => ?_) (fun s _ => gh s) (fun t ht => hg t (mem_filter.1 ht).1) (fun s _ => rfl)
    · exact mem_filter.2 ⟨g_on s (mem_filter.1 hs).1, (mem_h _ _).2 (mem_filter.1 hs).2⟩
    · exact mem_filter.2 ⟨mem_image_of_mem _ (mem_filter.1 ht).1, (mem_g _ _).2 (mem_filter.1 ht).2⟩
  obtain ⟨P, p, Q, q, h1, h2, h3, l, hl⟩ := relations_fin (V := {v // v ∈ used T}) (x := x ∘ Subtype.val) (T := T.image g) one no4 tw (by rwa [Fintype.card_coe])
    ⟨fun v => hx.1 _, fun v w vw => hx.2 _ _ fun e => vw (Subtype.ext e)⟩ (fun s hs => by
      have b := hT _ (g_on s hs)
      refine ⟨fun a ha b' hb ab => ?_, by rw [← card_map i]; exact b.card_eq⟩
      have := b.isClique (mem_coe.2 ((mem_h _ _).2 (mem_coe.1 ha))) (mem_coe.2 ((mem_h _ _).2 (mem_coe.1 hb))) fun e => ab (Subtype.ext e)
      exact ⟨ab, this.2⟩) (c ∘ h) (fun v => by rw [r, hc]) (by obtain ⟨t, ht, k⟩ := c0; exact ⟨g t, mem_image_of_mem _ ht, by simpa [hg t ht] using k⟩)
  have mu : ∀ (A : Finset (Finset {v // v ∈ used T})) (v : {v // v ∈ used T}), mult (A.image h) v.1 = mult A v := fun A v => by
    rw [mult, filter_image, card_image_of_injective _ h_inj, mult]; congr 1; ext t; simp only [mem_filter, mem_h]
  have us : ∀ (A : Finset (Finset {v // v ∈ used T})) (v : V), v ∈ used (A.image h) ↔ ∃ w ∈ used A, w.1 = v := fun A v => by
    rw [mem_used]; constructor
    · rintro ⟨_, ht, hv⟩; obtain ⟨s, hs, rfl⟩ := mem_image.1 ht; obtain ⟨w, hw, rfl⟩ := mem_map.1 hv; exact ⟨w, mem_used.2 ⟨s, hs, hw⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩; obtain ⟨s, hs, k⟩ := mem_used.1 hw; exact ⟨_, mem_image_of_mem _ hs, (mem_h _ _).2 k⟩
  refine ⟨P.image h, fun t ht => ?_, Q.image h, fun t ht => ?_, (disjoint_image h_inj).2 h1, ?_, fun v hv => ?_, l, fun t ht => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 ht; exact g_on s (p hs)
  · obtain ⟨s, hs, rfl⟩ := mem_image.1 ht; exact g_on s (q hs)
  · ext v; rw [us, us, h2]
  · obtain ⟨w, hw, rfl⟩ := (us _ _).1 hv; rw [mu, mu]; exact h3 w hw
  · have := hl (g t) (mem_image_of_mem _ ht)
    simp only [Function.comp, hg t ht, diff] at this
    have e : ∀ A : Finset (Finset {v // v ∈ used T}), g t ∈ A ↔ t ∈ A.image h := fun A => ⟨fun k => mem_image.2 ⟨_, k, hg t ht⟩, fun k => by
      obtain ⟨s, hs, rfl⟩ := mem_image.1 k; rwa [gh]⟩
    simpa only [e] using this

/-- **The hypothesis `EqualAbs` of `ModularRank`** follows. -/
theorem equalAbs (one : OnePattern) (no4 : NoFourfold) (tw : Twenties) : EqualAbs := fun V _ x T hx hT n c hc s hs t ht s0 t0 => by
  obtain ⟨P, -, Q, -, d, -, -, l, hl⟩ := realRelations one no4 tw V x T n hx hT c hc ⟨s, hs, s0⟩
  have key : ∀ u ∈ T, c u ≠ 0 → |c u| = |l| := fun u hu u0 => by
    rw [hl u hu] at u0 ⊢
    by_cases a : u ∈ P <;> by_cases b : u ∈ Q
    · exact absurd b (disjoint_left.1 d a)
    all_goals simp [a, b] at u0 ⊢
  rw [key s hs s0, key t ht t0]

end IntegralRank
