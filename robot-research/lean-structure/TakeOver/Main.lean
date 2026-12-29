import TakeOver.Proofs
import Smallest.System

/-!
# The take-over theorem: main theorems

`x_v` = `share p (x v)`, large for rays near `p`.  `H`: a real inner product space of finite
dimension, with any probability measure `μ` that has no mass on sets of volume 0.  For the rays of
a system, `H = E` (3-space) and `μ = dir`, the uniform measure on directions: `ks_…`.
-/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace TakeOver

open TriangleRules StarBases PatternRule

/-! ### 1. Any graph, any order -/

section Graph
variable {V : Type} [Finite V] {α : Type*} [LinearOrder α]

/-- **The procedure.**  Any graph `G`, any list `T` of finite sets, any function `f` (vertices with
larger values come earlier; ties allowed).  There is a set `D` without joined vertices such that in
EVERY `t ∈ T` that `D` misses, every vertex `v` has a neighbour that counts for `t` and does not come
later than `v`.  No hypothesis on colourings. -/
theorem procedure (G : SimpleGraph V) (T : Finset (Finset V)) (f : V → α) :
    ∃ D : Set V, Indep G D ∧ ∀ t ∈ T, Misses t D → ∀ v ∈ t, ∃ u, Counts G T t v u ∧ f v ≤ f u := by
  have := Fintype.ofFinite V
  obtain ⟨D, hD, -, h⟩ := procedure_step G T f Finset.univ
  exact ⟨D, hD, fun t ht hm v hv => h t ht hm v hv (Finset.mem_univ v)⟩

/-- **Item 1**: if `G` has no colouring for `T`, then for every order `f` without ties some base has
every vertex refused by an earlier neighbour that counts. -/
theorem take_over_order (G : SimpleGraph V) (T : Finset (Finset V)) (hG : GraphUncolourable G T)
    (f : V → α) (hf : Function.Injective f) :
    ∃ t ∈ T, ∀ v ∈ t, ∃ u, Counts G T t v u ∧ f v < f u := by
  obtain ⟨D, hD, h⟩ := procedure G T f
  obtain ⟨t, ht, hm⟩ := hG D hD
  refine ⟨t, ht, fun v hv => ?_⟩
  obtain ⟨u, hu, hvu⟩ := h t ht hm v hv
  exact ⟨u, hu, hvu.lt_of_ne fun e => hu.1.ne (hf e)⟩

end Graph

/-- The definition of "private" in the text: if two bases share at most one vertex, a neighbour `u`
of `v` in a common base is private to `v` exactly if it lies in no other base. -/
theorem private_iff {V : Type} (T : Finset (Finset V)) {u v : V}
    (hT : ∀ s ∈ T, ∀ t ∈ T, u ∈ s → v ∈ s → u ∈ t → v ∈ t → s = t) {t : Finset V} (ht : t ∈ T)
    (hu : u ∈ t) (hv : v ∈ t) : Private T u v ↔ ∀ s ∈ T, u ∈ s → s = t :=
  ⟨fun h s hs hus => hT s hs t ht hus (h s hs hus) hu hv, fun h s hs hus => h s hs hus ▸ hv⟩

/-- **Which neighbours count.**  If two bases share at most one vertex, `u` counts for `v` and `t`
exactly if it is a neighbour outside `t` and
* `u` lies in a base, but in none together with `v` (an extra pair), or
* `u` lies in a base together with `v` and in a second one. -/
theorem counts_iff {V : Type} (G : SimpleGraph V) (T : Finset (Finset V)) {t : Finset V} {u v : V}
    (hT : ∀ s ∈ T, ∀ r ∈ T, u ∈ s → v ∈ s → u ∈ r → v ∈ r → s = r) :
    Counts G T t v u ↔ G.Adj v u ∧ u ∉ t ∧
      ((∃ s ∈ T, u ∈ s) ∧ (∀ s ∈ T, u ∈ s → v ∉ s) ∨
        ∃ s ∈ T, u ∈ s ∧ v ∈ s ∧ ∃ r ∈ T, r ≠ s ∧ u ∈ r) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [Private, not_forall]
  constructor
  · rintro ⟨r, hr, hur, hvr⟩
    by_cases h : ∃ s ∈ T, u ∈ s ∧ v ∈ s
    · obtain ⟨s, hs, hus, hvs⟩ := h
      exact Or.inr ⟨s, hs, hus, hvs, r, hr, fun e => hvr (e ▸ hvs), hur⟩
    · exact Or.inl ⟨⟨r, hr, hur⟩, fun s hs hus hvs => h ⟨s, hs, hus, hvs⟩⟩
  · rintro (⟨⟨s, hs, hus⟩, h⟩ | ⟨s, hs, hus, hvs, r, hr, hrs, hur⟩)
    · exact ⟨s, hs, hus, h s hs hus⟩
    · exact ⟨r, hr, hur, fun hvr => hrs (hT r hr s hs hur hvr hus hvs)⟩

/-! ### 2. Directions -/

section Space
variable {V : Type} [Finite V] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : SimpleGraph V} {x : V → H}

/-- **At every direction `p`**, ties included and in any dimension: `D` as in `procedure`, and every
base that `D` misses has all its rays at least 45 degrees from `p`. -/
theorem take_over_point (hx : Position G x) (T : Finset (Finset V)) (p : H) :
    ∃ D : Set V, Indep G D ∧ ∀ t ∈ T, Misses t D → ∀ v ∈ t, 2 * share p (x v) ≤ ‖p‖ ^ 2 ∧
      ∃ u, Counts G T t v u ∧ share p (x v) ≤ share p (x u) := by
  obtain ⟨D, hD, h⟩ := procedure G T fun v => share p (x v)
  refine ⟨D, hD, fun t ht hm v hv => ?_⟩
  obtain ⟨u, hu, hvu⟩ := h t ht hm v hv
  refine ⟨?_, u, hu, hvu⟩
  linarith [share_add_le p (hx.ne_zero v) (hx.ne_zero u) (hx.orth v u hu.1)]

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- For almost every `p` there is `D` such that `p` lies in the event of every base `D` misses. -/
theorem procedure_ae (hx : Position G x) (T : Finset (Finset V)) :
    ∀ᵐ p ∂(volume : Measure H), ∃ D : Set V, Indep G D ∧ ∀ t ∈ T, Misses t D → p ∈ Event G T x t := by
  have h : ∀ᵐ p ∂(volume : Measure H), ∀ v u, G.Adj v u → share p (x v) ≠ share p (x u) := by
    rw [ae_all_iff]; intro v
    rw [ae_all_iff]; intro u
    by_cases hvu : G.Adj v u
    · have := ties_null (hx.ne_zero v) (hx.ne_zero u) (hx.orth v u hvu)
      rw [ae_iff]
      simpa [hvu] using this
    · simp [hvu]
  filter_upwards [h] with p hp
  obtain ⟨D, hD, h⟩ := take_over_point hx T p
  refine ⟨D, hD, fun t ht hm v hv => ?_⟩
  obtain ⟨h1, u, hu, hvu⟩ := h t ht hm v hv
  exact ⟨h1, u, hu, hvu.lt_of_ne (hp v u hu.1)⟩

/-- **Item 2**: almost every direction lies in the event of some base. -/
theorem take_over_ae (hx : Position G x) (T : Finset (Finset V)) (hG : GraphUncolourable G T) :
    ∀ᵐ p ∂(volume : Measure H), ∃ t ∈ T, p ∈ Event G T x t := by
  filter_upwards [procedure_ae hx T] with p ⟨D, hD, h⟩
  obtain ⟨t, ht, hm⟩ := hG D hD
  exact ⟨t, ht, h t ht hm⟩

/-! ### 3. Averages -/

/-- Theorem B for any family of groups that together contain all bases. -/
theorem groups_cover (μ : Measure H) [IsProbabilityMeasure μ] (hμ : μ ≪ volume) (hx : Position G x)
    (T : Finset (Finset V)) (hG : GraphUncolourable G T) {ι : Type*} (I : Finset ι)
    (g : ι → Finset (Finset V)) (hg : ∀ t ∈ T, ∃ i ∈ I, t ∈ g i) :
    1 ≤ ∑ i ∈ I, μ.real (⋃ t ∈ g i, Event G T x t) := by
  have h : ∀ᵐ p ∂μ, p ∈ ⋃ i ∈ I, ⋃ t ∈ g i, Event G T x t := by
    filter_upwards [hμ.ae_le (take_over_ae hx T hG)] with p ⟨t, ht, hp⟩
    obtain ⟨i, hi, hti⟩ := hg t ht
    exact Set.mem_biUnion hi (Set.mem_biUnion hti hp)
  have h1 : μ.real (⋃ i ∈ I, ⋃ t ∈ g i, Event G T x t) = 1 := by
    exact (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  exact h1.symm.le.trans (measureReal_biUnion_finset_le I _)

/-- **Theorem A**: the shares of the events add up to at least 1. -/
theorem theorem_A (μ : Measure H) [IsProbabilityMeasure μ] (hμ : μ ≪ volume) (hx : Position G x)
    (T : Finset (Finset V)) (hG : GraphUncolourable G T) :
    1 ≤ ∑ t ∈ T, μ.real (Event G T x t) := by
  simpa using groups_cover μ hμ hx T hG T (fun t => {t}) fun t ht => ⟨t, ht, by simp⟩

/-- **Theorem B**: for every partition of the bases into groups, the shares of the unions of the
events add up to at least 1. -/
theorem theorem_B (μ : Measure H) [IsProbabilityMeasure μ] (hμ : μ ≪ volume) (hx : Position G x)
    (T : Finset (Finset V)) (hG : GraphUncolourable G T) (P : Finpartition T) :
    1 ≤ ∑ g ∈ P.parts, μ.real (⋃ t ∈ g, Event G T x t) :=
  groups_cover μ hμ hx T hG P.parts id fun t ht => by simpa using P.exists_mem ht

end Space

/-! ### Kochen-Specker systems in 3-space -/

section KS
variable {V : Type} [Fintype V] {x : V → E}

lemma dir_ac : dir ≪ (volume : Measure E) := by
  unfold dir TenBases.ballMeasure
  exact (Measure.smul_absolutelyContinuous).trans Measure.absolutelyContinuous_restrict

omit [Fintype V] in
lemma ks_position (h : IsKS x) : Position (orthGraph x) x := ⟨h.ne_zero, fun _ _ h => h.2⟩

/-- **Item 2 for a system**: for almost every direction `p` there is a base with all three rays at
least 45 degrees from `p`, each with a neighbour that counts and is nearer to `p`. -/
theorem ks_take_over (h : IsKS x) : ∀ᵐ p ∂(volume : Measure E),
    ∃ t ∈ (orthGraph x).cliqueFinset 3, ∀ v ∈ t, ¬Near p (x v) ∧
      ∃ u, Counts (orthGraph x) ((orthGraph x).cliqueFinset 3) t v u ∧
        share p (x v) < share p (x u) := by
  filter_upwards [take_over_ae (ks_position h) _ (h.uncol)] with p ⟨t, ht, hp⟩
  exact ⟨t, ht, fun v hv => ⟨(not_near_iff (h.ne_zero v)).2 (hp v hv).1, (hp v hv).2⟩⟩

/-- **Theorem A for a system.** -/
theorem ks_theorem_A (h : IsKS x) : 1 ≤ ∑ t ∈ (orthGraph x).cliqueFinset 3,
    dir.real (Event (orthGraph x) ((orthGraph x).cliqueFinset 3) x t) :=
  theorem_A dir dir_ac (ks_position h) _ (h.uncol)

/-- **Theorem B for a system.** -/
theorem ks_theorem_B (h : IsKS x) (P : Finpartition ((orthGraph x).cliqueFinset 3)) :
    1 ≤ ∑ g ∈ P.parts,
      dir.real (⋃ t ∈ g, Event (orthGraph x) ((orthGraph x).cliqueFinset 3) x t) :=
  theorem_B dir dir_ac (ks_position h) _ (h.uncol) P

end KS

/-! ### 4. Three numbers and a graph -/

section Weights
variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)}

lemma pay_nonneg {w : Weights V} (hw : w.NonNeg) (t : Finset V) (D : Set V) : 0 ≤ pay G t w D :=
  add_nonneg (add_nonneg hw.1 (Finset.sum_nonneg fun v _ => hw.2.1 v))
    (Finset.sum_nonneg fun q _ => hw.2.2 q.1 q.2)

/-- `s + (1 - s) w`. -/
def Weights.mix (w : Weights V) (s : ℝ) : Weights V :=
  ⟨s + (1 - s) * w.a, fun v => (1 - s) * w.b v, fun v u => (1 - s) * w.c v u⟩

omit [Fintype V] in
lemma mix_nonneg {w : Weights V} (hw : w.NonNeg) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (w.mix s).NonNeg :=
  have h : 0 ≤ 1 - s := by linarith
  ⟨add_nonneg h0 (mul_nonneg h hw.1), fun v => mul_nonneg h (hw.2.1 v),
    fun v u => mul_nonneg h (hw.2.2 v u)⟩

lemma pay_mix (w : Weights V) (s : ℝ) (t : Finset V) (D : Set V) :
    pay G t (w.mix s) D = s + (1 - s) * pay G t w D := by
  simp only [pay, Weights.mix, ← Finset.mul_sum]; ring

lemma cost_mix (g k h : ℝ) (w : Weights V) (s : ℝ) (t : Finset V) :
    cost g k h G t (w.mix s) = s * g + (1 - s) * cost g k h G t w := by
  simp only [cost, Weights.mix, ← Finset.mul_sum]; ring

omit [Fintype V] in
lemma half_eq_mix (w : Weights V) : w.half = w.mix (1 / 2) := by
  ext <;> simp only [Weights.half, Weights.mix] <;> ring

lemma cost_nonneg {g k h : ℝ} (hg : 0 ≤ g) (hk : 0 ≤ k) (hh : 0 ≤ h) {w : Weights V}
    (hw : w.NonNeg) (t : Finset V) : 0 ≤ cost g k h G t w :=
  add_nonneg (add_nonneg (mul_nonneg hg hw.1)
    (mul_nonneg hk (Finset.sum_nonneg fun v _ => hw.2.1 v)))
    (mul_nonneg hh (Finset.sum_nonneg fun q _ => hw.2.2 q.1 q.2))

omit [Fintype V] in
lemma failing_nonempty (hG : GraphUncolourable G T) {D : Set V} (hD : Indep G D) :
    (failing T D).Nonempty := by
  obtain ⟨t, ht, hm⟩ := hG D hD
  exact ⟨t, Finset.mem_filter.2 ⟨ht, hm⟩⟩

/-- **Theorem 4 (levels).**  Weights `c` such that for every `D` with at most `r` failing
bases the failing bases together pay 1.  Then `1/(r+1) + (r/(r+1)) c` satisfies (∗). -/
theorem levels_valid (hG : GraphUncolourable G T) (c : Finset V → Weights V) (r : ℕ)
    (h0 : ∀ t ∈ T, (c t).NonNeg)
    (hc : ∀ D : Set V, Indep G D → (failing T D).card ≤ r →
      1 ≤ ∑ t ∈ failing T D, pay G t (c t) D) :
    Valid G T fun t => (c t).mix (1 / (r + 1)) := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  refine ⟨fun t ht => mix_nonneg (h0 t ht) (by positivity) ?_, fun D hD => ?_⟩
  · rw [div_le_one hr]; linarith [r.cast_nonneg (α := ℝ)]
  · exact mix_valid (fun D : {D : Set V // Indep G D} => failing T D.1)
      (fun t w D => pay G t w D.1) c _ r
      (fun D t ht => pay_nonneg (h0 t (Finset.mem_filter.1 ht).1) t D.1)
      (fun D t _ => pay_mix _ _ t D.1) (fun D => hc D.1 D.2) ⟨D, hD⟩ (failing_nonempty hG hD)

/-- **Item 4**: if for every base `t` the weights `c t` pay for the sets that fail only at `t`, then
the weights `1/2 + (1/2) c t` satisfy (∗). -/
theorem half_valid (hG : GraphUncolourable G T) (c : Finset V → Weights V)
    (hc : ∀ t ∈ T, PaysAlone G T t (c t)) : Valid G T fun t => (c t).half := by
  have := levels_valid hG c 1 (fun t ht => (hc t ht).1) fun D hD hD1 => by
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (le_antisymm hD1 (failing_nonempty hG hD).card_pos)
    have htT : t ∈ T := (Finset.mem_filter.1 (ht ▸ Finset.mem_singleton_self t : t ∈ failing T D)).1
    rw [ht, Finset.sum_singleton]
    exact (hc t htT).2 D hD ht
  simpa only [half_eq_mix, Nat.cast_one, one_add_one_eq_two] using this

/-- The cost of these weights. -/
theorem half_cost (g k h : ℝ) (c : Finset V → Weights V) :
    ∑ t ∈ T, cost g k h G t (c t).half =
      (T.card * g + ∑ t ∈ T, cost g k h G t (c t)) / 2 := by
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun t _ => by rw [half_eq_mix, cost_mix]; ring

/-- **Theorem 3**: `∑ L_t ≤ VALUE ≤ (|T| g + ∑ L_t) / 2`, for all numbers `g, k, h ≥ 0`. -/
theorem three_numbers {g k h : ℝ} (hg : 0 ≤ g) (hk : 0 ≤ k) (hh : 0 ≤ h)
    (hG : GraphUncolourable G T) :
    ∑ t ∈ T, least g k h G T t ≤ value g k h G T ∧
      value g k h G T ≤ (T.card * g + ∑ t ∈ T, least g k h G T t) / 2 := by
  have := two_sided (W := Weights V) (Δ := {D : Set V // Indep G D}) T
    (fun D => failing T D.1) (fun D => failing_nonempty hG D.2) Weights.NonNeg
    (fun t w D => pay G t w D.1) (fun t w => cost g k h G t w) (fun _ => g)
    ⟨⟨0, fun _ => 0, fun _ _ => 0⟩, le_rfl, fun _ => le_rfl, fun _ _ => le_rfl⟩
    (fun t _ D hw => pay_nonneg hw t D.1) (fun t _ hw => cost_nonneg hg hk hh hw t)
    Weights.mix (fun w s hw h0 h1 => ⟨mix_nonneg hw h0 h1, fun t D => pay_mix w s t D.1,
      cost_mix g k h w s⟩)
  simpa only [Subtype.forall, Finset.sum_const, nsmul_eq_mul, least, value, Valid, PaysAlone]
    using this

/-- **Corollary**: if `∑ L_t < 2 - |T| g` then `VALUE < 1`. -/
theorem value_lt_one {g k h : ℝ} (hg : 0 ≤ g) (hk : 0 ≤ k) (hh : 0 ≤ h)
    (hG : GraphUncolourable G T) (hL : ∑ t ∈ T, least g k h G T t < 2 - T.card * g) :
    value g k h G T < 1 := by
  linarith [(three_numbers hg hk hh hG).2]

end Weights

end TakeOver
